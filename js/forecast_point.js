/*
 * forecast_point.js — the cool change forecast for ANY location (browser)
 * ======================================================================
 * JavaScript twin of forecast_point.py. The page runs it for whoever is
 * viewing, using site/data/front_state.json (location-free, written by the
 * pipeline). It MUST give the same answers as the Python version:
 * tests/parity.html checks every case in tests/fixtures/forecast_point_cases.json.
 *
 * When you change this file, make the same change in forecast_point.py, run
 * `python tests/make_fixtures.py`, and re-run tests/parity.html.
 *
 * Model and constants: see forecast_point.py's docstring.
 */
(function (global) {
  "use strict";

  const BIN_MINUTES = 15, N_BINS = 12;
  const NEAR_KM = 25.0, NEAR_FALLBACK_KM = 45.0;
  const NEAREST_KM = 10.0, NEAREST_VOTES = 3, LEVEL_KM = 3.0;
  const ARRIVED_HOLD_MIN = 180, WIND_WINDOW_MAX_MIN = 120;
  const IMMINENT_FRACTION = 0.2, PASSED_MARGIN_KM = 5.0;
  const CONF_HIGH_MIN = 30, CONF_MED_MIN = 60, SINGLE_GAP_MAX_MIN = 10;
  const PATH_CORRIDOR_KM = 55.0, PATH_MAX_KM = 320.0, PATH_MAX_ROWS = 7, PATH_MIN_SPACING_KM = 15.0;
  const COOLED_MIN_DROP_C = 3.0;
  const COVERAGE = { lat_min: -39.3, lat_max: -33.9, lon_min: 140.9, lon_max: 150.1 };
  const KM_PER_DEG_LAT = 110.57, KM_PER_DEG_LON_EQ = 111.32;
  // Wind change in the north: from the inland front, fading in with latitude.
  const INLAND_LAT_SOUTH = -37.4, INLAND_LAT_NORTH = -36.6;
  const BLEND_STEP_MIN = 5.0, BLEND_QUANTILES = 100;

  // ---------------------------------------------------------------- maths
  function erf(x) {                       // Abramowitz & Stegun 7.1.26
    const sign = x < 0 ? -1.0 : 1.0;
    x = Math.abs(x);
    const t = 1.0 / (1.0 + 0.3275911 * x);
    const y = 1.0 - (((((1.061405429 * t - 1.453152027) * t) + 1.421413741) * t
                - 0.284496736) * t + 0.254829592) * t * Math.exp(-x * x);
    return sign * y;
  }
  function rnd(x, nd = 0) { const f = Math.pow(10.0, nd); return Math.floor(x * f + 0.5) / f; }
  function numStr(x) { return String(x); }
  function phiCdf(z) { return 0.5 * (1.0 + erf(z / Math.sqrt(2.0))); }

  function speedTail(x, mu, sigma, vmin, vmax) {
    if (x <= vmin) return 1.0;
    if (x >= vmax) return 0.0;
    const a = phiCdf((vmin - mu) / sigma), b = phiCdf((vmax - mu) / sigma);
    if (b - a <= 1e-12) return x <= mu ? 1.0 : 0.0;
    return (b - phiCdf((x - mu) / sigma)) / (b - a);
  }
  function arrivalCdf(t, dist, sp) {
    if (dist <= 0) return 1.0;
    if (t <= 0) return 0.0;
    return speedTail(60.0 * dist / t, sp.mu, sp.sigma, sp.vmin, sp.vmax);
  }
  // Normal blur on a fixed 17-point grid (±3 sd) — gap in minutes, position in km.
  const BLUR_STEPS = 8;
  const NO_BLUR = [[0.0, 1.0]];
  function normalWeights(sd) {
    if (!sd || sd <= 0) return NO_BLUR;
    const raw = [];
    for (let k = -BLUR_STEPS; k <= BLUR_STEPS; k++) {
      const z = 3.0 * k / BLUR_STEPS;
      raw.push([k * 3.0 * sd / BLUR_STEPS, Math.exp(-0.5 * z * z)]);
    }
    let total = 0.0;
    for (const [, w] of raw) total += w;
    return raw.map(([o, w]) => [o, w / total]);
  }
  // Position outer loop, gap inner — same order as forecast_point.py blur_cdf.
  function blurCdf(t, dist, sp, posW, gapW) {
    let s = 0.0;
    for (const [off, wp] of posW)
      for (const [j, wg] of gapW) s += wp * wg * arrivalCdf(t - j, dist + off, sp);
    return s;
  }
  function futureCdf(cdf, t0) {
    const base = cdf(t0), rest = 1.0 - base;
    if (rest >= IMMINENT_FRACTION) return [t => (t < t0 ? 0.0 : (cdf(t) - base) / rest), false];
    return [t => (t < t0 ? 0.0 : 1.0), true];
  }
  function largestRemainder(values) {
    let total = 0.0;
    for (const v of values) total += v;
    if (total <= 0) return values.map(() => 0);
    const raw = values.map(v => v * 100.0 / total);
    const out = raw.map(r => Math.floor(r));
    let short = 100 - out.reduce((a, b) => a + b, 0);
    const order = raw.map((_, i) => i).sort((i, j) => {
      const di = raw[i] - out[i], dj = raw[j] - out[j];
      return di !== dj ? dj - di : i - j;
    });
    for (const i of order.slice(0, short)) out[i] += 1;
    return out;
  }
  function binProbs(cdf, start) {
    const probs = [];
    for (let k = 0; k < N_BINS; k++) {
      const a = start + k * BIN_MINUTES;
      probs.push(Math.max(0.0, cdf(a + BIN_MINUTES) - cdf(a)));
    }
    probs.push(Math.max(0.0, 1.0 - cdf(start + N_BINS * BIN_MINUTES)));
    return probs;
  }
  function quantile(cdf, q, hi = 1440.0) {
    let lo = 0.0, h = hi;
    for (let i = 0; i < 40; i++) {
      const mid = (lo + h) / 2.0;
      if (cdf(mid) >= q) h = mid; else lo = mid;
    }
    return h;
  }

  // ------------------------------------------------------------- geometry
  function toXY(lat, lon, lat0, lon0) {
    const kx = KM_PER_DEG_LON_EQ * Math.cos(lat0 * Math.PI / 180.0);
    return [(lon - lon0) * kx, (lat - lat0) * KM_PER_DEG_LAT];
  }
  function unit(b) { const r = b * Math.PI / 180.0; return [Math.sin(r), Math.cos(r)]; }

  // ----------------------------------------------------------------- time
  function offsetSec(iso) {            // "+11:00" → 39600
    const m = /([+-])(\d\d):(\d\d)$/.exec(iso || "");
    return m ? (m[1] === "-" ? -1 : 1) * (parseInt(m[2], 10) * 3600 + parseInt(m[3], 10) * 60) : 0;
  }
  function relMin(s, nowMs) { return s ? (Date.parse(s) - nowMs) / 60000.0 : null; }
  function windowStart(nowLocalMin, refMin) {
    const absLocal = nowLocalMin + refMin;
    return rnd(Math.floor(absLocal / 30.0) * 30.0 - nowLocalMin, 3);
  }
  function localEpochMin(iso) {
    return (Math.floor(Date.parse(iso) / 1000) + offsetSec(iso)) / 60.0;
  }

  // ------------------------------------------------------------- forecast
  function insideCoverage(lat, lon) {
    const c = COVERAGE;
    return c.lat_min <= lat && lat <= c.lat_max && c.lon_min <= lon && lon <= c.lon_max;
  }
  function median(vals) {
    const s = vals.slice().sort((a, b) => a - b);
    return s.length ? s[Math.floor(s.length / 2)] : null;
  }
  const byDistId = (a, b) => (a._dist !== b._dist ? a._dist - b._dist : (a.id < b.id ? -1 : a.id > b.id ? 1 : 0));

  function forecastFor(fs, lat, lon, history, elapsedMin = 0.0, allowPrevious = true) {
    const [out, cdfs] = forecastOne(fs, lat, lon, history, elapsedMin, allowPrevious);
    const inland = fs.inland, w = inlandWeight(lat);
    if (!inland || w <= 0) return out;
    nearestReading(out, (fs.stations || []).concat(inland.stations || []), lat, lon);
    if (!out.inside) return out;
    const [other, otherCdfs] = forecastOne(inland, lat, lon, null, elapsedMin, false);
    return mergeWind(fs, out, cdfs, other, otherCdfs, w, elapsedMin);
  }

  function nearestReading(out, stations, lat, lon) {
    let best = null, bestD = null;
    for (const s of stations) {
      if (s.lat == null || s.temp == null) continue;
      const [x, y] = toXY(s.lat, s.lon, lat, lon);
      const d = Math.sqrt(x * x + y * y);
      if (best === null || d < bestD || (d === bestD && s.id < best.id)) { best = s; bestD = d; }
    }
    if (best) { out.temp_now = best.temp; out.nearest_station = best.name; }
  }

  function inlandWeight(lat) {
    return Math.min(1.0, Math.max(0.0, (lat - INLAND_LAT_SOUTH) / (INLAND_LAT_NORTH - INLAND_LAT_SOUTH)));
  }

  function windStage(out, cdfs, t0) {
    if (["two_stage", "single", "wind_only", "arrived"].includes(out.state)) {
      const arr = out.wind.arrived_min;
      if (arr != null && t0 - arr <= ARRIVED_HOLD_MIN) return "arrived";
      if (cdfs.wind) return "forecast";
    }
    return "none";
  }

  // Quantile average of two arrival distributions — see blend_cdf in forecast_point.py.
  function blendCdf(cdfA, cdfB, w, t0) {
    function quantiles(cdf) {
      const n = Math.floor(1440.0 / BLEND_STEP_MIN), fvals = [];
      for (let k = 0; k <= n; k++) fvals.push(cdf(k * BLEND_STEP_MIN));
      const qs = [];
      let k = 0;
      for (let i = 0; i < BLEND_QUANTILES; i++) {
        const q = (i + 0.5) / BLEND_QUANTILES;
        while (k < n && fvals[k] < q) k++;
        let t;
        if (k === 0 || fvals[k] < q) t = k * BLEND_STEP_MIN;
        else t = (k - 1 + (q - fvals[k - 1]) / (fvals[k] - fvals[k - 1])) * BLEND_STEP_MIN;
        qs.push(Math.max(t, t0));
      }
      return qs;
    }
    const qa = quantiles(cdfA), qb = quantiles(cdfB);
    const ts = [t0], ps = [0.0];
    for (let i = 0; i < BLEND_QUANTILES; i++) {
      ts.push((1.0 - w) * qa[i] + w * qb[i]);
      ps.push((i + 0.5) / BLEND_QUANTILES);
    }
    ts.push(1440.0); ps.push(1.0);
    return t => {
      if (t < t0) return 0.0;
      if (t >= ts[ts.length - 1]) return 1.0;
      let lo = 0, hi = ts.length - 1;
      while (hi - lo > 1) {
        const mid = Math.floor((lo + hi) / 2);
        if (ts[mid] <= t) lo = mid; else hi = mid;
      }
      if (ts[hi] <= ts[lo]) return ps[hi];
      return ps[lo] + (ps[hi] - ps[lo]) * (t - ts[lo]) / (ts[hi] - ts[lo]);
    };
  }

  function mergeWind(fs, out, cdfs, other, otherCdfs, w, t0) {
    if (out.cool && out.cool.arrived_min != null) return out;
    const cs = windStage(out, cdfs, t0), ns = windStage(other, otherCdfs, t0);
    let source, wcdf, arr, imminent;
    if (cs === "forecast" && ns === "forecast") {
      source = w < 1 ? "blend" : "inland";
      wcdf = w >= 1 ? otherCdfs.wind : blendCdf(cdfs.wind, otherCdfs.wind, w, t0);
      arr = null; imminent = w >= 0.5 ? other.wind.imminent : out.wind.imminent;
    } else {
      const first = w >= 0.5 ? ns : cs, second = w >= 0.5 ? cs : ns;
      const useInland = (w >= 0.5) !== (first === "none" && second !== "none");
      if (!useInland || ns === "none") return out;
      source = "inland";
      wcdf = ns === "forecast" ? otherCdfs.wind : null;
      arr = other.wind.arrived_min; imminent = other.wind.imminent;
    }

    if (["two_stage", "single", "wind_only"].includes(out.state)) {
      if (out.kind === "single") out.kind = out.state = "two_stage";
    } else {
      out.kind = out.state = "wind_only";
      out.cool_unknown = true;
      out.expected_drop = null;
    }

    let ref = t0 - 15.0;
    if (arr != null && t0 - WIND_WINDOW_MAX_MIN <= arr && arr < ref) ref = arr;
    const start = windowStart(localEpochMin(fs.now), ref);
    let windProbs = wcdf ? largestRemainder(binProbs(wcdf, start)) : null;
    let coolProbs = cdfs.cool ? largestRemainder(binProbs(cdfs.cool, start)) : null;
    const later = !!((windProbs && windProbs[windProbs.length - 1]) || (coolProbs && coolProbs[coolProbs.length - 1]));
    if (!later) {
      windProbs = windProbs ? windProbs.slice(0, N_BINS) : null;
      coolProbs = coolProbs ? coolProbs.slice(0, N_BINS) : null;
    }
    out.window = { start_min: start, bin_minutes: BIN_MINUTES, bins: N_BINS, later: later };
    out.wind = { arrived_min: arr, probs: windProbs, imminent: imminent,
      eta_min: wcdf ? quantile(wcdf, 0.5) : null, source: source,
      range80: wcdf ? [quantile(wcdf, 0.1), quantile(wcdf, 0.9)] : null };
    if (!out.cool) out.cool = { arrived_min: null, probs: null, imminent: false, eta_min: null };
    out.cool.probs = coolProbs;
    if (!cdfs.cool) {
      out.spread80_min = out.confidence = null;
      if (wcdf) {
        const spread = out.wind.range80[1] - out.wind.range80[0];
        out.spread80_min = rnd(spread, 1);
        out.confidence = spread < CONF_HIGH_MIN ? "high" : spread <= CONF_MED_MIN ? "medium" : "low";
      }
    }

    if (w >= 0.5 && other.path.length) {
      const path = other.path.slice(0, -1).map(r => Object.assign({}, r, { cool_eta_min: null }));
      out.path = path.concat([Object.assign({}, other.path[other.path.length - 1],
        { cool_at_min: null, cool_eta_min: out.cool.eta_min })]);
      out.path_summary = other.path_summary;
    }
    if (out.path.length) {
      const you = out.path[out.path.length - 1];
      you.wind_at_min = arr; you.wind_eta_min = out.wind.eta_min;
    }
    return out;
  }

  // When the cooler air reached this point, going by nearby thermometers
  // (twin of _cool_arrival in forecast_point.py: see there for the reasons).
  function coolArrival(therm, nowMs, v, t0) {
    const rows = therm.slice().sort(byDistId);
    if (rows.length && rows[0]._dist <= NEAREST_KM && rows[0].cool_at) {
      return Math.min(0.0, relMin(rows[0].cool_at, nowMs) - 60.0 * rows[0]._along / v);
    }
    const yes = [];
    let no = 0;
    for (const r of rows) {
      if (yes.length + no >= NEAREST_VOTES) break;
      if (r.cool_at) {
        const here = relMin(r.cool_at, nowMs) - 60.0 * r._along / v;
        if (here <= t0) yes.push(here); else no += 1;
      } else if (r._along <= LEVEL_KM) no += 1;
    }
    return yes.length > no ? median(yes) : null;
  }

  function forecastOne(fs, lat, lon, history, elapsedMin, allowPrevious) {
    const nowMs = Date.parse(fs.now);
    const t0 = elapsedMin;
    const out = {
      inside: insideCoverage(lat, lon), kind: fs.kind || "none", state: "quiet",
      window: null, wind: null, cool: null, previous: null, distance_km: null,
      spread80_min: null, confidence: null, expected_drop: null, path: [],
      path_summary: "", temp_now: null, nearest_station: null,
    };

    const fr = fs.front || null;
    const bearing = fr && fr.bearing_deg != null ? fr.bearing_deg : 70.0;
    const u = unit(bearing), n = [u[1], -u[0]];
    const rows = [];
    for (const s of fs.stations || []) {
      if (s.lat == null) continue;
      const [x, y] = toXY(s.lat, s.lon, lat, lon);
      rows.push(Object.assign({}, s, {
        _dist: Math.sqrt(x * x + y * y), _along: x * u[0] + y * u[1], _cross: x * n[0] + y * n[1],
      }));
    }
    const withTemp = rows.filter(r => r.temp != null);
    if (withTemp.length) {
      const nearest = withTemp.slice().sort(byDistId)[0];
      out.temp_now = nearest.temp; out.nearest_station = nearest.name;
    }
    let cdfs = { wind: null, cool: null };
    if (!out.inside) { out.state = "outside"; return [out, cdfs]; }
    if (out.kind === "none" || !fr) return [out, cdfs];

    // ---- What nearby stations say has already happened here ----
    const live = rows.filter(r => r.state !== "inactive");
    let near = live.filter(r => r._dist <= NEAR_KM);
    if (!near.length) near = live.filter(r => r._dist <= NEAR_FALLBACK_KM).sort(byDistId).slice(0, 2);
    const windSeen = near.filter(r => r.wind_at).map(r => relMin(r.wind_at, nowMs));
    const therm = near.filter(r => !r.wind_only);
    let windArr = near.length && windSeen.length * 2 >= near.length ? median(windSeen) : null;
    let coolArr = coolArrival(therm, nowMs, fr.speed_kmh, t0);

    // ---- Distance from the front line, along the bearing ----
    const [fx, fy] = toXY(fr.lat, fr.lon, lat, lon);
    const aFront = fx * u[0] + fy * u[1];
    const d = -aFront;
    out.distance_km = rnd(d, 1);
    const sp = { mu: fr.speed_kmh, sigma: fr.speed_sigma_kmh, vmin: fr.speed_min_kmh, vmax: fr.speed_max_kmh };
    const lead = fs.wind_lead_km || 0.0;
    const kind = out.kind;

    if (!near.length) {
      if (kind !== "wind_only" && d < -PASSED_MARGIN_KM) coolArr = 60.0 * d / sp.mu;
      if ((d - lead) < -PASSED_MARGIN_KM) windArr = 60.0 * (d - lead) / sp.mu;
    }
    if (kind === "single") windArr = coolArr;            // one sharp change: they come together
    if (kind === "wind_only") coolArr = null;

    // ---- Local state ----
    if (coolArr != null) out.state = t0 - coolArr <= ARRIVED_HOLD_MIN ? "arrived" : "quiet";
    else if (kind === "wind_only" && windArr != null) out.state = t0 - windArr > ARRIVED_HOLD_MIN ? "quiet" : "wind_only";
    else out.state = kind;

    // ---- Arrival distributions ----
    let coolCdf = null, windCdfF = null, windImminent = false, coolImminent = false;
    const pw = normalWeights(fr.position_sd_km || 0.0);
    if (["two_stage", "single", "wind_only"].includes(out.state)) {
      if (kind === "wind_only") {
        if (windArr == null) [windCdfF, windImminent] = futureCdf(t => blurCdf(t, d, sp, pw, NO_BLUR), t0);
      } else {
        [coolCdf, coolImminent] = futureCdf(t => blurCdf(t, d, sp, pw, NO_BLUR), t0);
        if (kind === "two_stage" && windArr == null) {
          const gw = normalWeights((fs.gap && fs.gap.sd) || 20.0);
          const dw = d - lead;
          [windCdfF, windImminent] = futureCdf(t => blurCdf(t, dw, sp, pw, gw), t0);
        }
      }
    }

    // One sharp change: the wind arrives with the cooler air.
    cdfs = { wind: windCdfF || (kind === "single" && windArr == null ? coolCdf : null), cool: coolCdf };

    // ---- Window ----
    const nowLocal = localEpochMin(fs.now);
    let start;
    if (out.state === "arrived") {
      const prev = allowPrevious ? previousForecast(history, lat, lon, nowMs, coolArr) : null;
      if (prev) { out.previous = prev; start = prev.window_start_min; }
      else start = windowStart(nowLocal, Math.min(coolArr - 90.0, windArr != null ? windArr : coolArr));
    } else {
      let ref = t0 - 15.0;
      if (windArr != null && t0 - WIND_WINDOW_MAX_MIN <= windArr && windArr < ref) ref = windArr;
      start = windowStart(nowLocal, ref);
    }
    let windProbs = windCdfF ? largestRemainder(binProbs(windCdfF, start)) : null;
    let coolProbs = coolCdf ? largestRemainder(binProbs(coolCdf, start)) : null;
    const later = !!((windProbs && windProbs[windProbs.length - 1]) || (coolProbs && coolProbs[coolProbs.length - 1]));
    if (!later) {
      windProbs = windProbs ? windProbs.slice(0, N_BINS) : null;
      coolProbs = coolProbs ? coolProbs.slice(0, N_BINS) : null;
    }
    out.window = { start_min: start, bin_minutes: BIN_MINUTES, bins: N_BINS, later: later };
    out.wind = { arrived_min: windArr, probs: windProbs, imminent: windImminent, eta_min: windCdfF ? quantile(windCdfF, 0.5) : null };
    out.cool = { arrived_min: coolArr, probs: coolProbs, imminent: coolImminent, eta_min: coolCdf ? quantile(coolCdf, 0.5) : null };

    const main = coolCdf || windCdfF;
    if (main) {
      const spread = quantile(main, 0.9) - quantile(main, 0.1);
      out.spread80_min = rnd(spread, 1);
      out.confidence = spread < CONF_HIGH_MIN ? "high" : spread <= CONF_MED_MIN ? "medium" : "low";
    }

    // ---- Path to this point ----
    const path = selectPath(rows);
    const v = sp.mu;
    const eta = (along, off) => { const hrs = (along - (aFront + off)) / v; return hrs > 0 ? 60.0 * hrs : null; };
    const showEtas = out.state !== "quiet";
    const prow = path.map(r => {
      const wa = relMin(r.wind_at, nowMs), ca = relMin(r.cool_at, nowMs);
      return {
        name: r.name, km_away: rnd(Math.abs(r._along)), wind_only: !!r.wind_only,
        wind_at_min: wa, cool_at_min: ca, drop_c: r.drop_c != null ? r.drop_c : null,
        wind_eta_min: wa == null && showEtas ? eta(r._along, lead) : null,
        cool_eta_min: ca == null && showEtas && kind !== "wind_only" && !r.wind_only ? eta(r._along, 0.0) : null,
      };
    });
    const you = { name: "You", km_away: 0, wind_only: false, drop_c: null,
      wind_at_min: windArr, cool_at_min: coolArr, wind_eta_min: out.wind.eta_min, cool_eta_min: out.cool.eta_min };
    if (kind === "single" && windArr == null) you.wind_eta_min = you.cool_eta_min;
    out.path = prow.concat([you]);
    out.path_summary = describePath(out.path, fs.gap ? fs.gap.minutes : null);

    let drops = path.filter(r => r.drop_c != null).map(r => r.drop_c);
    if (drops.length < 2) drops = rows.filter(r => r.state === "cooled" && r.drop_c != null && r.drop_c >= COOLED_MIN_DROP_C).map(r => r.drop_c);
    if (drops.length) out.expected_drop = [Math.floor(Math.min(...drops)), Math.ceil(Math.max(...drops))];
    return [out, cdfs];
  }

  function previousForecast(history, lat, lon, nowMs, coolArrMin) {
    if (!history || !history.length) return null;
    for (let i = history.length - 1; i >= 0; i--) {
      const h = history[i];
      const offset = (Date.parse(h.now) - nowMs) / 60000.0;
      if (offset >= coolArrMin) continue;
      const f = forecastFor(h, lat, lon, null, 0.0, false);
      if (["two_stage", "single", "wind_only"].includes(f.state)) {
        return { kind: f.kind, window_start_min: f.window.start_min + offset, later: f.window.later,
                 wind_probs: f.wind.probs, cool_probs: f.cool.probs, made_min: offset };
      }
    }
    return null;
  }

  function selectPath(rows) {
    const cands = rows.filter(r => r.state !== "inactive" && -PATH_MAX_KM <= r._along && r._along < -3
                                   && Math.abs(r._cross) <= PATH_CORRIDOR_KM);
    const key = r => Math.abs(r._cross) + (r.temp != null ? 0 : 15);
    cands.sort((a, b) => (key(a) !== key(b) ? key(a) - key(b) : (a.id < b.id ? -1 : a.id > b.id ? 1 : 0)));
    let picked = [];
    for (const r of cands) {
      if (picked.every(p => Math.abs(r._along - p._along) >= PATH_MIN_SPACING_KM)) picked.push(r);
    }
    const idCmp = (a, b) => (a.id < b.id ? -1 : a.id > b.id ? 1 : 0);
    picked.sort((a, b) => (a._along !== b._along ? b._along - a._along : idCmp(a, b)));
    picked = picked.slice(0, PATH_MAX_ROWS);
    picked.sort((a, b) => (a._along !== b._along ? a._along - b._along : idCmp(a, b)));
    return picked;
  }

  function describePath(rows, gapMinutes) {
    const seen = [];
    for (const r of rows) {
      const w = r.wind_at_min, c = r.cool_at_min;
      if (w != null && c != null && c >= w) seen.push([c - w, r]);
    }
    if (gapMinutes == null || !seen.length) return "No station on the way here has had both the wind change and the cooler air yet.";
    if (gapMinutes <= SINGLE_GAP_MAX_MIN) return "The wind change and the cooler air are arriving together as one sharp change.";
    const m = gapMinutes;
    let phrase;
    if (m < 20) phrase = "a few minutes";
    else if (50 <= m && m <= 70) phrase = "about an hour";
    else if (m > 70) phrase = "about " + numStr(rnd(m / 60.0, 1)) + " hours";
    else phrase = "about " + numStr(rnd(m / 5.0) * 5) + " minutes";
    let text = "The wind arrives " + phrase + " before the cooler air";
    if (seen.length >= 2) {
      const [g1, r1] = seen[0], [g2, r2] = seen[seen.length - 1];
      const span = Math.abs(r1.km_away - r2.km_away), diff = g2 - g1;
      if (span >= 20) {
        if (Math.abs(diff) < 15) text += ", and that gap has held steady for the last " + numStr(span) + " km";
        else if (diff > 0) text += ", and that gap has grown from " + numStr(rnd(g1)) + " to " + numStr(rnd(g2)) + " min over the last " + numStr(span) + " km";
        else text += ", and that gap has shrunk from " + numStr(rnd(g1)) + " to " + numStr(rnd(g2)) + " min over the last " + numStr(span) + " km";
      }
    }
    return text + ".";
  }

  global.ForecastPoint = { forecastFor, insideCoverage, COVERAGE, N_BINS, BIN_MINUTES, _internal: { erf, largestRemainder } };
})(typeof window !== "undefined" ? window : this);
