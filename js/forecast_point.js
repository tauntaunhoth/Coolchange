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
  const ARRIVED_HOLD_MIN = 180, WIND_WINDOW_MAX_MIN = 120;
  const IMMINENT_FRACTION = 0.2, PASSED_MARGIN_KM = 5.0;
  const CONF_HIGH_MIN = 30, CONF_MED_MIN = 60, SINGLE_GAP_MAX_MIN = 10;
  const PATH_CORRIDOR_KM = 55.0, PATH_MAX_KM = 320.0, PATH_MAX_ROWS = 7, PATH_MIN_SPACING_KM = 15.0;
  const COOLED_MIN_DROP_C = 3.0;
  const COVERAGE = { lat_min: -39.3, lat_max: -33.9, lon_min: 140.9, lon_max: 150.1 };
  const KM_PER_DEG_LAT = 110.57, KM_PER_DEG_LON_EQ = 111.32;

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
  function gapWeights(sd) {
    const jMax = Math.floor(3.0 * sd);
    if (jMax < 1) return [[0, 1.0]];
    const raw = [];
    for (let j = -jMax; j <= jMax; j++) raw.push([j, Math.exp(-0.5 * (j / sd) * (j / sd))]);
    let total = 0.0;
    for (const [, w] of raw) total += w;
    return raw.map(([j, w]) => [j, w / total]);
  }
  function windCdf(t, dist, sp, weights) {
    let s = 0.0;
    for (const [j, w] of weights) s += w * arrivalCdf(t - j, dist, sp);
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
    if (!out.inside) { out.state = "outside"; return out; }
    if (out.kind === "none" || !fr) return out;

    // ---- What nearby stations say has already happened here ----
    const live = rows.filter(r => r.state !== "inactive");
    let near = live.filter(r => r._dist <= NEAR_KM);
    if (!near.length) near = live.filter(r => r._dist <= NEAR_FALLBACK_KM).sort(byDistId).slice(0, 2);
    const windSeen = near.filter(r => r.wind_at).map(r => relMin(r.wind_at, nowMs));
    const therm = near.filter(r => !r.wind_only);
    const coolSeen = therm.filter(r => r.cool_at).map(r => relMin(r.cool_at, nowMs));
    let windArr = near.length && windSeen.length * 2 >= near.length ? median(windSeen) : null;
    let coolArr = therm.length && coolSeen.length * 2 >= therm.length ? median(coolSeen) : null;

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
    if (kind === "single" && coolArr != null && windArr == null) windArr = coolArr;
    if (kind === "wind_only") coolArr = null;

    // ---- Local state ----
    if (coolArr != null) out.state = t0 - coolArr <= ARRIVED_HOLD_MIN ? "arrived" : "quiet";
    else if (kind === "wind_only" && windArr != null) out.state = t0 - windArr > ARRIVED_HOLD_MIN ? "quiet" : "wind_only";
    else out.state = kind;

    // ---- Arrival distributions ----
    let coolCdf = null, windCdfF = null, windImminent = false, coolImminent = false;
    if (["two_stage", "single", "wind_only"].includes(out.state)) {
      if (kind === "wind_only") {
        if (windArr == null) [windCdfF, windImminent] = futureCdf(t => arrivalCdf(t, d, sp), t0);
      } else {
        [coolCdf, coolImminent] = futureCdf(t => arrivalCdf(t, d, sp), t0);
        if (kind === "two_stage" && windArr == null) {
          const gw = gapWeights((fs.gap && fs.gap.sd) || 20.0);
          const dw = d - lead;
          [windCdfF, windImminent] = futureCdf(t => windCdf(t, dw, sp, gw), t0);
        }
      }
    }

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
    return out;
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
