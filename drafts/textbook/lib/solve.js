// Values of the solution of y' = f(t, y) at given times, for the models that a page calculates itself.
// Runge-Kutta method of order 5 with an estimate of the error of order 4 (Dormand and Prince, 1980).
// A page gets this file only if one of its graphs calls Book.solve.
(() => {
  const A = [[], [1 / 5], [3 / 40, 9 / 40], [44 / 45, -56 / 15, 32 / 9], [19372 / 6561, -25360 / 2187, 64448 / 6561, -212 / 729],
    [9017 / 3168, -355 / 33, 46732 / 5247, 49 / 176, -5103 / 18656], [35 / 384, 0, 500 / 1113, 125 / 192, -2187 / 6784, 11 / 84]];
  const C = A.map((row) => row.reduce((sum, a) => sum + a, 0));
  const ERROR = [71 / 57600, 0, -71 / 16695, 71 / 1920, -17253 / 339200, 22 / 525, -1 / 40];

  /**
   * The state at each time. `start` is the state at `times[0]`, an array, and `f(t, y)` gives its rates as an array.
   * Each step has an estimated error of at most `tol` times the size of each component. `small` is the size below which a
   * component counts as zero. More than `most` steps are an error and not a wrong curve.
   */
  function solve(f, start, times, { tol = 1e-7, small = 1e-12, most = 20000 } = {}) {
    const states = [start];
    let t = times[0], y = start, rate = f(t, y), step = (times[times.length - 1] - t) * 1e-6, steps = 0;
    for (const end of times.slice(1)) {
      while (t < end) {
        if (++steps > most) throw new Error(`no solution within ${most} steps, at ${t}`);
        const last = t + step >= end, h = last ? end - t : step, k = [rate];
        let next = y;
        for (let s = 1; s < 7; s++) {
          next = y.map((v, i) => v + h * A[s].reduce((sum, a, j) => sum + a * k[j][i], 0));
          k.push(f(t + C[s] * h, next));
        }
        const error = Math.max(...y.map((v, i) => Math.abs(h * ERROR.reduce((sum, e, j) => sum + e * k[j][i], 0)) / (tol * Math.max(Math.abs(v), Math.abs(next[i]), small))));
        if (error <= 1) { t = last ? end : t + h; y = next; rate = k[6]; }
        const factor = Number.isFinite(error) ? Math.min(5, Math.max(0.2, 0.9 * (error || 1e-10) ** -0.2)) : 0.2;
        if (error > 1 || !last || !Number.isFinite(error)) step = h * factor;
        else step = Math.max(step, h * factor);
        if (!(step > 1e-15 * Math.abs(t || step))) throw new Error(`the steps become too small at ${t}`);
      }
      states.push(y);
    }
    return states;
  }

  if (typeof window !== "undefined" && window.Book) window.Book.solve = solve;
  if (typeof module !== "undefined") module.exports = { solve };
})();
