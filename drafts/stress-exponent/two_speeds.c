/* Edge dislocations with an obstacle strength. This is ../creep-exponent/dislocations.c with another
   velocity law and the corresponding time step. Called by two_speeds.py.

   Straight edge dislocations of both signs in a square periodic cell, with glide, climb, creation and
   annihilation. Units: mu b/(2 pi (1-nu)) = 1, glide mobility of a free dislocation times b = 1.

   Speed: glide  m f_x, climb  eta m f_y, with f = applied + inner force per b. m = 1 above the
   obstacle strength. The mobility is reduced, m = 1/slow, as long as |f| does not exceed `strength`.
   Creation: a dislocation that has glided a random distance with mean `path` makes a pair at a random
   place, `width` apart on one glide plane so that the load drives it open. An empty cell makes one too.
   Annihilation: two of opposite sign that come closer than `core`.
   Strain: slip by glide, and the slip between the two of a pair when it is made or vanishes. */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#define G 256
#define PI 3.14159265358979323846
#define MOST 6000

static void push(double x, double y, double *f) {
  double q = x * x + y * y, d = 1 / (q * q);
  f[0] = x * (x * x - y * y) * d;
  f[1] = y * (3 * x * x + y * y) * d;
}

/* all copies of a cell with side 1, x and y in [-1/2, 1/2] */
void periodic(double x, double y, double *f) {
  f[0] = 0;
  f[1] = -4 * PI * y; /* no mean stress */
  for (int k = -5; k <= 5; k++) {
    double Y = 2 * PI * (y - k), c = cosh(Y), s = sinh(Y), a = cos(2 * PI * x), d = c - a;
    f[0] += PI * sin(2 * PI * x) * (d - Y * s) / (d * d);
    f[1] += 2 * PI * s / d + PI * Y * (1 - c * a) / (d * d);
  }
}

static double smooth[2][(G + 1) * (G + 1)];

void prepare(void) {
  for (int i = 0; i <= G; i++)
    for (int j = 0; j <= G; j++) {
      double x = (double)i / G - 0.5, y = (double)j / G - 0.5, near[2], sum[2];
      if (i == G / 2 && j == G / 2) x = 1e-3, y = 1e-3;
      periodic(x, y, sum);
      push(x, y, near);
      for (int k = 0; k < 2; k++) smooth[k][i * (G + 1) + j] = sum[k] - near[k];
    }
}

static inline double wrap(double x) { return x - floor(x + 0.5); }

static double px[MOST + 8], py[MOST + 8], ps[MOST + 8]; /* place in units of the cell, and sign */

/* Force on number i from all others. near: smallest distance squared to any other, meet: to one of the
   opposite sign. The dislocation itself is at the distance 1 / tiny and adds nothing. */
static void pushes(int i, int n, double *f, double *near, double *meet) {
  double x0 = px[i], y0 = py[i], s0 = ps[i], fx = 0, fy = 0, q0 = 1, q1 = 1;
#pragma GCC ivdep
  for (int j = 0; j < n; j++) {
    double x = x0 - px[j], y = y0 - py[j];
    x -= floor(x + 0.5), y -= floor(y + 0.5);
    double q = x * x + y * y, self = j == i ? 1.0 : 0.0, other = 1.0 - self;
    double d = other / ((q + self) * (q + self));
    double u = (x + 0.5) * G, v = (y + 0.5) * G;
    int a = (int)u, b = (int)v;
    a = a < G ? a : G - 1, b = b < G ? b : G - 1;
    u -= a, v -= b;
    int k = a * (G + 1) + b;
    double p = (1 - u) * (1 - v), r = (1 - u) * v, s = u * (1 - v), t = u * v, w = s0 * ps[j];
    double gx = p * smooth[0][k] + r * smooth[0][k + 1] + s * smooth[0][k + G + 1] + t * smooth[0][k + G + 2];
    double gy = p * smooth[1][k] + r * smooth[1][k + 1] + s * smooth[1][k + G + 1] + t * smooth[1][k + G + 2];
    fx += w * (x * (x * x - y * y) * d + other * gx);
    fy += w * (y * (3 * x * x + y * y) * d + other * gy);
    double far = q + self, away = w < 0 ? far : 1.0;
    q0 = far < q0 ? far : q0;
    q1 = away < q1 ? away : q1;
  }
  f[0] = fx, f[1] = fy, *near = q0, *meet = q1;
}

static uint64_t seed;
static double draw(void) {
  seed ^= seed << 13, seed ^= seed >> 7, seed ^= seed << 17;
  return ((seed >> 11) + 0.5) / 9007199254740992.0;
}

typedef struct { double x, y, s, left; } Line;

static int make(Line *a, int n, double cell, double path, double width) {
  double x = draw(), y = draw(), h = width / cell / 2;
  Line p = {x + h, y, 1, -path * log(draw())}, q = {x - h, y, -1, -path * log(draw())};
  a[n] = p, a[n + 1] = q;
  return n + 2;
}

/* fine: factor on the time step, 1 as in ../creep-exponent.
   out: strain after `skip` until `time`, mean number, events. Returns the number of steps, or minus one
   if there are too many dislocations. */
long run(double stress, double cell, double core, double path, double width, double strength, double slow,
         double eta, double skip, double time, double fine, uint64_t start, double *out) {
  static Line a[MOST + 8];
  static double f[MOST + 8][2];
  static double close[MOST + 8];
  int n = 0;
  long steps = 0;
  double t = 0, strain = 0, number = 0, made = 0;
  seed = start * 2654435769u + 88172645463325252u;
  for (int k = 0; k < 50; k++) draw();
  int first = (int)(cell * cell * stress * stress / 20) + 1;
  for (int k = 0; k < first; k++) n = make(a, n, cell, path, width);
  while (t < time) {
    int gone = 0;
    for (int i = 0; i < n; i++) px[i] = a[i].x, py[i] = a[i].y, ps[i] = a[i].s;
    for (int i = 0; i < n; i++) {
      double meet;
      pushes(i, n, f[i], &close[i], &meet);
      if (meet * cell * cell < core * core && a[i].s) {
        for (int j = 0; j < n; j++) {
          double x = wrap(px[i] - px[j]), y = wrap(py[i] - py[j]);
          if (a[i].s * a[j].s < 0 && (x * x + y * y) * cell * cell < core * core) {
            /* the last piece of slip, that closes the pair */
            if (t >= skip) strain -= a[i].s * x / cell;
            a[i].s = a[j].s = 0, gone = 1;
            break;
          }
        }
      }
    }
    if (gone) {
      int k = 0;
      for (int i = 0; i < n; i++)
        if (a[i].s) a[k++] = a[i];
      n = k;
      if (!n) {
        n = make(a, n, cell, path, width);
        if (t >= skip) strain += width / (cell * cell);
      }
      continue;
    }
    double dt = 0.02 * time, rate = 0;
    for (int i = 0; i < n; i++) {
      double glide = f[i][0] / cell + a[i].s * stress, climb = f[i][1] / cell;
      double m = hypot(glide, climb) > strength ? 1 : 1 / slow;
      f[i][0] = m * glide, f[i][1] = m * eta * climb;
      double d = sqrt(close[i]) * cell, v = hypot(f[i][0], f[i][1]);
      if (fine * 0.1 * d * d / m < dt) dt = fine * 0.1 * d * d / m;
      if (v * dt > fine * 0.1 * d) dt = fine * 0.1 * d / v;
      if (v * dt > fine * 0.2 / stress) dt = fine * 0.2 / stress / v;
      rate += a[i].s * f[i][0];
    }
    if (t >= skip) strain += rate * dt / (cell * cell), number += n * dt;
    t += dt, steps++;
    int old = n;
    for (int i = 0; i < old; i++) {
      a[i].x = wrap(a[i].x + f[i][0] * dt / cell), a[i].y = wrap(a[i].y + f[i][1] * dt / cell);
      a[i].left -= fabs(f[i][0]) * dt;
      if (a[i].left < 0) {
        a[i].left = -path * log(draw());
        n = make(a, n, cell, path, width), made++;
        if (t >= skip) strain += width / (cell * cell);
        if (n > MOST) return -1;
      }
    }
  }
  out[0] = strain / (time - skip), out[1] = number / (time - skip) / (cell * cell), out[2] = made;
  return steps;
}
