#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <utility>
// Exact inequalities for the two paths along the six neighbors.
// Coordinates are in units 1/S. Scores are in units 1/(10^6 S^2).
#ifdef NDEBUG
#error "Keep assertions on."
#endif
using namespace std;
using I = long long;
using J = __int128_t;
constexpr I S = 65536, S2 = S * S, V = 1000000;
using Pt = pair<I, I>;
// potential coefficients
constexpr I w[4][4][10] = {
    {{0, 0, 211000, 0, 230000, 0, 0, -286000, 0, -29000}},
    {{0, 0, 312000, 0, -121000, 0, 0, -651000, 0, -160000}},
    {{0, 0, 233730, 0, -928510, 0, 0, -1579660, 0, -188600},
     {950, -155560, 300430, -42300, -185210, -43830, 5500, -691900, 127980,
      -95190},
     {430, 61270, 281600, -44570, 35970, -44740, -279610, -653680, -13350,
      -114940},
     {0, 0, 266880, 0, 61910, 0, 0, -526890, 0, -142430}},
    {{0, 0, 704260, 0, 847530, 0, 0, 232440, 0, -242200},
     {460, -249700, 269850, -84280, -158050, -89250, 224740, -675390, 111570,
      -114700},
     {190, 74600, 258400, -29380, 87200, -38940, -288740, -677490, -61850,
      -131250},
     {0, 0, 247850, 0, 128280, 0, 0, -515930, 0, -148440}}};
I sq(I t) { return t * t; }
I ab(I t) { return t < 0 ? -t : t; }
I root(I v) {
  I l = 0, r = 100 * S;
  assert(0 <= v && v < sq(r));
  while (l + 1 < r) {
    I m = (l + r) / 2;
    if (sq(m) <= v)
      l = m;
    else
      r = m;
  }
  return l;
}
struct Cell {
  Pt v[3];
  I f[3];
  I loss;
  int k, dep;
};
// 0: a long ring edge; 1: all radial components >= -.30;
// 2: the chosen component belongs to [-.53,-.30]; 3: <= -.53.
int test, id;
I nn, dd;
I weight, limit;
I point(int k, int role, I a, I b, I cap1, I cap2) {
  // Table columns 1, b, t, b^2, bt, t^2, b^3, b^2 t, bt^2, t^3.
  I t = 2 * a - b;
  auto co = w[test][k];
  J val = co[0] * S2 + co[1] * b * S + co[2] * t * S + co[3] * b * b +
          co[4] * b * t + co[5] * t * t;
  val += (J(co[6]) * b * b * b + J(co[7]) * t * b * b + J(co[8]) * t * t * b +
          J(co[9]) * t * t * t) /
         S;
  if (!test) val -= J(327000) * t * b * b * b / S2;
  if (role) val = -val;
  val += 750000 * b * S + 827 * weight * max(0LL, -b) * S;
  // In test 3, use a concave minorant for each positive part at site 0.
  if (test == 3) {
    I h = 1 + root((3 * sq(b + (k ? 0 : S)) + sq(t)) / 3);
    if (k == 0)
      val += 42500 * cap1 * (652 * S - 1000 * h) * S / 1000 +
             25000 * cap2 * (572 * S - 1000 * h) * S / 1000;
    else {
      I p = 10000 * h - (k == 1 ? 2679 * S : 0);
      val -= 42500 * max(0LL, p - 800 * S) * S / 10000 +
             25000 * max(0LL, p - 1600 * S) * S / 10000;
    }
  }
  return (I)val - 10;
}
Cell make(Pt a, Pt b, Pt c, int role, int dep) {
  int k = test <= 1 ? 0 : id + role;
  Cell t = {{a, b, c}, {0, 0, 0}, 0, role, dep};
  I d = 0, rr = 0;
  for (int i = 0; i < 3; i++) {
    auto [x, y] = t.v[i];
    auto [xx, yy] = t.v[(i + 1) % 3];
    d = max({d, ab(y - yy), ab((2 * x - y) - (2 * xx - yy))});
    rr += root((3 * sq(S + y) + sq(2 * x - y)) / 3);
  }
  for (int i = 0; i < 3; i++)
    t.f[i] = point(k, role, t.v[i].first, t.v[i].second,
                   1000 * rr <= 3 * 652 * S, 1000 * rr <= 3 * 572 * S);
  t.loss = 3000000 * sq(d);
  return t;
}
const Pt pts[7] = {{S, S}, {0, S}, {-S, 0}, {-S, -S}, {0, -S}, {S, 0}, {S, S}};
Cell init(int i, int role) { return make({0, 0}, pts[i], pts[i + 1], role, 0); }
array<Cell, 4> split(const Cell& t) {
  auto mid = [](Pt a, Pt b) {
    assert((a.first + b.first) % 2 == 0 && (a.second + b.second) % 2 == 0);
    return Pt{(a.first + b.first) / 2, (a.second + b.second) / 2};
  };
  assert(t.dep < 16);
  Pt a = t.v[0], b = t.v[1], c = t.v[2], u = mid(a, b), v = mid(b, c),
     z = mid(c, a);
  int k = t.k, p = t.dep + 1;
  return {make(a, u, z, k, p), make(b, v, u, k, p), make(c, z, v, k, p),
          make(u, v, z, k, p)};
}
bool bad(const Cell& x) {
  I l = S, r = -S;
  for (auto [a, b] : x.v) {
    l = min(l, b);
    r = max(r, b);
  }
  if (!test) return false;
  if (test == 1) return 10 * r < -3 * S;
  if (test == 2)
    return 100 * r < -53 * S || (id == 0 && !x.k && 10 * l > -3 * S);
  return id == 0 && !x.k ? 100 * l > -53 * S : 2 * r < -S;
}
bool check(const Cell& x, const Cell& y) {
  if (bad(x) || bad(y)) return true;
  I P = -10 * S, p = 10 * S, Q = -10 * S, q = 10 * S, H = 0;
  I M[9], L[9], R[9];
  int h = 0;
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++) {
      auto [a, b] = x.v[i];
      auto [z, d] = y.v[j];
      I c = d - z, m = S + a + c, n = 2 * b - a - 2 * d + c;
      L[h] = m;
      R[h] = n;
      M[h++] = x.f[i] + y.f[j] + V * (a * d + b * c - a * c) - x.loss - y.loss -
               limit * S2;
      P = max(P, m);
      p = min(p, m);
      Q = max(Q, n);
      q = min(q, n);
      H = max(H, 3 * m * m + n * n);
    }
  if (H < (test ? 3 : 9) * S2 || 2 * P < S || max(q, -Q) > 3 * P) return true;
  I low = 3 * sq(max(0LL, p)) + sq(max({0LL, q, -Q}));
  if (low > (test ? 9 : 14) * S2) return true;
  if (x.dep < 2 || y.dep < 2) return false;
  I f = 1490 * weight;
  if (!test) {
    I t = max(732050LL, (root(low / 3) - S) * V / S);
    if (*min_element(M, M + 9) + J(t) * 1490 * S2 / 1000 > 0) return true;
  }
  // The lower bound on the length increment is the positive
  // part of (3 u m+v n-K)/K. Check compatibility of the nine
  // intervals of multipliers for this affine minorant.
  I u = P + p, v = Q + q;
  I K = (root(3 * (3 * u * u + v * v)) + 1) * S;
  for (int i = 0; i < 9; i++)
    if (M[i] < 0) {
      I a = 3 * u * L[i] + v * R[i] - K;
      if (a <= 0 || J(M[i]) * K + J(f) * S2 * a < 0) return false;
      for (int j = 0; j < 9; j++) {
        I b = 3 * u * L[j] + v * R[j] - K;
        if (b < 0 && J(M[j]) * a < J(M[i]) * b) return false;
      }
    }
  return true;
}
bool go(const Cell& x, const Cell& y) {
  nn++;
  dd = max({dd, (I)x.dep, (I)y.dep});
  if (check(x, y)) return true;
  if (x.dep + y.dep == 30) {
    printf("fail %d %d (%.8lf %.8lf) (%.8lf %.8lf)\n", test, id,
           double(x.v[0].first) / S, double(x.v[0].second) / S,
           double(y.v[0].first) / S, double(y.v[0].second) / S);
    return false;
  }
  if (x.dep <= y.dep) {
    for (auto t : split(x))
      if (!go(t, y)) return false;
  } else
    for (auto t : split(y))
      if (!go(x, t)) return false;
  return true;
}
int main() {
  for (test = 0; test <= 3; test++) {
    for (auto& row : w[test]) {
      I H = 2 * (ab(row[3]) + ab(row[4]) + ab(row[5])) + 6 * ab(row[6]) +
            8 * ab(row[7]) + 10 * ab(row[8]) + 12 * ab(row[9]);
      if (!test) H += 327000 * 18;
      assert(H <= 24000000);
    }
    for (id = 0; id < (test > 1 ? 3 : 1); id++) {
      weight = test == 1 ? 800 : test == 2 ? 896 : 1000;
      limit = test == 0   ? 250000
              : test == 1 ? -4000
              : test == 2 ? (id ? -5000 : 48000)
                          : (id ? -4000 : 108000);
      nn = dd = 0;
      bool ok = true;
      for (int i = 0; i < 6 && ok; i++)
        for (int j = 0; j < 6 && ok; j++) ok = go(init(i, 0), init(j, 1));
      printf("test %d id%d %d pairs %lld dep %lld\n", test, id, (int)ok, nn,
             dd);
      fflush(stdout);
      assert(ok);
    }
  }
}
