#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <unordered_map>
#include <utility>
// The two ring checks in MoveHole.md. S scales coordinates. A sector
// score is in units of 1/(1000*S^2). A single vertex fee uses 1/(1000*S).
#ifdef NDEBUG
#error "Keep assertions enabled."
#endif
using namespace std;
using I = long long;
constexpr I S = 65536, UNIT = 1000 * S * S, INF = 20 * UNIT;
constexpr I RATE = 414, CAP = 189 * S, NU = 40,
            M = (732051 * S + 999999) / 1000000;
using Pt = pair<I, I>;
struct Cell {
  Pt p[3];
  I c[3];
  I zmin, zmax, gmin, amin, bmin, bmax, rad;
  int level, id;
};
I sq(I a) { return a * a; }
I g(I a) { return min(CAP, max(0LL, RATE * a)); }
// All three ray projections have fixed signs on the initial triangle.
// For g's last positive part, use one affine minorant on the whole cell.
Cell make(Pt a, Pt b, Pt c, int lev, int id) {
  Cell h;
  h.level = lev;
  h.id = id;
  h.zmin = h.zmax = 0;
  h.bmin = min({a.second, b.second, c.second});
  h.bmax = max({a.second, b.second, c.second});
  h.p[0] = a;
  h.p[1] = b;
  h.p[2] = c;
  h.amin = S;
  h.gmin = UNIT;
  h.rad = 0;
  I t[3][3], w[3];
  for (int i = 0; i < 3; i++) {
    auto [x, y] = h.p[i];
    t[i][0] = -x;
    t[i][1] = -y;
    t[i][2] = x - y;
    h.amin = min(h.amin, 2 * x - y);
    h.rad = max(h.rad, 3 * sq(S + y) + sq(y - 2 * x));
  }
  for (int j = 0; j < 3; j++) {
    I l = min({t[0][j], t[1][j], t[2][j]}),
      r = max({t[0][j], t[1][j], t[2][j]});
    assert(l >= 0 || r <= 0);
    w[j] = l + r >= 2 * M;
    h.zmin = max({h.zmin, l, -r});
    h.zmax = max({h.zmax, -l, r});
  }
  for (int i = 0; i < 3; i++) {
    h.c[i] = 0;
    for (int j = 0; j < 3; j++)
      h.c[i] += g(t[i][j]) + w[j] * RATE * (t[i][j] - M);
    h.gmin = min(h.gmin, h.c[i]);
  }
  return h;
}
const Pt pts[7] = {{S, S}, {0, S}, {-S, 0}, {-S, -S}, {0, -S}, {S, 0}, {S, S}};
Cell init(int i) { return make({0, 0}, pts[i], pts[i + 1], 0, 8 + i); }
// Only used as the first cell of an arm. Reflection permutes the two
// lateral ray fees, and we retain their sum at the corresponding vertex.
Cell flip(Cell h) {
  for (auto& v : h.p) v.first = v.second - v.first;
  return h;
}
array<Cell, 4> split(const Cell& t) {
  Pt a = t.p[0], b = t.p[1], c = t.p[2];
  assert(t.level < 12);
  auto mid = [](Pt x, Pt y) -> Pt {
    assert((x.first + y.first) % 2 == 0 && (x.second + y.second) % 2 == 0);
    return {(x.first + y.first) / 2, (x.second + y.second) / 2};
  };
  Pt ab = mid(a, b), bc = mid(b, c), ca = mid(c, a);
  int l = t.level + 1, n = 4 * t.id;
  return {make(a, ab, ca, l, n), make(ab, b, bc, l, n + 1),
          make(ca, bc, c, l, n + 2), make(ab, bc, ca, l, n + 3)};
}
I cnt = 0, cnt2 = 0, acnt = 0;
I rt(I x) {
  assert(x >= 0 && x <= 100 * S * S);
  I lo = 0, hi = 10 * S + 1;
  while (hi - lo > 1) {
    I m = (lo + hi) / 2;
    if (sq(m) > x)
      hi = m;
    else
      lo = m;
  }
  return lo;
}
I edge(const Cell& x, const Cell& y, bool good) {
  // x=(a,b); y=(d-c,d)
  cnt++;
  I P = -8 * S, pt = 8 * S, T = -8 * S, tt = 8 * S, H = 0;
  I ans = INF;
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++) {
      auto [a, b] = x.p[i];
      auto [r, d] = y.p[j];
      I c = d - r;
      I p = S + a + c, t = 2 * b - a - 2 * d + c;
      P = max(P, p);
      pt = min(pt, p);
      T = max(T, t);
      tt = min(tt, t);
      I m = 3 * p * p + t * t;
      H = max(H, m);
      // Evaluate the separately concave minorant at each of nine vertex pairs.
      I z = S * ((750 - NU) * (b + d) + 2 * NU * (a + c) + x.c[i] + y.c[j]) +
            1000 * (a * d + b * c - a * c);

      ans = min(ans, z);
    }
  if (H < 3 * S * S || 2 * P < S || max(tt, -T) > 3 * P) return INF;
  I low = 3 * sq(max(0LL, pt)) + sq(max({0LL, tt, -T}));
  if (low > 9 * S * S) return INF;
  I fee = 1000 * S * max(0LL, rt(low / 3) - S);
  ans += fee;
  if (good) ans = max(ans, 20 * S * (x.zmin + y.zmin));
  return ans;
}
constexpr int MAXL = 9;
constexpr I BIG = 320 * S;
constexpr I BORD = 460 * S;
// For a fixed middle cell y, bound the second sector by subdividing
// the last cell z. The boolean big asks for Z(z) at least .32.
I bestZ(const Cell& y, const Cell& z, I budget, bool big, I best, int mx) {
  if (z.bmax * 1000 < -BORD || (big && z.zmax * 1000 < BIG) ||
      y.gmin + z.gmin > budget)
    return best;
  I est = edge(y, z, true);
  if (est >= best) return best;
  if (z.level >= mx) return est;
  for (auto& u : split(z)) best = bestZ(y, u, budget, big, best, mx);
  return best;
}
unordered_map<I, I> memo;
I qmin(const Cell& y, int budget, bool big) {
  I key = y.id * 100LL + 2LL * budget + big;
  auto it = memo.find(key);
  if (it != memo.end()) return it->second;
  I best = INF;
  for (int i = 0; i < 6; i++)
    best = bestZ(y, init(i), (25LL * budget) * S, big, best, y.level);
  cnt2++;
  memo[key] = best;
  return best;
}
// Lower bound for the sum of the two sectors along one arm.
// A bound from an unfinished parent can already prune a child.
I one(const Cell& x, const Cell& y, int budget, bool big, I best, int mx,
      bool first) {
  if (first && y.zmax * 1000 < BIG) return best;
  if (y.bmax * 1000 < -BORD || y.gmin > 25LL * budget * S) return best;
  I est = edge(x, y, false);
  if (est >= best) return best;
  if (y.level >= 2) est += qmin(y, budget, big);
  if (est >= best) return best;
  if (y.level >= mx) return est;
  for (auto& u : split(y)) best = one(x, u, budget, big, best, mx, first);
  return best;
}
I one(const Cell& x, int budget, bool big, bool first = false) {
  I best = INF;
  for (int i = 0; i < 6; i++)
    best = one(x, init(i), budget, big, best, x.level, first);
  return best;
}
I minz[16];
// Ordinary sector pointing to the opposite vertex in the large-Z case.
I calcminz(const Cell& y, int budget, I best, int mx) {
  if (y.bmax * 1000 < -BORD || y.gmin > 25LL * budget * S) return best;
  if (best <= qmin(y, budget, true)) return best;
  if (y.level >= mx) return qmin(y, budget, true);
  for (auto& u : split(y)) best = calcminz(u, budget, best, mx);
  return best;
}
// Loop over the only possible exceptional vertex, after reflection.
// f,r refer to the two arms; fb,rb require a large last endpoint.
bool check(const Cell& x) {
  if (x.bmin * 1000 >= -BORD || x.amin > 0) return true;
  acnt++;
  int budget = int((750 * S - max(x.gmin, 2 * CAP) + 25 * S - 1) / (25 * S));
  if (budget < 0) return true;
  assert(budget <= 15);
  if (x.level >= 3) {
    I f = one(x, budget, false), r = one(flip(x), budget, false);
    bool b = x.rad * 10000 >= 3 * sq(36 * S);
    if (f + r > 0) return true;
    // The arm lower bounds add to a nonpositive number only when
    // the exceptional site is sufficiently close to the vacant site.
    if (!b) {
      I fb = one(x, budget, true), rb = one(flip(x), budget, true);
      if (one(x, budget, false, true) + r > 0 &&
          one(flip(x), budget, false, true) + f > 0 && fb + r > 0 &&
          rb + f > 0 && f + r + 2 * minz[budget] > 0)
        return true;
    }
    if (x.level >= MAXL) {
      printf("FAIL X %lld %lld  budget %d\n", x.p[0].first, x.p[0].second,
             budget);
      fflush(stdout);
      return false;
    }
  }
  for (auto& u : split(x))
    if (!check(u)) return false;
  return true;
}
long long visit = 0;
int dep = 0;
bool ordinary(const Cell& x, const Cell& y) {
  ++visit;
  dep = max({dep, x.level, y.level});
  if (x.bmax * 1000 < -BORD || y.bmax * 1000 < -BORD) return true;
  if (max(x.zmax, y.zmax) <= S / 20) return true;
  if (edge(x, y, false) > 20 * S * (x.zmax + y.zmax)) return true;
  if (x.level >= 12 && y.level >= 12) return false;
  if (x.level <= y.level) {
    for (auto& p : split(x))
      if (!ordinary(p, y)) return false;
  } else {
    for (auto& p : split(y))
      if (!ordinary(x, p)) return false;
  }
  return true;
}
int main() {
  for (int i = 0; i < 6; i++)
    for (int j = 0; j < 6; j++) assert(ordinary(init(i), init(j)));
  printf("Ordinary: %lld pairs, depth %d\n", visit, dep);
  cnt = 0;
  for (int bud = 0; bud <= 15; bud++) {
    I best = INF;
    for (int i = 0; i < 6; i++) best = calcminz(init(i), bud, best, 6);
    minz[bud] = best;
  }
  for (int i = 0; i < 6; i++) assert(check(init(i)));
  printf(
      "Exceptional: %lld edge tests, %lld cached bounds, %lld central cells\n",
      cnt, cnt2, acnt);
}
