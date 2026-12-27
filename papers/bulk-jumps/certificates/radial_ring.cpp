#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <utility>
// Sector inequality for RadialBudget.md. Units are 1/S for coordinates,
// 1/(1000 S^4) for values. Use the same two-sided polynomial after reflection.
#ifdef NDEBUG
#error "Keep assertions enabled."
#endif
using namespace std;
using I = long long;
using J = __int128_t;
constexpr I S = 65536;
constexpr I RATE = 770, NU = 211;
using Pt = pair<I, I>;
struct Cell {
  Pt p[3];
  I zmax;
  int level;
  J f[3], lo;
};
I sq(I u) { return u * u; }
I ab(I u) { return max(u, -u); }
Cell make(Pt a, Pt b, Pt c, int level) {
  Cell k = {{a, b, c}, 0, level, {0, 0, 0}, 0};
  I w = 0;
  for (Pt v : k.p) {
    auto [x, y] = v;
    k.zmax = max({k.zmax, ab(x), ab(y), ab(x - y)});
  }
  for (int i = 0; i < 3; i++) {
    auto [x, y] = k.p[i];
    I t = 2 * x - y;
    J p = (NU * J(S) * S * S + 230 * J(y) * S * S - 286 * J(y * y) * S -
           29 * J(t * t) * S - 327 * J(y * y * y)) *
          t;
    k.f[i] = p + (750 * J(y) + RATE * max(0LL, -y)) * S * S * S;
    int j = (i + 1) % 3;
    auto [x1, y1] = k.p[j];
    w = max({w, ab(y - y1), ab((2 * x - y) - (2 * x1 - y1))});
  }
  // Bound the interpolation error for f(y,t) on the cell by all second
  // derivatives. f_tt = -174 t. f_ty = 230 -572 y -981 y^2. f_yy = (-572-1962
  // y)t. use barycentric variance of y,t <= w^2/4, max |t|<=2.
  k.lo = J(348 + 2 * 1783 + 2 * 2534) * S * S * w * w / 8;
  return k;
}
const Pt pts[7] = {{S, S}, {0, S}, {-S, 0}, {-S, -S}, {0, -S}, {S, 0}, {S, S}};
Cell init(int i) { return make({0, 0}, pts[i], pts[i + 1], 0); }
array<Cell, 4> split(const Cell& t) {
  Pt a = t.p[0], b = t.p[1], c = t.p[2];
  assert(t.level < 16);
  auto mid = [](Pt x, Pt y) {
    return Pt{(x.first + y.first) / 2, (x.second + y.second) / 2};
  };
  Pt ab = mid(a, b), bc = mid(b, c), ca = mid(c, a);
  int l = t.level + 1;
  return {make(a, ab, ca, l), make(ab, b, bc, l), make(ca, bc, c, l),
          make(ab, bc, ca, l)};
}
I cnt = 0;
int depth = 0;
bool solve(const Cell& x, const Cell& y) {
  cnt++;
  depth = max(depth, x.level + y.level);
  if (x.zmax <= S / 32 && y.zmax <= S / 32) return true;
  I P = -8 * S, pt = 8 * S, T = -8 * S, tt = 8 * S, H = 0;
  J bound = J(8000) * S * S * S * S;
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++) {
      auto [a, b] = x.p[i];
      auto [c, d] = y.p[j];
      I p = S + a + c, q = 2 * b - a - 2 * d + c;
      P = max(P, p);
      pt = min(pt, p);
      T = max(T, q);
      tt = min(tt, q);
      H = max(H, 3 * p * p + q * q);
      J v = x.f[i] + y.f[j] + 1000 * J(a * d + b * c - a * c) * S * S;
      bound = min(bound, v);
    }
  if (H < 3 * S * S || 2 * P < S) return true;
  I L = 3 * sq(max(0LL, pt)) + sq(max({0LL, tt, -T}));
  bound -= x.lo + y.lo;
  if (bound > 0) return true;
  if (L > 3 * S * S) {
    // 1.4 (sqrt(L/3)/S - 1) >= coefficient * (L/S^2 - 3).
    if (L > 16 * S * S) return true;
    if (bound + (L <= 5 * S * S ? 200 : (L <= 8 * S * S ? 170 : 140)) *
                    J(L - 3 * S * S) * S * S >
        0)
      return true;
  }
  if (x.level + y.level >= 30) return false;
  if (x.level <= y.level) {
    for (auto& u : split(x))
      if (!solve(u, y)) return false;
  } else
    for (auto& u : split(y))
      if (!solve(x, u)) return false;
  return true;
}
int main() {
  // The variables of the second triangle have already been reflected.
  // Swapping the two cells preserves all assumptions and the score.
  for (int i = 0; i < 6; i++)
    for (int j = 0; j <= i; j++) {
      assert(solve(init(i), init(j)));
    }
  printf("Sectors: %lld pairs, depth %d\n", cnt, depth);
}
