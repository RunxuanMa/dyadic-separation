#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#ifdef NDEBUG
#error "This certificate uses assertions"
#endif
// Integer interval certificate for the phase area in PhaseGap.md.
// Real and imaginary coordinates in Dir use the basis (1, i sqrt(3)).
using namespace std;
using I = long long;
using J = __int128_t;
constexpr I S = 10000000, SS = S * S, CUT = S * 145 / 100, s = 17320508,
            Rs = s + 1;
constexpr I cap = 1547006;

I sq(I a) { return a * a; }
template <class T>
I rt(T v) {
  assert(v >= 0);
  // Seed from double, correct exactly.
  I r = (I)__builtin_sqrt((double)v);
  while (T(r) * r > v) r--;
  while (T(r + 1) * (r + 1) <= v) r++;
  return r;
}
struct Range {
  I l, r;
};

Range operator+(Range a, Range b) { return {a.l + b.l, a.r + b.r}; }
Range neg(Range a) { return {-a.r, -a.l}; }
Range operator-(Range a, Range b) { return a + neg(b); }
Range operator*(Range a, Range b) {
  I x = a.l * b.l, y = a.l * b.r, z = a.r * b.l, w = a.r * b.r;
  return {min({x, y, z, w}) / S - 1, max({x, y, z, w}) / S + 1};
}
Range times3(Range a) { return {3 * a.l, 3 * a.r}; }
Range ratio(Range a, Range b) {
  assert(b.l > 0);
  return {a.l * S / (a.l >= 0 ? b.r : b.l) - 1,
          a.r * S / (a.r <= 0 ? b.r : b.l) + 1};
}
I dist(Range a) { return max({0LL, a.l, -a.r}); }
I md(Range a) { return max(-a.l, a.r); }
Range narrow(Range a, I lo, I hi) { return {max(a.l, lo), min(a.r, hi)}; }
struct Dir {
  Range x, y;
};
Dir operator*(Dir a, Dir b) {
  return {a.x * b.x - times3(a.y * b.y), a.x * b.y + a.y * b.x};
}
Range value(Dir a) {
  I y = dist(a.y), v = md(a.y);
  return narrow({max(dist(a.x) + y, 2 * y), max(md(a.x) + v, 2 * v)}, S,
                S + cap);
}
I gap(Range a0, Range b0, Range c0, Range T, int k) {
  Range q[3] = {a0, b0, c0};
  I L[3] = {sq(a0.l), sq(b0.l), sq(c0.l)},
    U[3] = {sq(a0.r), sq(b0.r), sq(c0.r)};
  J hh = 100 * J(SS) * SS;
  for (int i = 0; i < 8; i++) {
    I a = i & 1 ? L[0] : U[0], b = i & 2 ? L[1] : U[1], c = i & 4 ? L[2] : U[2];
    hh = min(hh, 4 * J(a) * b - J(a + b - c) * (a + b - c));
  }
  I near = max({0LL, L[0] + L[1] - U[2], L[2] - U[0] - U[1]});
  J HH = 4 * J(U[0]) * U[1] - J(near) * near;
  J minvol = J(L[0]) * L[1] / SS * L[2];
  if (HH < minvol) return 100 * S;
  I h = rt(max({hh, minvol, J(3) * SS * SS}));
  I H = rt(HH) + 1;
  I d = max(0LL, h / Rs - S);
  Range cosi[3], sini[3];
  I cot = 0;
  for (int i = 0; i < 3; i++) {
    int a = (i + 1) % 3, b = (i + 2) % 3;
    I A = L[a] + L[b] - U[i], B = U[a] + U[b] - L[i];
    if (i >= 3 - k) cot += B;
    I m = 2 * q[a].l * q[b].l, n = 2 * q[a].r * q[b].r;
    cosi[i] = narrow({(I)(J(A) * S / (A > 0 ? n : m)) - 1,
                      (I)(J(B) * S / (B < 0 ? n : m)) + 1},
                     -S / 2, Rs / 2 + 1);
    sini[i] = narrow({(I)(J(h) * S / n), (I)(J(H) * S / m) + 1}, S / 2, S);
  }
  I R = max(0LL, d - (I)(J(cot) * S / (4 * (cot > 0 ? h : H))) - 1);
  I beta = 0;
  for (int i : {0, 2}) {
    I u = md(cosi[i] - Range{S / 2, S / 2}),
      v = md(sini[i] - Range{s / 2, Rs / 2 + 1});
    beta = max(beta, rt(u * u + v * v) + 1);
  }
  beta = min(S, beta);
  I target = 550 * beta - 30 * S;
  if (target < 0) return S;
  // tan theta / sqrt(3) is in [-1/3,1/3].
  Range base = {SS / (rt(SS + 3 * sq(md(T))) + 1),
                SS / rt(SS + 3 * sq(dist(T))) + 1};
  Dir cc = {base, T * base};
  Range root3 = {s, Rs};
  Dir pos[3] = {cc * Dir{cosi[1], ratio(sini[1], root3)},
                cc * Dir{cosi[0], neg(ratio(sini[0], root3))}, cc};
  Range f[3];
  I g[3], p[3], F = 0, G = 0;
  for (int i = 0; i < 3; i++) {
    I l = q[i].l, r = q[i].r;
    Range u = value(pos[i]);
    g[i] = (q[i] * u).r;
    I z = max(0LL, (u.r - S) * r / S + 1 + r - S);
    // p <= (l gamma_unit -1)^2-(l^2-1)/3, clipped at 0, for l<2/s.
    p[i] = (l > S + cap ? 0
                        : min(sq(max(0LL, S + cap - l)),
                              max(0LL, sq(z) - (l * l - SS) / 3)));
    Range a = {l / 2, (r + 1) / 2},
          b = {rt(4 * SS - r * r) * S / (2 * Rs),
               (rt(4 * SS - l * l) + 1) * S / (2 * s) + 1};
    Range t = value(pos[i] * Dir{a, b}), v = value(pos[i] * Dir{a, neg(b)});
    f[i] = {max(t.l, v.l) - S, max(t.r, v.r) - S};
    F = max(F, f[i].l);
    G = max(G, f[i].r);
  }
  // R >= variation; one edge has zero drop
  I x = 0, y = SS * 5, basic = 0;
  for (int i = 0; i < 3; i++) {
    I term = g[i] * (G - f[i].l);
    x += term;
    y = min(y, term);
    basic += max(0LL, F * F - min(sq(f[i].r), p[i]));
  }
  I slack = max(0LL, R - (x - y) / S - 1);
  return 9500 * slack + 5000 * (basic / S + 3 * (sq(F) / S) * d / S) - target;
}
I nn, deep;
bool run(array<Range, 4> q, int k, int dep) {
  nn++;
  deep = max(deep, (I)dep);
  for (int i = 1; i < 3; i++) q[i].l = max(q[i].l, q[i - 1].l);
  for (int i = 1; i >= 0; i--) q[i].r = min(q[i].r, q[i + 1].r);
  for (auto a : q)
    if (a.r < a.l) return true;
  if (gap(q[0], q[1], q[2], q[3], k) > 0) return true;
  int p = 0;
  for (int i = 1; i < 4; i++)
    if (q[i].r - q[i].l > q[p].r - q[p].l) p = i;
  Range e = q[p];
  if (e.r - e.l <= 1 || dep > 90) {
    printf("bad %d", k);
    for (auto a : q) printf(" %lld..%lld", a.l, a.r);
    printf("\n");
    return false;
  }
  I mid = (e.l + e.r) / 2;
  q[p].r = mid;
  if (!run(q, k, dep + 1)) return false;
  q[p] = {mid, e.r};
  return run(q, k, dep + 1);
}
int main() {
  assert(s * s <= 3 * SS && 3 * SS < Rs * Rs);
  assert(J(S + cap) * (S + cap) * 3 >= 4 * SS);
  for (int k = 0; k < 4; k++) {
    nn = deep = 0;
    array<Range, 4> q;
    for (int i = 0; i < 3; i++)
      q[i] = i >= 3 - k ? Range{CUT, 2 * S} : Range{S, CUT};
    q[3] = {-S / 3 - 1, S / 3 + 1};
    bool ok = run(q, k, 0);
    printf("group %d ok %d boxes %lld depth %lld\n", k, int(ok), nn, deep);
    assert(ok);
  }
}
