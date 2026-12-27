// Check the two discrete primitive minima. Run ordered_pair.py first.
// Usage: python3 ordered_pair.py | ./ordered_pair
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
#ifdef NDEBUG
#error Assertions are required
#endif
using namespace std;
using num = __int128_t;
using z = int64_t;
constexpr z S = 1LL << 52;
struct Pair {
  num x, y;
  Pair& operator+=(Pair b) {
    x += b.x;
    y += b.y;
    return *this;
  }
  Pair& operator-=(Pair b) {
    x -= b.x;
    y -= b.y;
    return *this;
  }
  Pair reflect() const { return {x, -y}; }
};
z comp(z x, z d, double a) {
  if (x == 0) return 0;
  z u = static_cast<z>(a * x);
  assert(4 <= u && u <= S + 4);
  // Bound S*x/sqrt(d) in [u-4,u+4].
  num target = num(x) * x << 67;
  assert(((num(u + 4) * (u + 4)) >> 37) * d >= target);
  assert((((num(u - 4) * (u - 4)) + (num(1) << 37) - 1) >> 37) * d <= target);
  return u;
}
Pair kernel(z x, z y) {
  if (x == 0 && y == 0) return {0, 0};
  z d = x * x + y * y;
  double a = double(S) / sqrt(double(d));
  return {x < 0 ? -comp(-x, d, a) : comp(x, d, a), comp(y, d, a)};
}
z check(const vector<z>& a, z lo) {
  num b = 0, best = 0;
  z arg = 0;
  for (z i = 0; i < z(a.size()); ++i) {
    assert(a[i] != numeric_limits<z>::max());
    b += a[i];
    if (!i || b < best) {
      best = b;
      arg = i;
    }
  }
  num gap = num(1) << 120;
  b = 0;
  for (z i = 0; i < z(a.size()); ++i) {
    b += a[i];
    if (i != arg) gap = min(gap, b - best - 24 * abs(i - arg));
  }
  assert(gap > 0 && gap <= (num(1) << 62));
  cout << " " << arg + lo << " " << (z)gap;
  return arg + lo;
}
int main() {
  z j, M, k, Z, L;
  const z coeff[] = {0,
                     0,
                     0,
                     2607788028917018,
                     2600702242831734,
                     2600193784986593,
                     2600157280786383,
                     2600154659910099};
  while (cin >> j >> M >> k >> Z >> L) {
    assert(j >= 3 && j <= 7 && L == coeff[j]);
    assert(89 <= k && k <= 17257 && 154 <= M && M <= 29890 &&
           M * k < 520000000);
    z N = 2 * M * k, n = (M + 1) * (k + 1) / 2, H = Z / 2, T = Z - 1;
    assert(H % k == 0 && H % M == 1 && Z == 2 * H && 0 < Z && Z < N / 2);
    z lo = (N - Z - 2) / 4 + 1, hi = (6 * Z - N - 2) / 4;
    z alt = lo - T + N / 2;
    assert(0 < lo && lo < hi && hi < alt && alt + (hi - lo) < N / 2);
    assert(0 < L && L < S);
    vector<z> a(hi - lo + 1, numeric_limits<z>::max()), b = a;
    // Col[t] sums relative columns at fixed signed vertical offset t>=0.
    vector<Pair> col(k + 1);
    for (z r = -M; r <= 0; r++)
      for (z t = abs(r) % 2; t <= k; t += 2) col[t] += kernel(r * k, t * M);
    for (z i = 0; i < M; i++) {
      if (i) {
        for (z t = abs(i - 1 - M) % 2; t <= k; t += 2)
          col[t] -= kernel((i - 1 - M) * k, t * M);
        for (z t = i % 2; t <= k; t += 2) col[t] += kernel(i * k, t * M);
      }
      Pair tot{};
      for (z t = 0; t <= k; t++) tot += col[t].reflect();
      z m = (H * i) % (N / 2);
      for (z l = 0; l < k; l++) {
        if (l) {
          tot += col[l];
          tot -= col[k - l + 1].reflect();
          m += 1 - H;
          if (m < 0) m += N / 2;
        }
        if ((lo <= m && m <= hi) || (alt <= m && m <= alt + hi - lo)) {
          num X = i ? tot.x / n : 0, Y = l ? tot.y / n : 0;
          num value = (i && l ? 1 : 2) * (X + Y * L / S);
          assert(-5 * S < value && value < 5 * S);
          z& v = m <= hi ? a[m - lo] : b[m - alt];
          assert(v == numeric_limits<z>::max());
          v = value;
        }
      }
    }
    cout << j << " " << lo << " " << hi;
    z p = check(a, lo), q = check(b, lo);
    cout << endl;
    assert(p == q);
  }
}
