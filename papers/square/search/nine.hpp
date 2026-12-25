#pragma once

// Paper I, Online Resource 1, Sect. 5.  The proof stream supplies a
// subdivision of the spacing interval and the localization forest.
// Neither the candidate positions nor any numerical bounds are trusted.
namespace cert { namespace nine {

constexpr Z first = D / 3;
constexpr Z last = 59 * D / 125;
constexpr Z radius = D / 1000;
static_assert(D == 300000000 && D % 3000 == 0);
static_assert((D/5)*(D/5) + (D/4)*(D/4) < first*first);

inline bool diagonal(Z t) {
    return 2 * sq(t) >= sq(D - t);
}

// The unscaled transition is sqrt(2)-1. Twice the pre-transition
// ordinate has square (3t-D)(D+t). On the diagonal the two coordinates
// share an integer part before the final division by two.
inline Box ninth(Z t) {
    const Z a = D - t;
    if (diagonal(t)) {
        const I z = point((a + root(2*sq(t) - sq(a))) / 2);
        return {z, z};
    }
    return {point(a/2), point(root((3*t - D)*(D + t))/2)};
}

inline Boxes<9> outer(I a) {
    const I zero = point(0), one = point(D);
    return {{Box{zero,zero}, Box{one,zero}, Box{one,one}, Box{zero,one},
             Box{a,zero}, Box{a,one}, Box{zero,a}, Box{one,a}, Box{}}};
}

inline Boxes<9> enclosure(Z l, Z h) {
    require(first <= l && l < h && h <= last, "nine: bad parameter interval");
    auto out = outer({D-h,D-l});
    const auto p = ninth(l), q = ninth(h);
    // y is increasing. x decreases up to the diagonal and then increases.
    // Allow a full unit of outward rounding for both ninth coordinates.
    out[8][1] = {p[1].lo, q[1].lo + 1};
    Z minX = std::min(p[0].lo, q[0].lo);
    if (!diagonal(l) && diagonal(h)) {
        // floor(D - D/sqrt(2)), using irrationality of sqrt(2).
        minX = D - root(2*sq(D))/2 - 1;
    }
    out[8][0] = {minX, std::max(p[0].lo, q[0].lo) + 1};
    return out;
}

struct Band {
    Z sep2, lower;
    Boxes<9> target;

    Band(Z l, Z h, int) : target(enclosure(l,h)) {
        sep2 = sq(l);
        // The configuration at h is feasible for every spacing in [l,h].
        // Flooring the ninth point moves it by < sqrt(2), affecting only
        // eight lengths. The conservative debit 16 fixes the replay scale.
        auto end = outer(point(D-h));
        end[8] = ninth(h);
        lower = lower_bound_sum(end) - 16;
    }

    bool accepts(char tag, const Boxes<9>& b) const {
        return tag == 'N' && near(b, target, radius);
    }
};

// G. Bound each signed unit-vector component directly on a grid of
// denominator scale. The binary comparison is exact, with products
// at most 2 D^2 scale^2 < 2^105. No approximate norm enters this test.
constexpr Z scale = 10000000;

inline Z floorComponent(Z x, Z y) {
    const Z norm2 = sq(x) + sq(y);
    require(norm2 > 0, "nine: gradient at coincidence");
    const Wide target = Wide(sq(x)) * sq(scale);
    Z a = 0, b = scale + 1;
    while (b-a > 1) {
        const Z m = (a+b)/2;
        if (Wide(sq(m))*norm2 <= target) a = m;
        else b = m;
    }
    if (x >= 0) return a;
    return -a - (Wide(sq(a))*norm2 != target);
}

inline I component(I x, I y) {
    // x/sqrt(x^2+y^2) increases with x. For positive x its minimum
    // uses maximal |y|, for negative x it uses minimal |y|.
    const Z far = std::max(-y.lo, y.hi);
    const Z close = std::max<Z>(0, std::max(y.lo, -y.hi));
    require(close > 0 || x.lo > 0 || x.hi < 0, "nine: overlapping site boxes");
    return {floorComponent(x.lo, x.lo < 0 ? close : far),
           -floorComponent(-x.hi, x.hi > 0 ? close : far)};
}

inline void certifyGradient(Z l, Z h) {
    const auto reference = enclosure(l,h);
    auto tube = reference;
    for (auto& p : tube) for (auto& u : p) {
        u.lo = std::max<Z>(0, u.lo - radius);
        u.hi = std::min(D, u.hi + radius);
    }
    Boxes<9> sum{};
    for (int i = 0; i < 9; ++i) for (int j = i+1; j < 9; ++j) {
        Box diff;
        for (int k = 0; k < 2; ++k)
            diff[k] = {tube[i][k].lo - tube[j][k].hi, tube[i][k].hi - tube[j][k].lo};
        // The two label derivatives of a single distance are opposites.
        for (int k = 0; k < 2; ++k) {
            const auto part = component(diff[k], diff[1-k]);
            sum[i][k].lo += part.lo;
            sum[i][k].hi += part.hi;
            sum[j][k].lo -= part.hi;
            sum[j][k].hi -= part.lo;
        }
    }
    for (int i = 0; i < 8; ++i) for (int k = 0; k < 2; ++k) {
        const auto coord = reference[i][k], g = sum[i][k];
        if (coord.lo > 0 && coord.hi < D) {
            require(0 < g.lo && g.hi < 2*scale, "nine: tangential derivative");
        } else {
            const Z threshold = (i == 4 ? 436 : 390) * scale/100;
            const Z outward = coord.lo == D ? g.lo : -g.hi;
            require(outward > threshold, "nine: outward derivative");
        }
    }
    // On an interval straddling the switch use the stricter bound for y.
    const Z yCap = diagonal(h) ? 2*scale : 435*scale/100;
    require(-2*scale < sum[8][0].lo && sum[8][0].hi < 0, "nine: central x derivative");
    require(-yCap < sum[8][1].lo && sum[8][1].hi < 0, "nine: central y derivative");
}

inline int gradientCover(Reader& in, Z l, Z h) {
    const auto tag = in.byte();
    if (tag == 'D') {
        certifyGradient(l,h);
        return 1;
    }
    require(tag == 'B' && h-l > 1, "nine: invalid gradient subdivision");
    const Z m = l + (h-l)/2;
    const int left = gradientCover(in, l, m);
    return left + gradientCover(in, m, h);
}

inline void run(Reader& in) {
    const int leaves = gradientCover(in,first,last);
    std::cout << "G9: " << leaves << " derivative intervals\n";
    forest<9,Band>(in,"l9",first,last,0,Method::Convex);
}

} } // namespace cert::nine
