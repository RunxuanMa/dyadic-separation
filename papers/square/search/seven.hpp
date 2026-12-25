#pragma once

// Seven-site leaf rules. Coordinates have scale D unless explicitly marked.
// All endpoint expressions are those of the article and Online Resource 1,
// section 3. Their applicability on the intervening intervals (monotonicity,
// feasibility and the local comparison arguments) is proved there.
namespace cert { namespace seven {

enum Stage { II, III, IV, endpoint, V_VI };
constexpr Z hmax = 134 * D / 1000;
constexpr Z dFloor = 155291427, eFloor = 158359213;
constexpr Z overlap = 5283 * D / 10000, join = 5284 * D / 10000;
constexpr Z switchFloor = 159303016, last = 160769516;
constexpr Wide square(Z t) { return Wide(t) * t; }

// Strict brackets. At the switch t(1-t)=sqrt(2t-1), with the left
// side decreasing and the right side increasing here.
constexpr bool belowD(Z t) { return square(Z(2*square(D)-square(t))) > 3*square(D)*square(D); }
constexpr bool belowE(Z t) { return square(5*D-t) > 20*square(D); }
constexpr bool belowSwitch(Z t) { return square(t)*square(D-t) > square(D)*D*(2*t-D); }
constexpr bool belowLimit(Z t) { return square(4*D-t) > 12*square(D); }
static_assert(D == 300000000 && D % 6 == 0 && 2*square(D/3) < square(D/2));
static_assert(4*square(D-hmax) < 3*square(D));  // hmax > D(1-sqrt(3)/2)
static_assert(belowD(dFloor) && !belowD(dFloor+1));
static_assert(belowE(eFloor) && !belowE(eFloor+1));
static_assert(belowSwitch(switchFloor) && !belowSwitch(switchFloor+1));
static_assert(belowLimit(last-1) && !belowLimit(last));
static_assert(dFloor*10000 > 5176*D && (eFloor+1)*10000 < 5279*D);
static_assert(eFloor+1 < overlap && overlap < join && join < switchFloor && switchFloor < last);

// Gradient tables. Each row specifies x,y in thousandths, followed by
// strict bounds for the two partials in tenths. A bound of +/-7 is
// vacuous since each gradient component sums six unit-vector components.
struct Row { Z xmin, xmax, ymin, ymax, dxlo, dxhi, dylo, dyhi; };
using Table = std::array<Row,7>;
constexpr Table bridgeTable{{
    {  0,   1,   0,   1, -40,-35, -40,-35},
    {524, 531,   0,   1,   0, 10, -50,-38},
    {999,1000, 232, 241,  40, 43, -23,  0},
    {999,1000, 760, 770,  40, 43,   0, 23},
    {523, 531, 999,1000,   0, 10,  39, 43},
    {  0,   1, 945,1000, -40,-34,  33, 38},
    {165, 236, 470, 502, -27,-18,  -3,  3}
}};
constexpr Table upperTable{{
    {  0,   1,   0,   1, -70,-35, -70,-35},
    {999,1000, 999,1000,  35, 70,  35, 70},
    {  0,   1, 731, 764, -70,-40,  16, 22},
    {731, 764,   0,   1,  16, 22, -70,-40},
    {999,1000, 463, 473,  39, 70,  -8,  0},
    {463, 473, 999,1000,  -8,  0,  39, 70},
    {364, 466, 364, 466, -15,  0, -15,  0}
}};
constexpr Z scale = 10000000;

// Bound x / sqrt(x^2 + y^2) from below without rounding a denominator.
// Monotonicity in x gives the left endpoint. For positive x choose the
// largest absolute y, for negative x the smallest absolute y.
inline Z partial(I x, I y) {
    if (x.lo == 0) return 0;
    Z dy = x.lo > 0 ? std::max(y.hi,-y.lo) : std::max({Z(0),y.lo,-y.hi});
    Wide rhs = square(x.lo)*square(scale);
    Wide norm2 = square(x.lo)+square(dy);
    Z l = 0, h = scale+1;
    while (h-l > 1) {
        Z m = (l+h)/2;
        if (square(m)*norm2 <= rhs) l = m;
        else h = m;
    }
    require(square(l)*norm2 <= rhs && rhs < square(h)*norm2, "invalid directional bound");
    return x.lo > 0 ? l : -h;
}

inline void gradients(const Table& T) {
    for (const Row& p : T) {
        Z xl=0, xh=0, yl=0, yh=0;
        for (const Row& q : T) if (&p != &q) {
            I u{p.xmin-q.xmax,p.xmax-q.xmin}, v{p.ymin-q.ymax,p.ymax-q.ymin};
            require(u.hi < 0 || u.lo > 0 || v.hi < 0 || v.lo > 0, "gradient at collision");
            xl += partial(u,v);
            xh -= partial({-u.hi,-u.lo},v);
            yl += partial(v,u);
            yh -= partial({-v.hi,-v.lo},u);
        }
        require(10*xl > scale*p.dxlo && 10*xh < scale*p.dxhi &&
                10*yl > scale*p.dylo && 10*yh < scale*p.dyhi, "seven-site gradient table");
    }
}

using Tuple = Boxes<7>;
constexpr I zero{0,0}, one{D,D}, half{D/2,D/2};

// Axis-aligned enclosures. floor(sqrt(q)) and its successor bracket the
// root. Intersect a squared radius with the nonnegative half-line before
// taking a square root when the left of the band overshoots the true e.
inline I radius(Z low, Z high) {
    require(low <= high && high >= 0, "inconsistent squared radius");
    return {root(std::max(Z(0),low)),root(high)+1};
}
inline I breadth(I t) { return radius(D*(2*t.lo-D),D*(2*t.hi-D)); }
inline I leg(I t, I x) {
    require(0 <= x.lo && x.lo <= x.hi, "invalid horizontal gap");
    return radius(sq(t.lo)-sq(x.hi),sq(t.hi)-sq(x.lo));
}
inline I bisect(I x) {
    require(0 <= x.lo && x.lo <= x.hi, "invalid halving interval");
    return {x.lo/2,(x.hi+1)/2};
}
inline Tuple upperSites(I a, I R, I x, I y) {
    return {{{zero,zero},{one,one},{zero,R},{R,zero},{one,a},{a,one},{x,y}}};
}

inline Tuple rowII(I h) {
    return {{{zero,zero},{one,zero},{one,one},{zero,one},{half,h},{half,h.flip()},{h,half}}};
}

// Floor b,h once, then account for at most three units of total
// coordinate error separately when forming the score.
inline Tuple rowIII(Z t) {
    I a = point(D-t), b = point(root(D*(2*t-D)));
    I height = point(D-root(sq(t)-sq(D/2)));
    return {{{zero,one},{one,one},{b,zero},{b.flip(),zero},{zero,a},{one,a},{half,height}}};
}

inline Tuple rowIV(I t) {
    I b = breadth(t), c{t.lo+b.lo,t.hi+b.hi};
    I x = leg(t,c.flip()).flip();
    I leftHeight = leg(t,x).flip();
    I y = bisect(leftHeight);
    return {{{zero,zero},{t,zero},{one,b},{one,c},{x,one},{zero,leftHeight},{leg(t,y),y}}};
}
inline Tuple rowV(I t) {
    I R = breadth(t).flip();
    I x = bisect(R);
    return upperSites(t.flip(),R,x,leg(t,x));
}

// Enclose one endpoint in rows V and VI using twice the coordinates
// of the interior site. At the final integer endpoint use the true
// packing limit. There R changes by <5 units and x=y=1-t.
inline Tuple upperEndpoint(Z t) {
    I a = point(t).flip(), R = breadth(point(t)).flip();
    if (t == last) {
        ++a.hi;
        R.hi += 5;
        return upperSites(a,R,a,a);
    }
    if (t <= switchFloor) {
        I twiceY = leg(point(2*t),R);
        return upperSites(a,R,bisect(R),bisect(twiceY));
    }
    I twiceGap = radius(2*sq(t)-sq(R.hi),2*sq(t)-sq(R.lo));
    I diagonal = bisect({R.lo+twiceGap.lo,R.hi+twiceGap.hi});
    return upperSites(a,R,diagonal,diagonal);
}

inline Tuple hull(const Tuple& A, const Tuple& B, Z margin) {
    Tuple out{};
    for (int i=0;i<7;i++) for (int j=0;j<2;j++) {
        const I a=A[i][j], b=B[i][j];
        out[i][j]={std::min(a.lo,b.lo)-margin,std::max(a.hi,b.hi)+margin};
    }
    return out;
}

inline Z roundedLower(Tuple P) {
    // A displacement by one coordinate unit affects six pair lengths.
    Z error = 0;
    for (Box& p : P) for (I& x : p) {
        require(0 <= x.lo && x.lo <= x.hi && x.hi <= D, "invalid endpoint enclosure");
        error += 6*x.width();
        x.hi=x.lo;
    }
    return lower_bound_sum(P)-error;
}

// Section 3.2 applies to the true interval (d,e] intersected with this
// parameter slab. Find the three specified corners and their incident
// side cells geometrically, using distinct sites even on grid lines.
inline bool adjacent(const Tuple& b) {
    constexpr Z w = D/3;
    for (int sx=0; sx<2; ++sx) for (int sy=0; sy<2; ++sy) {
        Tuple p=b;
        for (Box& site : p) {
            if (sx) site[0]=site[0].flip();
            if (sy) site[1]=site[1].flip();
        }
        auto inside = [&](int i,int x,int y) {
            return p[i][0].lo>=x*w && p[i][0].hi<=(x+1)*w &&
                   p[i][1].lo>=y*w && p[i][1].hi<=(y+1)*w;
        };
        for (int u=0;u<7;++u) if (inside(u,1,0))
        for (int v=0;v<7;++v) if (v!=u && inside(v,0,1)) {
            const Z xmax=2*p[v][0].lo, ymax=2*p[u][1].lo;
            // The corner cells are mutually disjoint.
            bool O=false, K=false, Y=false;
            for (int i=0;i<7;++i) if (i!=u && i!=v) {
                bool x=p[i][0].hi<=xmax, y=p[i][1].hi<=ymax;
                O |= x && y && inside(i,0,0);
                K |= y && inside(i,2,0);
                Y |= x && inside(i,0,2);
            }
            if (O && K && Y) return true;
        }
    }
    return false;
}

// The packing limit allows one free site. Match all six non-origin
// reference labels, explicitly trying each possible omitted input.
inline bool terminalMatch(const Tuple& b,const Tuple& refs) {
    Boxes<6> r{}, p{};
    std::copy(refs.begin()+1,refs.end(),r.begin());
    for (int omit=0; omit<7; ++omit) {
        for (int i=0;i<6;++i) p[i]=b[i+(i>=omit)];
        if (near(p,r,D/1000)) return true;
    }
    return false;
}

struct Band {
    Z sep2, lower;
    int stage;
    Tuple centers{}, alternate{};
    bool overlapAllowed=false;

    Band(Z l, Z h, int mode) : sep2(0),lower(0),stage(mode) {
        require(0 <= l && l < h && h <= last, "bad seven-site slab");
        sep2 = sq(l);
        switch (stage) {
        case II:
            require(h <= hmax, "seven II domain");
            // Here l,h measure the inward offset, rather than the spacing.
            sep2 += sq(D/2);
            centers = rowII({l,h});
            lower = lower_bound_sum(rowII(point(h)));
            break;
        case III: {
            require(dFloor <= l && h <= eFloor+1, "seven III domain");
            Tuple right=rowIII(h);
            centers=hull(rowIII(l),right,1);
            lower=lower_bound_sum(right)-18;
            break;
        }
        case IV:
            require(eFloor <= l && h <= join, "seven IV domain");
            centers=rowIV({l,h});
            lower=lower_bound_sum(rowIV(point(h)));
            // A right endpoint in the overlap gives a second score
            // bound even if the entire box is not in the overlap.
            if (h>=overlap) lower=std::max(lower,lower_bound_sum(rowV(point(h))));
            overlapAllowed=(l>=overlap);
            if (overlapAllowed) alternate=rowV({l,h});
            break;
        case endpoint:
        case V_VI: {
            require((stage==endpoint ? last-1 : join) <= l, "seven upper domain");
            Tuple right=upperEndpoint(h);
            centers=hull(upperEndpoint(l),right,0);
            if (stage==V_VI) lower=roundedLower(right);
            if (l<=switchFloor && switchFloor<h) {
                // Only the abscissa can reverse direction. Its minimum
                // equals R/2 at the switch and R decreases.
                I R=breadth(point(switchFloor+1)).flip();
                centers[6][0].lo=std::min(centers[6][0].lo,R.lo/2);
            }
            break;
        }
        default: require(false, "unknown seven-site stage");
        }
    }

    bool accepts(char tag, const Tuple& b) const {
        if (tag=='X') return stage==III && adjacent(b);
        if (tag!='N') return false;
        if (stage==endpoint) return terminalMatch(b,centers);
        Z tolerance = D/(stage==II ? 200 : stage==III ? 500 : 1000);
        return near(b,centers,tolerance) || (overlapAllowed && near(b,alternate,tolerance));
    }
};

inline void run(Reader& in) {
    gradients(bridgeTable);
    gradients(upperTable);
    forest<7,Band>(in,"seven II",0,hmax,II,Method::Convex);
    forest<7,Band>(in,"seven III",dFloor,eFloor+1,III,Method::Pairs);
    forest<7,Band>(in,"seven IV",eFloor,join,IV,Method::Convex);
    forest<7,Band>(in,"seven endpoint",last-1,last,endpoint,Method::Terminal);
    forest<7,Band>(in,"seven V-VI",join,last,V_VI,Method::Convex);
}

}} // namespace cert::seven
