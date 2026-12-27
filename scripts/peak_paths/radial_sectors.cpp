// Closed rational boxes for the two endpoint inequality in RadialVacancy.
// Units for coordinates, then for the polynomial, are 1/S and 1/(1000 S^3).
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>

using namespace std;
using Z = long long;
using T = __int128_t;
constexpr Z S = 1LL << 22;
constexpr T S2 = T(S)*S;

struct Interval {
    Z l, u;
    Interval operator-() const { return {-u, -l}; }
    Interval operator+(Interval b) const { return {l+b.l, u+b.u}; }
    Interval operator-(Interval b) const { return {l-b.u, u-b.l}; }
    Interval operator*(Z n) const { return {l*n, u*n}; } // n nonnegative
    Interval operator*(Interval b) const {
        Z p = l*b.l, q = l*b.u, r = u*b.l, s = u*b.u;
        return {min({p,q,r,s}), max({p,q,r,s})};
    }
    Z mag() const { return max(abs(l), abs(u)); }
    Z width() const { return u-l; }
    Z dist() const { return max({l, -u, 0LL}); }
};

T capped(Interval v) {
    return T(14)*min(100*max(v.l,0LL),7*S)*S2/10;
}

T endpoint(Interval a, Interval b) {
    Interval t = a*2-b;
    // k contains 35 b - 210 |b| even on a box crossing zero.
    Interval k = b.l >= 0 ? -(b*175) : b.u <= 0 ? b*245
                   : Interval{min(245*b.l,-175*b.u),0};
    Interval square = {b.dist()*b.dist()/S, b.mag()*b.mag()/S+1};
    T cubic = T((t*k).l)*S + 60*T((t*square).l)*S - 55*T(t.u)*t.u*t.u;
    Z radial = b.l > 0 ? 550*b.l : b.u < 0 ? -245*b.u : 0;
    return (radial+400*a.l)*S2 + cubic + capped(-a) + capped(a-b);
}

using Box = array<Interval,4>;
Z total = 0;
int depth = 0;

void visit(Box box, int level) {
    ++total;
    depth = max(depth, level);
    auto [a,b,c,d] = box;
    Interval p = a+c, q = b-d+c, v = (b-d)*2-a+c;
    for (Interval t : {a-b,c-d,p,q,p-q})
        if (t.dist() > S) return;
    Z upper = 3*p.u*(2*S+p.u)+v.mag()*v.mag();
    if (upper < 0) return;
    if (max({a.mag(),b.mag(),c.mag(),d.mag(),(a-b).mag(),(c-d).mag()})*50 <= S)
        return; // analytic neighborhood of zero
    // The minimum of p*(2+p) is at -1 when the box extends below -1.
    Z low_p = max(-S, p.l);
    Z lower = 3*low_p*(2*S+low_p)+v.dist()*v.dist();
    T lb = endpoint(a,b) + endpoint(c,d)
         + T(S)*(1000*(a*d+b*c-a*c).l + 160*max(0LL,lower));
    if (lb > 0) return;
    int j = 0;
    for (int i=1; i<4; ++i)
        if (box[i].width() > box[j].width()) j=i;
    if (box[j].width() <= 1 || level >= 96) {
        for (auto x : box) cerr << x.l << " " << x.u << ", ";
        cerr << "unresolved at level " << level << "\n";
        exit(1);
    }
    Z u = box[j].u, m = (u+box[j].l)/2;
    box[j].u=m;
    visit(box,level+1);
    box[j].u=u;
    box[j].l=m;
    visit(box,level+1);
}

int main() {
    Box box;
    box.fill({-S,S});
    visit(box,0);
    cout << "sector nodes " << total << ", max depth " << depth << "\n";
}
