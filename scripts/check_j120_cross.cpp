// Independent certificate. Compile using g++ -std=c++17 -O2.
// One clamped edge sum per side, and just one physical corner for the trial.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error Assertions must be enabled
#endif

using Z = long long;
using W = __int128_t;
constexpr Z R = 10000000;
constexpr Z infinity = 1000000000000000000LL;

Z lower(Z a, Z b) {
    W target = (W(a)*a + W(b)*b)*R*R;
    Z left = 0, right = R*60000;
    assert(target < W(right)*right);
    while (right-left>1) {
        Z q = (right+left)/2;
        if (W(q)*q <= target) left=q;
        else right=q;
    }
    return left;
}

// Twice the potential in grid units, rounded down term by term.
Z pot(int m, int x, int y) {
    Z s = 0;
    for (int k : {0,m}) {
        for (int h : {0,m})
            s += (61-m)*lower(x-k,y-h);
        for (int l=1;l<m;l++) {
            s += lower(x-l,y-k);
            s += lower(x-k,y-l);
        }
    }
    return s;
}

void bound(int m, Z cap) {
    Z p = pot(m,0,0), side = 0, gap = infinity;
    for (int i=1;i<m;i++) {
        Z z = pot(m,i,0);
        assert(z+240 < p);
        side += z;
        for (int j=1;j<m;j++)
            gap = std::min(gap, z+pot(m,j,0)-pot(m,i,j)-p-480);
    }
    assert(gap>0);
    // Sum the doubled potential over the sides with one corner per side.
    Z upper = (61-m)*p + side + 60*240;
    assert(W(upper)*1000 < W(cap)*2*m*R);
    std::cout << m << "  gap " << gap << "  less than " << cap << "/1000\n";
}

void lower_trial(int L, Z goal) {
    std::vector<std::pair<int,int>> a = {
        {960,3443},{960,4443},{1960,3495},{1500,2601},{2500,2601}};
    for (int i=0;i<=8000;i+=1000) {
        a.emplace_back(i,0);
        if(i<=4000) {
            a.emplace_back(i,1734);
            a.emplace_back(500+i,867);
        }
        if(i>=1000 && i<=6000) a.emplace_back(0,i+1734);
    }
    assert(a.size()==30);
    Z score = 0;
    for(auto [x,y]:a) {
        assert(x>=0 && y>=0 && 2*x+1000<L && 2*y+1000<L);
        for(auto [u,v]:a) {
            if(x!=u || y!=v) assert(lower(x-u,y-v)>=1000*R);
            for (int dx : {x-u,L-x-u})
                for (int dy : {y-v,L-y-v}) score += lower(dx,dy);
        }
    }
    std::sort(a.begin(),a.end());
    assert(std::adjacent_find(a.begin(),a.end())==a.end());
    assert(W(score)*2*1000 > W(goal)*L*R);
    std::cout << L << "  greater than " << goal << "/1000\n";
}

int main() {
    bound(39,5688426);
    bound(40,5671958);
    lower_trial(40000,5675644);
    lower_trial(39870,5674170);
    // Fraction of the distance from 1/40 to 1/39 up to 100/3987.
    assert(5671958LL*3987 + (5688426-5671958)*39LL*13 < 5674060LL*3987);
}
