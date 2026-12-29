// Exact exclusions in right isosceles triangles for J120-strips-zh.md.
// Compile with g++ -std=c++17 -O2. No floating point tests.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <utility>
#ifdef NDEBUG
#error Assertions must be enabled
#endif

namespace {
using Z = long long;
constexpr int M = 1 << 16;
constexpr int radius[] = {0, 0, 707, 999, 1414, 1850, 1990, 2340};
constexpr int last = 7;
using Vertex = std::pair<int,int>;

struct Triangle {
    int x, y, leg, count;
    std::array<Vertex,3> vertices() const {
        return {{{x,y}, {x+leg,y}, {x,y+leg}}};
    }
    Triangle child(int q, int n=1) const {
        int h = leg/2;
        return {x+((q&1)?h:0), y+((q&2)?h:0), q==3 ? -h : h, n};
    }
};

using State = std::array<Triangle,last>;
int target;
Z limit, nodes;

// All pairs in different cells are rejected if the maximum distance is < 1.
bool conflict(const Triangle &a, const Triangle &b) {
    for (auto p : a.vertices()) for (auto q : b.vertices()) {
        Z u=p.first-q.first, v=p.second-q.second;
        if (u*u+v*v >= limit) return false;
    }
    return true;
}

int capacity(int h) {
    if (2*Z(h)*h<limit) return 1;
    for (int j=2; j<target; ++j)
        if (Z(std::abs(h))*radius[target] <= Z(M)*radius[j]) return j-1;
    return target;
}

void exclude(State a, int n) {
    ++nodes;
    assert(n>0 && n<=target);
    int id=0;
    for (int j=1; j<n; j++) {
        int v=std::abs(a[j].leg), u=std::abs(a[id].leg);
        if (v>u || (v==u && a[j].count>a[id].count)) id=j;
    }
    Triangle p=a[id];
    assert(p.leg%2==0 && p.leg!=0);
    a[id]=a[--n];
    int c[4];
    for (int j=0;j<4;++j) {
        Triangle y=p.child(j);
        c[j]=capacity(y.leg);
        for (int i=0;i<n;i++) if (conflict(y,a[i])) c[j]=0;
    }
    for (int i=0;i<=std::min(p.count,c[0]);++i)
        for (int j=0;j<=std::min(p.count-i,c[1]);++j)
            for (int k=0;k<=std::min(p.count-i-j,c[2]);++k) {
                int l=p.count-i-j-k;
                if (l>c[3]) continue;
                int count[4]={i,j,k,l}, end=n;
                for (int s=0;s<4;++s) if (count[s]>0) {
                    assert(end<target);
                    a[end++]=p.child(s,count[s]);
                }
                exclude(a,end);
            }
}
}

int main() {
    for (target=2;target<=last;++target) {
        nodes=0;
        Z den=Z(radius[target])*radius[target];
        limit=(Z(M)*M*1000000+den-1)/den;
        State root{};
        root[0]={0,0,M,target};
        exclude(root,1);
        std::cout << target << " excluded at " << radius[target]
                  << "/1000 in " << nodes << " states\n";
    }
}
