// Exact integer tests for the modification of an alternating cut.
// The small amplitudes are represented by ordered symbols. A direct
// floating point test would underflow even on the smaller grids.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
using I = long long;
int divf(int a,int b) { return a/b-(a%b<0); }

struct State {
    int base, step, stage;
    // base = four times the unmodified P. The correction, in unscaled
    // units, is 0 or one of +/- (lambda, high, lambda) in that stage.
    State operator-() const { return {-base,-step,stage}; }
    State translate(int x) const {return {base+4*x,step,stage};}
    bool operator==(const State& y) const {
        return base==y.base && step==y.step && stage==y.stage;
    }
    int rank() const {
        if (!step) return 0;
        return (step<0?-1:1)*(2*stage+(std::abs(step)==2));
    }
    bool increases(const State& y) const {
        return *this==y || (base<y.base && y.base-base>=4)
                || (base==y.base && rank()<y.rank());
    }
};

struct Strip {
    int M,k,p,q,b,width,limit,n,parity,twoc;
    // Offset table for each column i-j+k*d modulo M in a slab d.
    struct Line { int level, at, dist; };
    std::vector<Line> tab;
    Strip(int m,int h,int P,int Q): M(2*m),k(2*h),p(P),q(Q) {
        b=p*M-q*k;
        width=b/8;
        limit=(3*q+2)*M;
        n=1+20*limit/width;
        parity=1-((m-h+b/2)&1);
        twoc=2*p-2*q-p*q;
        assert(b>0 && width>10 && 3*h*h>m*m && 3*h*h-m*m<m);
        assert(2*I(limit)*10 < I(width)*n);
        for (int s=0; s<M; ++s) {
            int lev=0, at=-1, dist=0;
            for (int t=0; t<q; ++t) {
                int a=s-(M+b-k)/2-t*k;
                lev+=divf(a,M);
                int r=a-divf(a+M/2,M)*M;
                if (std::abs(r)<=width) {
                    assert(at==-1);
                    at=t; dist=r;
                }
            }
            tab.push_back({lev,at,dist});
        }
    }
    // Stage lengths exactly 2*limit/n. s is the distance-coordinate
    // times M and v the time-coordinate times M.
    State modify(int base,int s,int v) const {
        if (s>0) return -modify(-base,-s,-v);
        assert(s<0 && std::abs(v)<limit);
        I z=I(v+limit)*n;
        int stage=int(z/(2*limit))+1;
        if (5*s<-4*width) return {base,0,0};
        if (5*s<-3*width) return {base,1,stage};
        if (I(5*s+2*width)*n < 5*(z%(2*limit))) return {base,2,stage};
        return {base,3,stage};
    }
    struct Place { int r,dist,time; };
    bool place(int i,int j,Place& u) const {
        int sy=divf(j,k);
        j-=sy*k;
        int y=j-k/2;
        int w=i-y-M*divf(i-y,M)-M/2;
        int slab=(y<0?-1:0);
        if (2*std::abs(w)<=b+2*width+8) {
            // Delete a thin buffer about an extended inclined cut.
            if (std::abs(4*y+w)<=16) return false;
            slab=4*y+w<0?-1:0;
        }
        int v=i-j+slab*k;
        int a=divf(v,M);
        auto L=tab[v-a*M];
        u.r=L.level+q*a-p*(sy+slab);
        u.dist=0; u.time=0;
        if (L.at>=0) {
            assert(L.dist!=0);
            u.dist=L.dist;
            u.time=L.dist+2*(y+k*(L.at-slab))-q*k;
        }
        return true;
    }
    State shape(Place r,int xi) const {
        int B=2*r.r-twoc+(r.r%2==0?xi:-xi);
        if (!r.dist) return {B,0,0};
        int below=r.r-(r.dist>0);
        int jump=2-2*(below%2==0?xi:-xi);
        assert(jump==4 || jump==0);
        if (!jump) return {B,0,0};
        return modify(B,r.dist,r.time);
    }
};

struct Count {
    I fixed=0, main=0, drops=0, rise=0, first=0;
    void across(State x,State y) {
        if (x==y) { ++fixed; return; }
        if (x.base!=y.base) {
            assert(y.base-x.base==4 && x.step==3 && y.step==-3);
            ++main; return;
        }
        assert(y.step==x.step+1);
        if (x.step!=0 && y.step!=0) assert(x.stage==y.stage);
        if (x.step==2 || y.step==-2) ++drops;
        else if (x.step==0 || y.step==0) ++first;
        else ++rise;
    }
};

void grid(int m,int h,int p,int q) {
    Strip s(m,h,p,q);
    struct Row {
        bool in=false;
        State x[2],y[2];
    };
    std::vector<Row> old(s.M+1),cur(s.M+1);
    std::array<Count,2> check{};
    I edges=0;
    for (int j=0; j<=s.k; ++j) {
        for (int i=(s.parity+j)%2; i<=s.M; i+=2) {
            Row& c=cur[i];
            Strip::Place a,b;
            c.in=s.place(i,j,a) && s.place(i,-j,b);
            if (!c.in) continue;
            for (int d: {0,1}) {
                int xi=1-2*d;
                State x=c.x[d]=s.shape(a,xi);
                State y=c.y[d]=s.shape(b,xi);
                if (i==0 || i==s.M) assert(x==(-y).translate(q*(i/s.M)));
                if (j==0 || j==s.k) assert(x==y.translate(-p*(j/s.k)));
                if (i>1 && cur[i-2].in) {
                    assert(cur[i-2].x[d].increases(x));
                    assert(cur[i-2].y[d].increases(y));
                    ++edges;
                }
                if (i>0 && old[i-1].in) {
                    assert(old[i-1].x[d].increases(x));
                    check[d].across(old[i-1].y[d],y);
                    ++edges;
                }
                if (i<s.M && old[i+1].in) {
                    assert(y.increases(old[i+1].y[d]));
                    check[d].across(x,old[i+1].x[d]);
                    ++edges;
                }
            }
        }
        old.swap(cur);
        std::fill(cur.begin(),cur.end(),Row{});
    }
    std::cout<<"m="<<m<<", k="<<s.k<<", (p,q)=("<<p<<","<<q<<")"
             <<", width="<<s.width<<"/"<<s.M<<", stages="<<s.n
             <<", edge checks="<<edges<<"\n";
    for (auto c:check) {
        assert(c.main>0 && c.drops>0 && c.first>0 && c.rise>0);
        std::cout<<"  main "<<c.main<<", drops "<<c.drops<<", rises "
                 <<c.rise<<", first "<<c.first<<"\n";
    }
}
int main() {
    grid(265,153,1,1);
    grid(627,362,3,5);
    grid(2340,1351,11,19);
}
