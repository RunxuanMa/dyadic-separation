// Check the two finite lemmas in the proof of the 9-point theorem.
// g++ -O3 -std=c++17 nine.cpp -o nine && ./nine
// Optional: -DNO_SYMMETRY, -DINTEGER_ROOT (no floating-point acceleration).
// The search uses closed REAL intervals. Endpoints are scaled integers.
// No platform-dependent or rounded value decides any inequality.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
using std::min;
using std::max;
using Z = std::int64_t;
constexpr Z D = 300000000, R = D/1000, START = D/3, STOP = D*472/1000;
constexpr Z CUT = 124264068; // floor(D*(sqrt(2)-1))
constexpr Z sq(Z x) { return x*x; }
static_assert(sq(CUT+D) < 2*sq(D) && 2*sq(D) < sq(CUT+1+D));
static_assert(D%60==0 && 2*sq(D/5)+0 < sq(START));
static_assert(sq(D/5)+sq(D/4)<sq(START));
void require(bool test) {
    if(!test) throw std::runtime_error("Unresolved case / invalid bound");
}

// Every square-root argument is in [0,8*D^2]. Return the exact floor.
Z root(Z n) {
    require(n>=0 && n<=8*sq(D));
#ifdef INTEGER_ROOT
    if(!n) return 0;
    Z u=n; int bits=0;
    while(u){++bits; u>>=1;}
    Z r=Z(1)<<((bits+1)/2);
    for(;;){Z q=(r+n/r)/2; if(q>=r) break; r=q;}
#else
    Z r=Z(std::sqrt(double(n)));  // initial guess only
    require(0<=r && r<=3*D);
    while(sq(r)>n) --r;
    while(sq(r+1)<=n) ++r;
#endif
    require(sq(r)<=n && n<sq(r+1));
    return r;
}
Z norm(Z x,Z y){return root(sq(x)+sq(y));}
struct Interval {
    Z lo, hi;
    Z width() const {return hi-lo;}
    Z anchor() const {return lo+hi>=D ? hi:lo;}
    Interval flip() const {return {D-hi,D-lo};}
};
using Rect=std::array<Interval,2>;
using Boxes=std::array<Rect,9>;
using Pt=std::array<Z,2>;
struct Candidate {
    std::array<Pt,9> p;
    Z lower;
};
Candidate candidate(Z t) {
    // Coordinates rounded DOWN. Only point 8 is rounded.
    Z a=D-t, x=a/2, y=root(4*sq(t)-sq(a))/2;
    if(t>CUT) x=y=(a+root(2*sq(t)-sq(a)))/2;
    Candidate c{};
    c.p={{{0,0},{D,0},{D,D},{0,D},{a,0},{a,D},{0,a},{D,a},{x,y}}};
    c.lower=-16; // movement of point 8 costs less than 8*sqrt(2)
    for(int i=0;i<9;++i) for(int j=0;j<i;++j)
        c.lower+=norm(c.p[i][0]-c.p[j][0],c.p[i][1]-c.p[j][1]);
    return c;
}
struct Range {
    Z l,h;
    Candidate left,right;
    Boxes centers;
    Range(Z low,Z high):l(low),h(high),left(candidate(l)),right(candidate(h)) {
        require(START<=l && l<h && h<=STOP);
        for(int i=0;i<9;i++) for(int k=0;k<2;k++){
            Z a=left.p[i][k],b=right.p[i][k];
            centers[i][k]={min(a,b),max(a,b)+(i==8)};
        }
        // Q_x decreases to t=sqrt(2)-1 and then increases. Q_y increases.
        if(l<=CUT && h>CUT) centers[8][0].lo=(D-CUT-1)/2;
    }
};

// Lemma G. Bound gradient components by G units per 1, rounding outwards.
constexpr Z G=10000000;
Z componentLower(Z lo,Z ylo,Z yhi) {
    if(!lo) return 0;
    Z transverse=lo>0 ? max(std::abs(ylo),std::abs(yhi)) :
                          max(Z(0),max(ylo,-yhi));
    Z den=norm(lo,transverse)+(lo>0);
    require(den>0);
    return (lo*G)/den-1;
}
bool gradients(const Range& rg) {
    Boxes b=rg.centers;
    for(auto& pt:b) for(auto& a:pt){
        a.lo=max(Z(0),a.lo-R);
        a.hi=min(D,a.hi+R);
    }
    for(int i=0;i<9;++i)for(int k=0;k<2;++k){
        Z lo=0,hi=0;
        for(int j=0;j<9;++j)if(i!=j){
            Z x=b[i][k].lo-b[j][k].hi, X=b[i][k].hi-b[j][k].lo;
            Z y=b[i][1-k].lo-b[j][1-k].hi,Y=b[i][1-k].hi-b[j][1-k].lo;
            if(x<=0 && X>=0 && y<=0 && Y>=0) return false;
            lo+=componentLower(x,y,Y);
            hi-=componentLower(-X,-Y,-y);
        }
        if(i==8) {
            // Both negative. On the diagonal branch use 2 for both.
            Z cap=(k==0 || rg.h>CUT)?2*G:435*G/100;
            if(lo<=-cap || hi>=0)return false;
        } else if(i<4 || (i<6 ? k==1 : k==0)) {
            Z gain=rg.left.p[i][k]==D?lo:-hi;
            Z need=i==4?436*G/100:390*G/100;
            if(gain<=need)return false;
        } else if(lo<=0 || hi>=2*G) return false;
    }
    return true;
}
Z gnodes=0,gleaves=0;
void proveG(const Range& rg){
    ++gnodes;
    if(gradients(rg)){++gleaves;return;}
    require(rg.h-rg.l>1);
    Z m=(rg.l+rg.h)/2;
    proveG(Range(rg.l,m));
    proveG(Range(m,rg.h));
}

// Lemma L. The feasibility contraction uses t >= l/D.
// A pass may stop early. This only keeps extra points.
bool spacing(Boxes& b,Z l) {
    for(int pass=0;pass<6;pass++){
        bool changed=false;
        for(int i=0;i<9;i++)for(int j=0;j<i;j++)for(int k=0;k<2;k++){
            auto r=b[i][1-k],s=b[j][1-k];
            Z v=max(r.hi-s.lo,s.hi-r.lo);
            if(v>=l)continue;
            Z gap=root(sq(l)-sq(v));
            Interval *a=&b[i][k], *c=&b[j][k];
            if(a->hi-c->lo>=gap){
                if(c->hi-a->lo>=gap)continue;
                std::swap(a,c);
            }
            // c must be the larger coordinate.
            if(c->hi-a->lo<gap)return false;
            if(a->hi>c->hi-gap){a->hi=c->hi-gap;changed=true;}
            if(c->lo<a->lo+gap){c->lo=a->lo+gap;changed=true;}
        }
        if(!changed)break;
    }
    return true;
}
// Separate the objective with 2|p_i-p_j| <=
// |2p_i-a_i-a_j|+|2p_j-a_i-a_j|. Each summand is convex.
// Its rectangular maximum and its four edge maxima occur at vertices.
bool objective(Boxes& b,Z lower,bool& again){
    Z penalty[9][2][2],total=0;
    Pt a[9];
    for(int i=0;i<9;i++)a[i]={b[i][0].anchor(),b[i][1].anchor()};
    for(int i=0;i<9;i++){
        Z l=2*b[i][0].lo-a[i][0],r=2*b[i][0].hi-a[i][0];
        Z u=2*b[i][1].lo-a[i][1],v=2*b[i][1].hi-a[i][1];
        Z lu=8,lv=8,ru=8,rv=8; // add one unit for each floored distance
        for(int j=0;j<9;j++)if(i!=j){
            lu+=norm(l-a[j][0],u-a[j][1]); lv+=norm(l-a[j][0],v-a[j][1]);
            ru+=norm(r-a[j][0],u-a[j][1]); rv+=norm(r-a[j][0],v-a[j][1]);
        }
        Z M=max(max(lu,lv),max(ru,rv));
        total+=M;
        penalty[i][0][0]=M-max(lu,lv);penalty[i][0][1]=M-max(ru,rv);
        penalty[i][1][0]=M-max(lu,ru);penalty[i][1][1]=M-max(lv,rv);
    }
    Z slack=total-2*lower;
    if(slack<0)return false;
    for(int i=0;i<9;i++)for(int k=0;k<2;k++){
        Interval& x=b[i][k];
        Z w=x.width(),p=penalty[i][k][0],q=penalty[i][k][1];
        require(w>=0 && min(p,q)==0);
        if(!w)continue;
        // Linear interpolation between the two opposite edges.
        // slack < penalty <= 24D+8 in either product below.
        if(p>slack)x.lo=x.hi-(slack*w+p-1)/p;
        if(q>slack)x.hi=x.lo+(slack*w+q-1)/q;
        if(x.width()*4<=w*3)again=true;
    }
    return true;
}

bool localized(const Boxes& b,const Range& rg){
    for(int g=0;g<8;g++){
        int mask=0;
        for(int i=0;i<9;i++){
            Interval x=b[i][g&1],y=b[i][1-(g&1)];
            if(g&2)x=x.flip();
            if(g&4)y=y.flip();
            int j=0;
            for(;j<9;j++){
                const auto &r=rg.centers[j];
                if(x.lo>=r[0].hi-R && x.hi<=r[0].lo+R &&
                   y.lo>=r[1].hi-R && y.hi<=r[1].lo+R) break;
            }
            if(j==9)break;
            mask|=1<<j;
        }
        if(mask==511)return true; // all 9 different labels were used
    }
    return false;
}
Z roots=0,nodes=0,nearby=0,impossible=0,low=0,splitT=0,splitP=0;
int deepest=0;
void visit(Boxes b,const Range& rg,int depth) {
    require(depth<=450);
    ++nodes;deepest=max(deepest,depth);
    for(int pass=0;pass<5;pass++){
        if(!spacing(b,rg.l)){++impossible;return;}
        bool again=false;
        // At every t in [l,h], the optimal score is at least the score
        // of the feasible endpoint configuration constructed at h.
        if(!objective(b,rg.right.lower,again)){++low;return;}
        if(!again)break;
    }
    if(localized(b,rg)){++nearby;return;}
    int index=-1,axis=-1; Z w=-1;
    for(int i=0;i<9;i++)for(int k=0;k<2;k++)if(b[i][k].width()>w){
        w=b[i][k].width(); index=i;axis=k;
    }
    // This test is just a choice of coordinate to split. Neither child is omitted.
    if(rg.h-rg.l>1 && (w<=100 || rg.left.lower-rg.right.lower>=w/3)){
        ++splitT;
        Z m=(rg.l+rg.h)/2;
        visit(b,Range(rg.l,m),depth+1);visit(b,Range(m,rg.h),depth+1);
    } else {
        ++splitP;
        require(w>=2);
        Boxes other=b;
        Z mid=b[index][axis].lo+w/2;
        b[index][axis].hi=other[index][axis].lo=mid;
        visit(b,rg,depth+1);visit(other,rg,depth+1);
    }
}

void enumerate(const Range& rg,Boxes& b,int n,int start,int mask) {
    if(n==9) {
#ifndef NO_SYMMETRY
        // Reflection in the x and/or y axes of the grid through its center.
        // No transpose is used to reduce the rectangular grid.
        for(int g=1;g<4;g++){
            int image=0;
            for(int k=0;k<20;k++)if(mask&(1<<k)){
                int x=k%5,y=k/5;
                if(g&1)x=4-x;
                if(g&2)y=3-y;
                image|=1<<(5*y+x);
            }
            if(image<mask)return;
        }
#endif
        ++roots;visit(b,rg,0);return;
    }
    for(int k=start;k<=20-(9-n);k++){
        int x=k%5,y=k/5;
        b[n][0]={x*(D/5),(x+1)*(D/5)};
        b[n][1]={y*(D/4),(y+1)*(D/4)};
        enumerate(rg,b,n+1,k+1,mask|(1<<k));
    }
}

int main(){
    Range all(START,STOP);
    proveG(all);
    std::cout<<"G: nodes="<<gnodes<<" certified intervals="<<gleaves<<std::endl;
    Boxes boxes{};
    enumerate(all,boxes,0,0,0);
    require(nodes==roots+2*(splitT+splitP));
    require(impossible+low+nearby==roots+splitT+splitP);
    std::cout<<"L: roots="<<roots<<" nodes="<<nodes<<" depth="<<deepest
             <<"\nspacing="<<impossible<<" score="<<low<<" localized="<<nearby
             <<"\nsplit parameter="<<splitT<<" split coordinate="<<splitP
             <<"\nPASS\n";
}
