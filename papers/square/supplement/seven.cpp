// Seven points in a unit square with prescribed minimum separation.
// Compile with GCC or Clang supporting __int128.
// g++ -std=c++17 -O3 seven.cpp -o seven && ./seven
// -DINTEGER_ROOT -DNO_SYMMETRY uses integer roots and all 36 pairs
// of empty cells for each localization. Default square-root guesses
// are corrected and verified by integer comparisons.
// Each namespace is a self-contained check for one part of the proof.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>

namespace low7 {
using std::min;
using std::max;
using Z = std::int64_t;
constexpr Z D = 300000000, R = D/200, START = 0, STOP = D*134/1000;
constexpr Z sq(Z x) { return x*x; }
static_assert(D%6==0 && 2*sq(D/3)<sq(D/2));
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
using Boxes=std::array<Rect,7>;
using Pt=std::array<Z,2>;
struct Candidate {
    std::array<Pt,7> p;
    Z lower;
};
Candidate candidate(Z z) {
    // z is the inward offset, so coordinates are exact scaled integers.
    Z H = D/2;
    Candidate c{};
    c.p={{{0,0},{D,0},{D,D},{0,D},{H,z},{H,D-z},{z,H}}};
    c.lower=0;
    for(int i=0;i<7;++i) for(int j=0;j<i;++j)
        c.lower+=norm(c.p[i][0]-c.p[j][0],c.p[i][1]-c.p[j][1]);
    return c;
}
struct Range {
    Z l,h;
    Candidate left,right;
    Boxes centers;
    Z minsep2;
    Range(Z low,Z high):l(low),h(high),left(candidate(l)),right(candidate(h)),minsep2(sq(D/2)+sq(l)){
        require(START<=l && l<h && h<=STOP);
        for(int i=0;i<7;i++) for(int k=0;k<2;k++){
            Z a=left.p[i][k],b=right.p[i][k];
            centers[i][k]={min(a,b),max(a,b)};
        }
    }
};

// Lemma L. The feasibility contraction uses t*t >= minsep2/(D*D).
// A pass may stop early. This only keeps extra points.
bool spacing(Boxes& b,Z minsep2) {
    for(int pass=0;pass<6;pass++){
        bool changed=false;
        for(int i=0;i<7;i++)for(int j=0;j<i;j++)for(int k=0;k<2;k++){
            auto r=b[i][1-k],s=b[j][1-k];
            Z v=max(r.hi-s.lo,s.hi-r.lo);
            if(sq(v)>=minsep2)continue;
            Z gap=root(minsep2-sq(v));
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
    Z penalty[7][2][2],total=0;
    Pt a[7];
    for(int i=0;i<7;i++)a[i]={b[i][0].anchor(),b[i][1].anchor()};
    for(int i=0;i<7;i++){
        Z l=2*b[i][0].lo-a[i][0],r=2*b[i][0].hi-a[i][0];
        Z u=2*b[i][1].lo-a[i][1],v=2*b[i][1].hi-a[i][1];
        Z lu=6,lv=6,ru=6,rv=6; // add one unit for each floored distance
        for(int j=0;j<7;j++)if(i!=j){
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
    for(int i=0;i<7;i++)for(int k=0;k<2;k++){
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
        for(int i=0;i<7;i++){
            Interval x=b[i][g&1],y=b[i][1-(g&1)];
            if(g&2)x=x.flip();
            if(g&4)y=y.flip();
            int j=0;
            for(;j<7;j++){
                const auto &r=rg.centers[j];
                if(x.lo>=r[0].hi-R && x.hi<=r[0].lo+R &&
                   y.lo>=r[1].hi-R && y.hi<=r[1].lo+R) break;
            }
            if(j==7)break;
            mask|=1<<j;
        }
        if(mask==127)return true; // all 7 different labels were used
    }
    return false;
}
Z roots=0,nodes=0,nearby=0,impossible=0,low=0,splitT=0,splitP=0;
int deepest=0;
void visit(Boxes b,const Range& rg,int depth) {
    require(depth<=450);
    ++nodes;deepest=max(deepest,depth);
    for(int pass=0;pass<5;pass++){
        if(!spacing(b,rg.minsep2)){++impossible;return;}
        bool again=false;
        // At every offset in [l,h], the target score is at least its value
        // at the upper offset by monotonicity of the candidate score.
        if(!objective(b,rg.right.lower,again)){++low;return;}
        if(!again)break;
    }
    if(localized(b,rg)){++nearby;return;}
    int index=-1,axis=-1; Z w=-1;
    for(int i=0;i<7;i++)for(int k=0;k<2;k++)if(b[i][k].width()>w){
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

void run(){
    Range all(START,STOP);
    Boxes boxes{};
    for (int h1=0;h1<9;h1++) for(int h2=0;h2<h1;h2++) {
#ifndef NO_SYMMETRY
        // Keep the lexicographically first pair of holes in each orbit.
        bool skip=false;
        for(int g=1;g<8;g++){
            auto image=[g](int k){
                int x=k%3,y=k/3;
                if(g&1)std::swap(x,y);
                if(g&2)x=2-x;
                if(g&4)y=2-y;
                return x+3*y;
            };
            int a=image(h1),b=image(h2);
            if(max(a,b)*9+min(a,b)<h1*9+h2)skip=true;
        }
        if(skip)continue;
#endif
        int n=0;
        for(int k=0;k<9;k++) if(k!=h1 && k!=h2){
            int x=k%3,y=k/3;
            boxes[n][0]={x*(D/3),(x+1)*(D/3)};
            boxes[n][1]={y*(D/3),(y+1)*(D/3)};
            n++;
        }
        require(n==7);
        ++roots;visit(boxes,all,0);
    }
    require(nodes==roots+2*(splitT+splitP));
    require(impossible+low+nearby==roots+splitT+splitP);
    std::cout<<"L: roots="<<roots<<" nodes="<<nodes<<" depth="<<deepest
             <<"\nspacing="<<impossible<<" score="<<low<<" localized="<<nearby
             <<"\nsplit parameter="<<splitT<<" split coordinate="<<splitP
             <<"\nPASS\n";
}

} // namespace low7

namespace mid7 {
using std::min;
using std::max;
using Z = std::int64_t;
constexpr Z D = 300000000, R = D/500, START = 155291427, STOP = 158359214;
constexpr Z sq(Z x){return x*x;}
static_assert(D%6==0 && 2*sq(D/3)<sq(D/2));
// d > START/D iff (2D^2-START^2)^2 > 3D^4.
// Instead use 2-sqrt(3) via the exact rational bound sqrt(3)<17320508076/10^10.
// 64-bit routine below avoids large products by using long divisions.
static_assert(20*sq(D)>sq(5*D-STOP));
static_assert(START*10000>D*5176 && STOP*10000<D*5279);
static_assert(2*sq(D)-sq(START)>Z(17320508076)*9000000);
static_assert(sq(1732050807) + 2*1732050807LL*6/10 > 3*sq(1000000000));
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
    Interval flip() const {return {D-hi,D-lo};}
};
using Rect=std::array<Interval,2>;
using Boxes=std::array<Rect,7>;
using Pt=std::array<Z,2>;
struct Candidate {
    std::array<Pt,7> p;
    Z lower;
};
Candidate candidate(Z t) {
    Z h=root(sq(t)-sq(D/2)),b=root(2*t*D-sq(D)),a=D-t;
    Candidate c{};
    c.p={{{0,D},{D,D},{b,0},{D-b,0},{0,a},{D,a},{D/2,D-h}}};
    c.lower=-18;
    for(int i=0;i<7;++i) for(int j=0;j<i;++j)
        c.lower+=norm(c.p[i][0]-c.p[j][0],c.p[i][1]-c.p[j][1]);
    return c;
}
struct Range {
    Z l,h;
    Candidate left,right;
    Boxes centers;
    Range(Z low,Z high):l(low),h(high),left(candidate(l)),right(candidate(h)){
        require(START<=l && l<h && h<=STOP);
        for(int i=0;i<7;i++) for(int k=0;k<2;k++){
            Z a=left.p[i][k],b=right.p[i][k];
            centers[i][k]={min(a,b)-1,max(a,b)+1};
        }
    }
};

// Lemma L. The feasibility contraction uses t >= l/D.
// A pass may stop early. This only keeps extra points.
bool spacing(Boxes& b,Z l) {
    for(int pass=0;pass<6;pass++){
        bool changed=false;
        for(int i=0;i<7;i++)for(int j=0;j<i;j++)for(int k=0;k<2;k++){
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
bool objective(const Boxes& b,Z lower){
    Z upper=21;
    for(int i=0;i<7;i++) for(int j=0;j<i;j++){
        Z dx=max(b[i][0].hi-b[j][0].lo,b[j][0].hi-b[i][0].lo);
        Z dy=max(b[i][1].hi-b[j][1].lo,b[j][1].hi-b[i][1].lo);
        upper+=norm(dx,dy);
    }
    return upper>=lower;
}

bool localized(const Boxes& b,const Range& rg){
    for(int g=0;g<8;g++){
        int mask=0;
        for(int i=0;i<7;i++){
            Interval x=b[i][g&1],y=b[i][1-(g&1)];
            if(g&2)x=x.flip();
            if(g&4)y=y.flip();
            int j=0;
            for(;j<7;j++){
                const auto &r=rg.centers[j];
                if(x.lo>=r[0].hi-R && x.hi<=r[0].lo+R &&
                   y.lo>=r[1].hi-R && y.hi<=r[1].lo+R) break;
            }
            if(j==7)break;
            mask|=1<<j;
        }
        if(mask==127)return true; // all 7 different labels were used
    }
    return false;
}
// Adjacent left + bottom side cells, with three known corners.
bool adj(const Boxes& b){
    for(int g=0;g<4;g++){
        Boxes z=b;
        int cell[9];std::fill(cell,cell+9,-1);
        for(int i=0;i<7;i++){
            int c=0;
            for(int k=0;k<2;k++){
                if(g&(1<<k))z[i][k]=z[i][k].flip();
                int id=z[i][k].hi<=D/3?0:z[i][k].lo>=2*D/3?2:1;
                c+=(k?3:1)*id;
            }
            cell[c]=i;
        }
        if(cell[0]<0||cell[1]<0||cell[2]<0||cell[3]<0||cell[6]<0)continue;
        if(z[cell[0]][0].hi<=2*z[cell[3]][0].lo &&
            z[cell[6]][0].hi<=2*z[cell[3]][0].lo &&
            z[cell[0]][1].hi<=2*z[cell[1]][1].lo &&
            z[cell[2]][1].hi<=2*z[cell[1]][1].lo)return true;
    }
    return false;
}
Z corners=0;
Z roots=0,nodes=0,nearby=0,impossible=0,low=0,splitT=0,splitP=0;
int deepest=0;
void visit(Boxes b,const Range& rg,int depth) {
    require(depth<=450);
    ++nodes;deepest=max(deepest,depth);
    if(!spacing(b,rg.l)){++impossible;return;}
    if(!objective(b,rg.right.lower)){++low;return;}
    if(adj(b)){++corners;return;}
    if(localized(b,rg)){++nearby;return;}
    int index=-1,axis=-1; Z w=-1;
    for(int i=0;i<7;i++)for(int k=0;k<2;k++)if(b[i][k].width()>w){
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

void run(){
    Range all(START,STOP);
    Boxes boxes{};
    for (int hole=0;hole<9;++hole)for(int hole2=hole+1;hole2<9;hole2++){
        int n=0;
        for(int k=0;k<9;k++) if(k!=hole&&k!=hole2){
            int x=k%3,y=k/3;
            boxes[n][0]={x*(D/3),(x+1)*(D/3)};
            boxes[n][1]={y*(D/3),(y+1)*(D/3)};
            n++;
        }
        require(n==7);
        ++roots;visit(boxes,all,0);
    }
    require(nodes==roots+2*(splitT+splitP));
    require(impossible+low+nearby+corners==roots+splitT+splitP);
    std::cout<<"L: roots="<<roots<<" nodes="<<nodes<<" depth="<<deepest
             <<"\nspacing="<<impossible<<" score="<<low<<" corners="<<corners<<" localized="<<nearby
             <<"\nsplit parameter="<<splitT<<" split coordinate="<<splitP
             <<"\nPASS\n";
}

} // namespace mid7

namespace bridge7 {
using std::min;
using std::max;
using Z = std::int64_t;
constexpr Z D = 300000000, R = D/1000, START = 158359213, STOP = 158520000, ALT=158490000;
constexpr Z sq(Z x) { return x*x; }
static_assert(sq(5*D-START)>20*sq(D) && sq(5*D-START-1)<20*sq(D));
static_assert(D%6==0 && 2*sq(D/3)<sq(D/2));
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
using Boxes=std::array<Rect,7>;
using Pt=std::array<Z,2>;
// All coordinates are real intervals scaled by D. Use outward rounding.
Interval scalar(Z z){return {z,z};}
Interval radical(Z x,Z y){require(x<=y);return {root(max(Z(0),x)),root(max(Z(0),y))+1};}
Interval third(Interval t,Interval x){return radical(sq(t.lo)-sq(x.hi),sq(t.hi)-sq(x.lo));}
Boxes model(Z l,Z h,bool alt){
    Interval t{l,h},b=radical(2*l*D-sq(D),2*h*D-sq(D)),U=scalar(D),O=scalar(0);
    if(alt){
        auto r=b.flip(),a=t.flip();
        Interval z{r.lo/2,(r.hi+1)/2},w=third(t,z);
        return {{{O,O},{U,U},{O,r},{r,O},{U,a},{a,U},{z,w}}};
    }
    Interval c{l+b.lo,h+b.hi},x=third(t,c.flip()).flip(),j=third(t,x);
    Interval y{(D-j.hi)/2,(D-j.lo+1)/2};
    return {{{O,O},{t,O},{U,b},{U,c},{x,U},{O,j.flip()},{third(t,y),y}}};
}
Z bound(const Boxes& p){
    Z s=0;
    for(int i=0;i<7;i++)for(int j=0;j<i;j++){
        Z d[2];
        for(int k=0;k<2;k++)d[k]=max(Z(0),max(p[i][k].lo-p[j][k].hi,p[j][k].lo-p[i][k].hi));
        s+=norm(d[0],d[1]);
    }
    return s;
}
Z score(Z t){
    Z s=bound(model(t,t,false));
    if(t>=ALT)s=max(s,bound(model(t,t,true)));
    return s;
}
struct Range {
    Z l,h,left,right,minsep2;
    Boxes main,alt;
    Range(Z low,Z high):l(low),h(high),left(score(l)),right(score(h)),minsep2(sq(l)),
          main(model(l,h,false)),alt(model(l,h,true)){
        require(START<=l && l<h && h<=STOP);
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

void proveG(){
   constexpr Z E=D/1000;
   auto I=[](Z l,Z h){return Interval{l*E,h*E};};
   Boxes b={{{I(0,1),I(0,1)},{I(524,531),I(0,1)},
             {I(999,1000),I(232,241)},{I(999,1000),I(760,770)},
             {I(523,531),I(999,1000)},{I(0,1),I(945,1000)},
             {I(165,236),I(470,502)}}};
   // lower, upper in tenths, in the same order as the coordinates.
   Z L[14]={-40,-40,0,-50,40,-23,40,0,0,39,-40,33,-27,-3};
   Z U[14]={-35,-35,10,-38,43,0,43,23,10,43,-34,38,-18,3};
   for(int i=0;i<7;i++)for(int k=0;k<2;k++){
       Z lo=0,hi=0;
       for(int j=0;j<7;j++)if(i!=j){
           Z x=b[i][k].lo-b[j][k].hi, X=b[i][k].hi-b[j][k].lo;
           Z y=b[i][1-k].lo-b[j][1-k].hi,Y=b[i][1-k].hi-b[j][1-k].lo;
           require(!(x<=0 && X>=0 && y<=0 && Y>=0));
           lo+=componentLower(x,y,Y);
           hi-=componentLower(-X,-Y,-y);
       }
       require(lo>L[2*i+k]*G/10 && hi<U[2*i+k]*G/10);
   }
}
// Lemma L. The feasibility contraction uses t*t >= minsep2/(D*D).
// A pass may stop early. This only keeps extra points.
bool spacing(Boxes& b,Z minsep2) {
    for(int pass=0;pass<6;pass++){
        bool changed=false;
        for(int i=0;i<7;i++)for(int j=0;j<i;j++)for(int k=0;k<2;k++){
            auto r=b[i][1-k],s=b[j][1-k];
            Z v=max(r.hi-s.lo,s.hi-r.lo);
            if(sq(v)>=minsep2)continue;
            Z gap=root(minsep2-sq(v));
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
    Z penalty[7][2][2],total=0;
    Pt a[7];
    for(int i=0;i<7;i++)a[i]={b[i][0].anchor(),b[i][1].anchor()};
    for(int i=0;i<7;i++){
        Z l=2*b[i][0].lo-a[i][0],r=2*b[i][0].hi-a[i][0];
        Z u=2*b[i][1].lo-a[i][1],v=2*b[i][1].hi-a[i][1];
        Z lu=6,lv=6,ru=6,rv=6; // add one unit for each floored distance
        for(int j=0;j<7;j++)if(i!=j){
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
    for(int i=0;i<7;i++)for(int k=0;k<2;k++){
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

bool localized(const Boxes& b,const Boxes& ref){
    for(int g=0;g<8;g++){
        int mask=0;
        for(int i=0;i<7;i++){
            Interval x=b[i][g&1],y=b[i][1-(g&1)];
            if(g&2)x=x.flip();
            if(g&4)y=y.flip();
            int j=0;
            for(;j<7;j++){
                const auto &r=ref[j];
                if(x.lo>=r[0].hi-R && x.hi<=r[0].lo+R &&
                   y.lo>=r[1].hi-R && y.hi<=r[1].lo+R) break;
            }
            if(j==7)break;
            mask|=1<<j;
        }
        if(mask==127)return true; // all 7 different labels were used
    }
    return false;
}
Z roots=0,nodes=0,nearby=0,impossible=0,low=0,splitT=0,splitP=0;
int deepest=0;
void visit(Boxes b,const Range& rg,int depth) {
    require(depth<=450);
    ++nodes;deepest=max(deepest,depth);
    for(int pass=0;pass<5;pass++){
        if(!spacing(b,rg.minsep2)){++impossible;return;}
        bool again=false;
        // The right endpoint configuration is feasible for every smaller t.
        if(!objective(b,rg.right,again)){++low;return;}
        if(!again)break;
    }
    if(localized(b,rg.main) || (rg.l>=ALT && localized(b,rg.alt))){++nearby;return;}
    int index=-1,axis=-1; Z w=-1;
    for(int i=0;i<7;i++)for(int k=0;k<2;k++)if(b[i][k].width()>w){
        w=b[i][k].width(); index=i;axis=k;
    }
    // This test is just a choice of coordinate to split. Neither child is omitted.
    if(rg.h-rg.l>1 && (w<=100 || rg.left-rg.right>=w/3)){
        ++splitT;
        Z m=rg.l<ALT && rg.h>ALT ? ALT : (rg.l+rg.h)/2;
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

void run(){
    proveG();
    Range all(START,STOP);
    Boxes boxes{};
    for (int h1=0;h1<9;h1++) for(int h2=0;h2<h1;h2++) {
#ifndef NO_SYMMETRY
        // Keep the lexicographically first pair of holes in each orbit.
        bool skip=false;
        for(int g=1;g<8;g++){
            auto image=[g](int k){
                int x=k%3,y=k/3;
                if(g&1)std::swap(x,y);
                if(g&2)x=2-x;
                if(g&4)y=2-y;
                return x+3*y;
            };
            int a=image(h1),b=image(h2);
            if(max(a,b)*9+min(a,b)<h1*9+h2)skip=true;
        }
        if(skip)continue;
#endif
        int n=0;
        for(int k=0;k<9;k++) if(k!=h1 && k!=h2){
            int x=k%3,y=k/3;
            boxes[n][0]={x*(D/3),(x+1)*(D/3)};
            boxes[n][1]={y*(D/3),(y+1)*(D/3)};
            n++;
        }
        require(n==7);
        ++roots;visit(boxes,all,0);
    }
    require(nodes==roots+2*(splitT+splitP));
    require(impossible+low+nearby==roots+splitT+splitP);
    std::cout<<"L: roots="<<roots<<" nodes="<<nodes<<" depth="<<deepest
             <<"\nspacing="<<impossible<<" score="<<low<<" localized="<<nearby
             <<"\nsplit parameter="<<splitT<<" split coordinate="<<splitP
             <<"\nPASS\n";
}

} // namespace bridge7

namespace cross7 {
using std::max;
using std::min;
using Z=__int128;
constexpr Z D=100000000000000000LL;
Z sq(Z a){return a*a;}
Z root(Z a){
    if(a<0||a>=sq(2*D))throw std::runtime_error("radicand out of range");
    Z l=0,u=2*D;
    while(l+1<u){Z m=(l+u)/2;if(sq(m)<=a)l=m;else u=m;}
    return l;
}
struct I{Z l,h;I flip() const{return {D-h,D-l};}};
I third(I t,I x){return {root(sq(t.l)-sq(x.h)),root(sq(t.h)-sq(x.l))+1};}
I half(I z){return {z.l/2,(z.h+1)/2};}
using Points=std::array<std::array<I,2>,7>;
I score(const Points &p){
    I y{0,0};
    for(int i=0;i<7;i++)for(int j=0;j<i;j++){
        Z l=0,h=0;
        for(int k=0;k<2;k++){
            I x=p[i][k],z=p[j][k];
            Z a=x.l-z.h,b=z.l-x.h;
            l+=sq(max(Z(0),max(a,b)));h+=sq(-min(a,b));
        }
        y.l+=root(l); y.h+=root(h)+1;
    }
    return y;
}
void check(Z q,int sign){
    I t{q,q},o{0,0},u{D,D},a=t.flip();
    Z m=root(2*q*D-D*D);I b{m,m+1},c{q+m,q+m+1};
    I x=third(t,c.flip()).flip(),j=third(t,x),y=half(j.flip());
    I r=b.flip(),z=half(r);
    I first=score({{{o,o},{t,o},{u,b},{u,c},{x,u},{o,j.flip()},{third(t,y),y}}});
    I second=score({{{o,o},{u,u},{o,r},{r,o},{u,a},{a,u},{z,third(t,z)}}});
    Z L=first.l-second.h,U=first.h-second.l;
    if((sign==1 ? L : -U)<=0 || L<-D || U>D)throw std::runtime_error("invalid comparison");
    std::cout<<"t * 1e17 = "<<(long long)q<<", score difference * 1e17 in ["
             <<(long long)L<<","<<(long long)U<<"]\n";
}
void run(){
    check(52835846058470000LL,1);
    check(52835846058472000LL,-1);
}

} // namespace cross7

namespace high7 {
using std::min;
using std::max;
using Z = std::int64_t;
constexpr Z D=300000000, R=D/1000, START=5284*D/10000, STOP=160769516;
constexpr Z CUT=159303016;
constexpr Z sq(Z x){return x*x;}
constexpr bool left_of_cut(Z t){return (__int128)sq(D)*(2*t*D-sq(D))<(__int128)sq(t)*sq(D-t);}
static_assert(left_of_cut(CUT) && !left_of_cut(CUT+1));
static_assert(sq(4*D-STOP)<12*sq(D) && sq(4*D-STOP+1)>12*sq(D));
static_assert(D%3==0 && 2*sq(D/3)<sq(START));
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
using Boxes=std::array<Rect,7>;
using Pt=std::array<Z,2>;
struct Candidate {
    Boxes p;
    Z lower = 0;
};
Candidate candidate(Z t){
    // All coordinates enclose exact values at min(t/D, 4-2*sqrt(3)).
    Candidate c;
    Interval zero{0,0},one{D,D},a{D-t,D-t+(t==STOP)};
    Z r=D-root(2*t*D-D*D);
    Interval Rb{r-1,r+(t==STOP?5:0)};
    Interval x,y;
    if(t==STOP)x=y=a;
    else if(t<=CUT){
        x={(r-1)/2,(r+1)/2};
        y={root(4*sq(t)-sq(r))/2,root(4*sq(t)-sq(r-1))/2+1};
    } else {
        x=y=Interval{(r-1+root(max(Z(0),2*sq(t)-sq(r))))/2,
                     (r+root(2*sq(t)-sq(r-1)))/2+1};
    }
    c.p={{{zero,zero},{one,one},{zero,Rb},{Rb,zero},{one,a},{a,one},{x,y}}};
    for(int i=0;i<7;i++){
        for(auto u:c.p[i]){require(u.hi>=u.lo);c.lower-=6*u.width();}
        for(int j=0;j<i;j++)c.lower+=norm(c.p[i][0].lo-c.p[j][0].lo,c.p[i][1].lo-c.p[j][1].lo);
    }
    return c;
}
struct Range {
    Z l,h;
    Candidate left,right;
    Boxes centers;
    Range(Z low,Z high):l(low),h(high),left(candidate(l)),right(candidate(h)){
        require(START<=l && l<h && h<=STOP);
        for(int i=0;i<7;i++)for(int k=0;k<2;k++){
            auto a=left.p[i][k],b=right.p[i][k];
            centers[i][k]={min(a.lo,b.lo),max(a.hi,b.hi)};
        }
        // Only Q_x changes monotonicity, decreasing to r/2 at CUT.
        if(l<=CUT && h>CUT)
            centers[6][0].lo=min(centers[6][0].lo,(D-root(2*(CUT+1)*D-D*D)-1)/2);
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
void proveG(){
   constexpr Z E=D/1000;
   Interval zero{0,E},one{D-E,D},a{463*E,473*E},r{731*E,764*E},q{364*E,466*E};
   Boxes b={{{zero,zero},{one,one},{zero,r},{r,zero},{one,a},{a,one},{q,q}}};
   for(int i=0;i<7;i++)for(int k=0;k<2;k++){
       Z lo=0,hi=0;
       for(int j=0;j<7;j++)if(i!=j){
           Z x=b[i][k].lo-b[j][k].hi, X=b[i][k].hi-b[j][k].lo;
           Z y=b[i][1-k].lo-b[j][1-k].hi,Y=b[i][1-k].hi-b[j][1-k].lo;
           require(!(x<=0 && X>=0 && y<=0 && Y>=0));
           lo+=componentLower(x,y,Y);
           hi-=componentLower(-X,-Y,-y);
       }
       if(i==6)require(lo>-15*G/10 && hi<0);
       else if(i==0)require(hi<-35*G/10);
       else if(i==1)require(lo>35*G/10);
       else if((i==2&&k==0)||(i==3&&k==1))require(hi<-4*G);
       else if(i==2||i==3)require(lo>16*G/10 && hi<22*G/10);
       else if((i==4&&k==0)||(i==5&&k==1))require(lo>39*G/10);
       else require(lo>-8*G/10 && hi<0);
   }
}
// Lemma L. The feasibility contraction uses t >= l/D.
// A pass may stop early. This only keeps extra points.
bool spacing(Boxes& b,Z l) {
    for(int pass=0;pass<6;pass++){
        bool changed=false;
        for(int i=0;i<7;i++)for(int j=0;j<i;j++)for(int k=0;k<2;k++){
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
    Z penalty[7][2][2],total=0;
    Pt a[7];
    for(int i=0;i<7;i++)a[i]={b[i][0].anchor(),b[i][1].anchor()};
    for(int i=0;i<7;i++){
        Z l=2*b[i][0].lo-a[i][0],r=2*b[i][0].hi-a[i][0];
        Z u=2*b[i][1].lo-a[i][1],v=2*b[i][1].hi-a[i][1];
        Z lu=6,lv=6,ru=6,rv=6; // add one unit for each floored distance
        for(int j=0;j<7;j++)if(i!=j){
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
    for(int i=0;i<7;i++)for(int k=0;k<2;k++){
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

// When proving the spacing limit, only six sites (all except O) must match.
bool terminalSearch=false;
bool localized(const Boxes& b,const Range& rg){
    for(int g=0;g<8;g++){
        int mask=0;
        for(int i=0;i<7;i++){
            Interval x=b[i][g&1],y=b[i][1-(g&1)];
            if(g&2)x=x.flip();
            if(g&4)y=y.flip();
            int j=0;
            for(;j<7;j++){
                const auto &r=rg.centers[j];
                if(x.lo>=r[0].hi-R && x.hi<=r[0].lo+R &&
                   y.lo>=r[1].hi-R && y.hi<=r[1].lo+R) break;
            }
            if(j==7){if(terminalSearch) continue;break;}
            mask|=1<<j;
        }
        if(mask==127 || (terminalSearch && (mask&126)==126))return true;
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
        if(!terminalSearch && !objective(b,rg.right.lower,again)){++low;return;}
        if(!again)break;
    }
    if(localized(b,rg)){++nearby;return;}
    int index=-1,axis=-1; Z w=-1;
    for(int i=0;i<7;i++)for(int k=0;k<2;k++)if(b[i][k].width()>w){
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

void enumerate(const Range& rg,Boxes& b,int n,int start) {
    if(n==7) {++roots;visit(b,rg,0);return;}
    for(int k=start;k<=9-(7-n);k++){
        int x=k%3,y=k/3;
        b[n][0]={x*(D/3),(x+1)*(D/3)};
        b[n][1]={y*(D/3),(y+1)*(D/3)};
        enumerate(rg,b,n+1,k+1);
    }
}

void check(const Range& all, bool terminal) {
    terminalSearch=terminal;
    roots=nodes=nearby=impossible=low=splitT=splitP=0;
    deepest=0;
    Boxes boxes{};
    enumerate(all,boxes,0,0);
    require(nodes==roots+2*(splitT+splitP));
    require(impossible+low+nearby==roots+splitT+splitP);
    std::cout<<(terminal ? "E" : "L")<<": roots="<<roots<<" nodes="<<nodes<<" depth="<<deepest
             <<"\nspacing="<<impossible<<" score="<<low<<" localized="<<nearby
             <<"\nsplit parameter="<<splitT<<" split coordinate="<<splitP
             <<"\nPASS\n";
}

void run(){
    proveG();
    std::cout<<"G: pass"<<std::endl;
    check(Range(STOP-1,STOP),true);
    check(Range(START,STOP),false);
}

} // namespace high7

int main(){
    std::cout<<"[low7]"<<std::endl;
    low7::run();
    std::cout<<"[mid7]"<<std::endl;
    mid7::run();
    std::cout<<"[bridge7]"<<std::endl;
    bridge7::run();
    std::cout<<"[cross7]"<<std::endl;
    cross7::run();
    std::cout<<"[high7]"<<std::endl;
    high7::run();
    std::cout<<"ALL CHECKS PASSED"<<std::endl;
}
