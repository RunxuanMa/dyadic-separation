// Maximum sum of the 15 pairwise distances of six separated points in a unit square.
// Reproduce the integer lemmas of Sections 3-7, including both crossing tests.
// g++ -std=c++17 -O3 -DINTEGER_ROOT -DNO_SYMMETRY six.cpp -o six && ./six
// Default builds use a sqrt approximation followed by checked integer corrections
// and reduce the 84 starting cell patterns by symmetry in Section 3.
// A failed bound or incomplete covering raises an exception in all build modes.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>

// Section 3
namespace l6 {
using std::min;
using std::max;
using Z = std::int64_t;
constexpr Z D = 300000000, R = D/200, START = 0, STOP = D*226/1000;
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
using Boxes=std::array<Rect,6>;
using Pt=std::array<Z,2>;
struct Candidate {
    std::array<Pt,6> p;
    Z lower;
};
Candidate candidate(Z z) {
    // z is the inward offset, so coordinates are exact scaled integers.
    Z H = D/2;
    Candidate c{};
    c.p={{{0,0},{D,0},{D,D},{0,D},{H,z},{H,D-z}}};
    c.lower=0;
    for(int i=0;i<6;++i) for(int j=0;j<i;++j)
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
        for(int i=0;i<6;i++) for(int k=0;k<2;k++){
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
        for(int i=0;i<6;i++)for(int j=0;j<i;j++)for(int k=0;k<2;k++){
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
    Z penalty[6][2][2],total=0;
    Pt a[6];
    for(int i=0;i<6;i++)a[i]={b[i][0].anchor(),b[i][1].anchor()};
    for(int i=0;i<6;i++){
        Z l=2*b[i][0].lo-a[i][0],r=2*b[i][0].hi-a[i][0];
        Z u=2*b[i][1].lo-a[i][1],v=2*b[i][1].hi-a[i][1];
        Z lu=5,lv=5,ru=5,rv=5; // add one unit for each floored distance
        for(int j=0;j<6;j++)if(i!=j){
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
    for(int i=0;i<6;i++)for(int k=0;k<2;k++){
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
        for(int i=0;i<6;i++){
            Interval x=b[i][g&1],y=b[i][1-(g&1)];
            if(g&2)x=x.flip();
            if(g&4)y=y.flip();
            int j=0;
            for(;j<6;j++){
                const auto &r=rg.centers[j];
                if(x.lo>=r[0].hi-R && x.hi<=r[0].lo+R &&
                   y.lo>=r[1].hi-R && y.hi<=r[1].lo+R) break;
            }
            if(j==6)break;
            mask|=1<<j;
        }
        if(mask==63)return true; // all 6 different labels were used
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
    for(int i=0;i<6;i++)for(int k=0;k<2;k++)if(b[i][k].width()>w){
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
    for (int h1=0;h1<9;h1++) for(int h2=0;h2<h1;h2++) for(int h3=0;h3<h2;h3++){
#ifndef NO_SYMMETRY
        // Keep the lexicographically first triple of holes in each orbit.
        bool skip=false;
        for(int g=1;g<8;g++){
            auto image=[g](int k){
                int x=k%3,y=k/3;
                if(g&1)std::swap(x,y);
                if(g&2)x=2-x;
                if(g&4)y=2-y;
                return x+3*y;
            };
            std::array<int,3> w{image(h1),image(h2),image(h3)};
            std::sort(w.begin(),w.end());
            if(w[2]*81+w[1]*9+w[0]<h1*81+h2*9+h3)skip=true;
        }
        if(skip)continue;
#endif
        int n=0;
        for(int k=0;k<9;k++) if(k!=h1 && k!=h2 && k!=h3){
            int x=k%3,y=k/3;
            boxes[n][0]={x*(D/3),(x+1)*(D/3)};
            boxes[n][1]={y*(D/3),(y+1)*(D/3)};
            n++;
        }
        require(n==6);
        ++roots;visit(boxes,all,0);
    }
    require(nodes==roots+2*(splitT+splitP));
    require(impossible+low+nearby==roots+splitT+splitP);
    std::cout<<"L: roots="<<roots<<" nodes="<<nodes<<" depth="<<deepest
             <<"\nspacing="<<impossible<<" score="<<low<<" localized="<<nearby
             <<"\nsplit parameter="<<splitT<<" split coordinate="<<splitP
             <<"\nPASS\n";
}
}

// Section 4
namespace m6 {
using std::min;
using std::max;
using Z = std::int64_t;

constexpr Z D=300000000, START=164575131, STOP=175735932,
            BOTH=174600000, LAST=174660000, CUT=174567050;
constexpr Z sq(Z x){return x*x;}
static_assert(sq(3*START+D)<7*sq(D) && sq(3*START+D+3)>7*sq(D));
static_assert(sq(2*D-STOP)<2*sq(D) && sq(2*D-STOP+1)>2*sq(D));
static_assert(D%6000==0 && BOTH*1000==582*D && LAST*10000==5822*D);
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

using Boxes=std::array<Rect,6>;
using Pt=std::array<Z,2>;
Interval scalar(Z z){return {z,z};}

void proveCut(){
    Z b=root(2*CUT*D-sq(D));
    require(4*sq(CUT)<sq(D)+sq(D-b-1));
    b=root(2*(CUT+1)*D-sq(D));
    require(4*sq(CUT+1)>sq(D)+sq(D-b));
}
// Only the domain of the chosen model is needed in each interval.
// Model 0 = first two branches combined. Model 1 = last branch.
Boxes model(Z l,Z h,bool alt){
    Interval t{l,h},b{root(2*l*D-sq(D)),root(2*h*D-sq(D))+1},U=scalar(D),O=scalar(0);
    Interval L=b.flip();
    if(alt)return {{{O,O},{t,O},{U,b},{U,U},{t.flip(),U},{O,L}}};
    Interval x=scalar(D/2),y{D-root(sq(h)-sq(D/2))-1,D-root(sq(l)-sq(D/2))};
    if(h>CUT){
        auto num=[](Z t,Z L){return root(max(Z(0),4*sq(t)-sq(D)-sq(L)));};
        Z rl=(D*num(l,L.hi))/(2*(norm(D,L.hi)+1)),
          rh=(D*(num(h,L.lo)+1))/(2*norm(D,L.lo))+1;
        Interval X{D/2-L.hi*rh/D-1,D/2-L.lo*rl/D};
        Interval Y{(D+b.lo)/2-rh,(D+b.hi+1)/2-rl};
        if(l>CUT){x=X;y=Y;}
        else{x.lo=min(x.lo,X.lo);x.hi=max(x.hi,X.hi);y.lo=min(y.lo,Y.lo);y.hi=max(y.hi,Y.hi);}
    }
    return {{{O,O},{t,O},{U,b},{U,U},{O,U},{x,y}}};
}
Z bound(const Boxes& p){
    Z s=0;
    for(int i=0;i<6;i++)for(int j=0;j<i;j++){
        Z d[2];
        for(int k=0;k<2;k++)d[k]=max(Z(0),max(p[i][k].lo-p[j][k].hi,p[j][k].lo-p[i][k].hi));
        s+=norm(d[0],d[1]);
    }
    return s;
}

Z score(Z t){
    Z s=0;
    if(t<=LAST) s=bound(model(t,t,false));
    if(t>=BOTH) s=max(s,bound(model(t-(t==STOP),t,true)));
    return s;
}
struct Range{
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
   for(bool alt:{false,true}){
      Interval o=alt?I(0,25):I(0,5), u=o.flip();
      Interval p=alt?I(557,611):I(543,588), v=alt?I(379,440):I(306,411);
      Boxes b={{{o,o},{p,o},{u,v},{u,u},{o,u},{I(482,505),I(676,780)}}};
      if(alt){b[4]={p.flip(),u};b[5]={o,v.flip()};}
      const Z l1[]={-35,-32,0,-40,30,-15,28,28,-35,27,-65,11};
      const Z u1[]={-27,-27,6,-30,40,-8,35,35,-27,33,0,18};
      const Z l2[]={-35,-35,5,-38,30,-12,28,28,-12,30,-38,5};
      const Z u2[]={-28,-28,12,-30,38,-5,35,35,-5,38,-30,12};
      for(int i=0;i<6;i++)for(int k=0;k<2;k++){
         Z lo=0,hi=0;
         for(int j=0;j<6;j++)if(i!=j){
             Z x=b[i][k].lo-b[j][k].hi, X=b[i][k].hi-b[j][k].lo;
             Z y=b[i][1-k].lo-b[j][1-k].hi,Y=b[i][1-k].hi-b[j][1-k].lo;
             require(!(x<=0 && X>=0 && y<=0 && Y>=0));
             lo+=componentLower(x,y,Y);
             hi-=componentLower(-X,-Y,-y);
         }
         int j=2*i+k;
         Z lower=alt?l2[j]*G/10:(j==10?-65*G/100:l1[j]*G/10);
         Z upper=alt?u2[j]*G/10:u1[j]*G/10;
         require(lo>lower && hi<upper);
      }
   }
}
// Lemma L. The feasibility contraction uses t*t >= minsep2/(D*D).
// A pass may stop early. This only keeps extra points.
bool spacing(Boxes& b,Z minsep2) {
    for(int pass=0;pass<6;pass++){
        bool changed=false;
        for(int i=0;i<6;i++)for(int j=0;j<i;j++)for(int k=0;k<2;k++){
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
    Z penalty[6][2][2],total=0;
    Pt a[6];
    for(int i=0;i<6;i++)a[i]={b[i][0].anchor(),b[i][1].anchor()};
    for(int i=0;i<6;i++){
        Z l=2*b[i][0].lo-a[i][0],r=2*b[i][0].hi-a[i][0];
        Z u=2*b[i][1].lo-a[i][1],v=2*b[i][1].hi-a[i][1];
        Z lu=5,lv=5,ru=5,rv=5; // add one unit for each floored distance
        for(int j=0;j<6;j++)if(i!=j){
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
    for(int i=0;i<6;i++)for(int k=0;k<2;k++){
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

bool localized(const Boxes& b,const Boxes& ref,Z R){
    for(int g=0;g<8;g++){
        int mask=0;
        for(int i=0;i<6;i++){
            Interval x=b[i][g&1],y=b[i][1-(g&1)];
            if(g&2)x=x.flip();
            if(g&4)y=y.flip();
            int j=0;
            for(;j<6;j++){
                const auto &r=ref[j];
                if(x.lo>=r[0].hi-R && x.hi<=r[0].lo+R &&
                   y.lo>=r[1].hi-R && y.hi<=r[1].lo+R) break;
            }
            if(j==6)break;
            mask|=1<<j;
        }
        if(mask==63)return true; // all 6 different labels were used
    }
    return false;
}

Z roots=0,nodes=0,nearby=0,impossible=0,low=0,splitT=0,splitP=0,bad=0;
int deepest=0;
const Interval zero=scalar(0),one=scalar(D),half=scalar(D/2),hh={D*2257/10000,D*2258/10000};
const Boxes old={{{zero,zero},{zero,one},{one,zero},{one,one},{half,hh},{half,hh.flip()}}};
void visit(Boxes b,const Range& rg,int depth){
    require(depth<=450);
    ++nodes;deepest=max(deepest,depth);
    for(int pass=0;pass<5;pass++){
        if(!spacing(b,rg.minsep2)){++impossible;return;}
        bool again=false;
        if(!objective(b,rg.right,again)){++low;return;}
        if(!again)break;
    }
    if(localized(b,old,D/5)){++bad;return;}
    if((rg.h<=LAST && localized(b,rg.main,D/200)) || (rg.l>=BOTH && localized(b,rg.alt,D/40))){++nearby;return;}
    int index=-1,axis=-1; Z w=-1;
    for(int i=0;i<6;i++)for(int k=0;k<2;k++)if(b[i][k].width()>w){
        w=b[i][k].width();index=i;axis=k;
    }
    if(rg.h-rg.l>1 && (w<=100 || rg.left-rg.right>=w/3)){
        ++splitT;
        Z m=rg.l<BOTH && rg.h>BOTH ? BOTH : (rg.l<LAST && rg.h>LAST?LAST:(rg.l+rg.h)/2);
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

namespace cross {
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
using Points=std::array<std::array<I,2>,6>;
I score(const Points &p){
    I y{0,0};
    for(int i=0;i<6;i++)for(int j=0;j<i;j++){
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
    Z m=root(2*q*D-D*D);I b{m,m+1},c=b.flip();
    auto num=[](Z t,Z L){return root(4*sq(t)-sq(D)-sq(L));};
    Z rl=(D*num(q,c.h))/(2*(root(sq(D)+sq(c.h))+1)),
      rh=(D*(num(q,c.l)+1))/(2*root(sq(D)+sq(c.l)))+1;
    I x{D/2-c.h*rh/D-1,D/2-c.l*rl/D};
    I y{(D+b.l)/2-rh,(D+b.h+1)/2-rl};
    I first=score({{{o,o},{t,o},{u,b},{u,u},{o,u},{x,y}}});
    I second=score({{{o,o},{t,o},{u,b},{u,u},{a,u},{o,c}}});
    Z L=first.l-second.h,U=first.h-second.l;
    if((sign==1 ? L : -U)<=0 || L<-D || U>D)throw std::runtime_error("invalid comparison");
    std::cout<<"t * 1e17 = "<<(long long)q<<", M6 score difference * 1e17 in ["
             <<(long long)L<<","<<(long long)U<<"]\n";
}
void run(){check(58212344885573000LL,1);check(58212344885575000LL,-1);}
}
void run(){
    proveCut(); proveG(); cross::run();
    Range all(START,STOP);
    Boxes boxes{};
    for(int h1=0;h1<9;++h1)for(int h2=0;h2<h1;h2++)for(int h3=0;h3<h2;h3++){
        int n=0;
        for(int k=0;k<9;k++)if(k!=h1 && k!=h2 && k!=h3){
            int x=k%3,y=k/3;
            boxes[n][0]={x*(D/3),(x+1)*(D/3)};
            boxes[n][1]={y*(D/3),(y+1)*(D/3)};
            n++;
        }
        require(n==6);
        ++roots;visit(boxes,all,0);
    }
    require(nodes==roots+2*(splitT+splitP));
    require(impossible+low+nearby+bad==roots+splitT+splitP);
    std::cout<<"M6: roots="<<roots<<" nodes="<<nodes<<" depth="<<deepest
             <<" spacing="<<impossible<<" score="<<low<<" localized="<<nearby<<" excluded="<<bad
             <<" split parameter="<<splitT<<" split coordinate="<<splitP
             <<" PASS\n";
}
}

// Section 5
namespace r6 {
using std::min;
using std::max;
using Z = std::int64_t;
constexpr Z D = 300000000, R = D/1000, START = 175735931, STOP = 178529357, ALT=175800000;
constexpr Z sq(Z x) { return x*x; }
static_assert(sq(2*D-START)>2*sq(D) && sq(2*D-START-1)<2*sq(D));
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
using Boxes=std::array<Rect,6>;
using Pt=std::array<Z,2>;
// All coordinates are real intervals scaled by D. Use outward rounding.
Interval scalar(Z z){return {z,z};}
Interval radical(Z x,Z y){require(x<=y);return {root(max(Z(0),x)),root(max(Z(0),y))+1};}
Interval third(Interval t,Interval x){return radical(sq(t.lo)-sq(x.hi),sq(t.hi)-sq(x.lo));}
Boxes model(Z l,Z h,bool alt){
    Interval t{l,h},b=radical(2*l*D-sq(D),2*h*D-sq(D)),U=scalar(D),O=scalar(0);
    Interval L=b.flip(), c=third(t,L).flip();
    // r^2=(3t^2-1)/(4(1+t^2)). Guard division with 128-bit products.
    auto rr=[](Z z){return Z(__int128(3*sq(z)-sq(D))*sq(D)/(4*(sq(D)+sq(z))));};
    Interval r=radical(rr(l),rr(h)+1);
    Interval x{l/2+r.lo,(h+1)/2+r.hi},y{D/2-(h*r.hi+D-1)/D,D/2-l*r.lo/D};
    if(alt)std::swap(x,y);
    return {{{O,O},{O,U},{t,U},{U,L},{c,O},{x,y}}};
}
Boxes forbidden(){
    Interval a{START,START+1},b=a.flip(),U=scalar(D),O=scalar(0);
    return {{{O,O},{a,O},{U,b},{U,U},{b,U},{O,a}}};
}
Z bound(const Boxes& p){
    Z s=0;
    for(int i=0;i<6;i++)for(int j=0;j<i;j++){
        Z d[2];
        for(int k=0;k<2;k++)d[k]=max(Z(0),max(p[i][k].lo-p[j][k].hi,p[j][k].lo-p[i][k].hi));
        s+=norm(d[0],d[1]);
    }
    return s;
}
Z score(Z t){return bound(model(t,t,false));}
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

void proveG() {
  constexpr Z P=D/10000, K=12*P;
  for(int alt=0;alt<=1;alt++){
    Z stop=alt?ALT:STOP;
    for(Z l=START;l<stop;l+=P){
      Z h=min(l+P,stop);
      Boxes b=model(l,h,alt);
      // Comparison of Q with its ideal value uses fixed ideal peripheral points.
      for(auto &p:b)for(auto &r:p) r={max(Z(0),r.lo-K),min(D,r.hi+K)};
      // A and B tangential deviations after reflection: at most 0.0011.
      // After reflection 0 <= j < 0.002 and 0 <= w <= 0.001. The upper bound for C_x must include 1.
      b[4][0].hi=min(D,b[4][0].hi+10*P);
      Z L[12]={-40,-40,-40,28,0,30,30,0,21,-40,-11,-7};
      Z U[12]={-27,-27,-29,32,11,40,40,10,31,-28,-6,-4};
      if(alt){std::swap(L[10],L[11]);std::swap(U[10],U[11]);}
      // stronger bounds to compare the two Q derivatives
      for(int i=0;i<6;i++)for(int k=0;k<2;k++){
        Z lo=0,hi=0;
        for(int j=0;j<6;j++)if(i!=j){
           Z x=b[i][k].lo-b[j][k].hi, X=b[i][k].hi-b[j][k].lo;
           Z y=b[i][1-k].lo-b[j][1-k].hi,Y=b[i][1-k].hi-b[j][1-k].lo;
           require(!(x<=0 && X>=0 && y<=0 && Y>=0));
           lo+=componentLower(x,y,Y);
           hi-=componentLower(-X,-Y,-y);
        }
        if(!(lo>L[2*i+k]*G/10 && hi<U[2*i+k]*G/10))std::cerr<<"G "<<alt<<" "<<l<<" "<<i<<" "<<k<<" "<<lo<<" "<<hi<<"\n";
        require(lo>L[2*i+k]*G/10 && hi<U[2*i+k]*G/10);
        if(i==5 && k==alt)require(hi<-67*G/100);
        if(i==5 && k!=alt)require(lo>-65*G/100);
      }
      if(!alt) {
         auto p=model(l,h,false);
         require(2*__int128(p[5][0].lo)*p[4][0].lo*D>__int128(sq(h))*(D+p[4][0].lo));
      }
    }
  }
}
// Lemma L. The feasibility contraction uses t*t >= minsep2/(D*D).
// A pass may stop early. This only keeps extra points.
bool spacing(Boxes& b,Z minsep2) {
    for(int pass=0;pass<6;pass++){
        bool changed=false;
        for(int i=0;i<6;i++)for(int j=0;j<i;j++)for(int k=0;k<2;k++){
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
    Z penalty[6][2][2],total=0;
    Pt a[6];
    for(int i=0;i<6;i++)a[i]={b[i][0].anchor(),b[i][1].anchor()};
    for(int i=0;i<6;i++){
        Z l=2*b[i][0].lo-a[i][0],r=2*b[i][0].hi-a[i][0];
        Z u=2*b[i][1].lo-a[i][1],v=2*b[i][1].hi-a[i][1];
        Z lu=5,lv=5,ru=5,rv=5; // add one unit for each floored distance
        for(int j=0;j<6;j++)if(i!=j){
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
    for(int i=0;i<6;i++)for(int k=0;k<2;k++){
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

bool localized(const Boxes& b,const Boxes& ref,Z radius=R){
    for(int g=0;g<8;g++){
        int mask=0;
        for(int i=0;i<6;i++){
            Interval x=b[i][g&1],y=b[i][1-(g&1)];
            if(g&2)x=x.flip();
            if(g&4)y=y.flip();
            int j=0;
            for(;j<6;j++){
                const auto &r=ref[j];
                if(x.lo>=r[0].hi-radius && x.hi<=r[0].lo+radius &&
                   y.lo>=r[1].hi-radius && y.hi<=r[1].lo+radius) break;
            }
            if(j==6)break;
            mask|=1<<j;
        }
        if(mask==63)return true; // all 6 different labels were used
    }
    return false;
}
Z roots=0,nodes=0,nearby=0,exc=0,impossible=0,low=0,splitT=0,splitP=0;
int deepest=0;
void visit(Boxes b,const Range& rg,int depth) {
    require(depth<=450);
    ++nodes;deepest=max(deepest,depth);
    for(int pass=0;pass<5;pass++){
        if(!spacing(b,rg.minsep2)){++impossible;return;}
        bool again=false;
        // Monotonicity of the extended score gives a lower bound at the right endpoint.
        if(!objective(b,rg.right,again)){++low;return;}
        if(!again)break;
    }
    if(localized(b,forbidden(),D/100)){++exc;return;}
    if(localized(b,rg.main) || (rg.h<=ALT && localized(b,rg.alt))){++nearby;return;}
    int index=-1,axis=-1; Z w=-1;
    for(int i=0;i<6;i++)for(int k=0;k<2;k++)if(b[i][k].width()>w){
        w=b[i][k].width(); index=i;axis=k;
    }
    // This test is just a choice of coordinate to split. Neither child is omitted.
    if(rg.h-rg.l>1 && (w<=100 || rg.left-rg.right>=w/3)){
        ++splitT;
        Z m=rg.l<ALT && rg.h>ALT ? ALT : (rg.l+rg.h)/2;
        visit(b,Range(rg.l,m),depth+1);visit(b,Range(m,rg.h),depth+1);
    } else {
        ++splitP;
        if(w<2){
          std::cerr<<rg.l<<" "<<rg.h<<" "<<rg.right<<"\n";
          for(auto p:b)std::cerr<<p[0].lo<<" "<<p[1].lo<<"\n";
        }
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
    for(int mask=0;mask<512;mask++){
        int n=0; for(int k=0;k<9;k++)n+=mask>>k&1;
        if(n!=6)continue;
        n=0;
        for(int k=0;k<9;k++) if(mask>>k&1){
            int x=k%3,y=k/3;
            boxes[n][0]={x*(D/3),(x+1)*(D/3)};
            boxes[n][1]={y*(D/3),(y+1)*(D/3)};
            n++;
        }
        require(n==6);
        ++roots;visit(boxes,all,0);
    }
    require(nodes==roots+2*(splitT+splitP));
    require(impossible+low+nearby+exc==roots+splitT+splitP);
    std::cout<<"R6: roots="<<roots<<" nodes="<<nodes<<" depth="<<deepest
             <<"\nspacing="<<impossible<<" score="<<low<<" localized="<<nearby<<" excluded="<<exc
             <<"\nsplit parameter="<<splitT<<" split coordinate="<<splitP
             <<"\nPASS\n";
}
} // namespace r6

// Section 6
namespace u6 {
using std::min;
using std::max;
using Z = std::int64_t;
constexpr Z D=300000000, E=D/1000, STOP=180277564;
constexpr Z sq(Z x){return x*x;}
static_assert(36*sq(STOP)>13*sq(D) && 36*sq(STOP-1)<13*sq(D));
static_assert(D%3==0 && 2*sq(D/3)<sq(595*E));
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
using Boxes=std::array<Rect,6>;
using Pt=std::array<Z,2>;

constexpr Interval small{0,20*E},big{980*E,D},edge{270*E,365*E};
constexpr Boxes Final={{{big,small},{big,big},{edge,small},{edge,big},
                       {small,{470*E,530*E}},{Interval{650*E,680*E},{490*E,510*E}}}};
constexpr Boxes Bridge={{{small,small},{small,{940*E,D}},
                        {Interval{585*E,605*E},{990*E,D}},{Interval{990*E,D},{554*E,575*E}},
                        {Interval{800*E,820*E},{0,10*E}},{Interval{395*E,415*E},{426*E,446*E}}}};
// Lower bound using the feasible final construction at min(t/D,sqrt(13)/6)
Z lower(Z t) {
    Z h=t==STOP?D/3:root(sq(t)-sq(D/2));
    Z v=D-2*h,c=t==STOP?D/2:root(sq(t)-sq(v)),w=t==STOP?D/3:root(sq(t)-sq(D-c));
    // h,v,c,w errors in units of 1/D: <=1,2,3,7.
    Pt p[6]={{D,0},{D,D},{v,0},{w,D},{0,c},{D-h,D/2}};
    Z L=-5*(1+2+3+7);
    for(int i=0;i<6;i++)for(int j=0;j<i;j++)
        L+=norm(p[i][0]-p[j][0],p[i][1]-p[j][1]);
    return L;
}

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
   for(auto b:{Bridge,Final})for(int i=0;i<6;i++)for(int k=0;k<2;k++){
       Z lo=0,hi=0;
       for(int j=0;j<6;j++)if(i!=j){
           Z x=b[i][k].lo-b[j][k].hi, X=b[i][k].hi-b[j][k].lo;
           Z y=b[i][1-k].lo-b[j][1-k].hi,Y=b[i][1-k].hi-b[j][1-k].lo;
           require(!(x<=0 && X>=0 && y<=0 && Y>=0));
           lo+=componentLower(x,y,Y);
           hi-=componentLower(-X,-Y,-y);
       }
       if(b[0][0].lo==0){
           if(i==0 || (i==1&&k==0) || (i==4&&k==1) || (i==5&&k==0))require(hi<0);
           else if(i==1)require(lo>27*G/10);
           else if(i==2 || (i==3&&k==0))require(lo>0);
           else if(i==3)require(lo>0 && hi<7*G/10);
           else if(i==4)require(lo>0 && hi<24*G/10);
           else require(lo>-7*G/10 && hi<0);
       }else{
           if(i<=1)require((k==1&&i==0)? hi<0 : lo>0);
           else if(i<=3)require(!k?(lo>-2*G&&hi<0): (i==2?hi<0:lo>0));
           else if(i==4)require(!k?hi<0:(lo>-27*G/100 && hi<27*G/100));
           else require(!k?lo>77*G/100:(lo>-G/4 && hi<G/4));
       }
   }
}
// Lemma L. The feasibility contraction uses t >= l/D.
// A pass may stop early. This only keeps extra points.
bool spacing(Boxes& b,Z l) {
    for(int pass=0;pass<6;pass++){
        bool changed=false;
        for(int i=0;i<6;i++)for(int j=0;j<i;j++)for(int k=0;k<2;k++){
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
    Z u=15;
    for(int i=0;i<6;i++)for(int j=0;j<i;j++){
       auto gap=[&](int k){return max(b[i][k].hi-b[j][k].lo,b[j][k].hi-b[i][k].lo);};
       u+=norm(gap(0),gap(1));
    }
    return u>=lower;
}
bool localized(const Boxes& b,const Boxes& target){
    for(int g=0;g<8;g++){
        int mask=0;
        for(int i=0;i<6;i++){
            Interval x=b[i][g&1],y=b[i][1-(g&1)];
            if(g&2)x=x.flip();
            if(g&4)y=y.flip();
            int j=0;
            for(;j<6;j++){
                const auto &r=target[j];
                if(x.lo>=r[0].lo && x.hi<=r[0].hi &&
                   y.lo>=r[1].lo && y.hi<=r[1].hi) break;
            }
            if(j==6)break;
            mask|=1<<j;
        }
        if(mask==63)return true;
    }
    return false;
}
int mode;
Z roots=0,nodes=0,nearby=0,impossible=0,low=0,splitT=0,splitP=0;
int deepest=0;
void visit(Boxes b,Z l,Z h,Z L,int depth) {
    require(depth<=450);
    ++nodes;deepest=max(deepest,depth);
    if(!spacing(b,l)){++impossible;return;}
    if(mode!=2 && !objective(b,L)){++low;return;}
    if(localized(b,Final) || (mode==0 && localized(b,Bridge))){++nearby;return;}
    int index=-1,axis=-1; Z w=-1;
    for(int i=0;i<6;i++)for(int k=0;k<2;k++)if(b[i][k].width()>w){
        w=b[i][k].width(); index=i;axis=k;
    }
    // This test is just a choice of coordinate to split. Neither child is omitted.

    if(mode!=2 && h-l>1 && (w<=100 || 24*(h-l)>w)){
        ++splitT;
        Z m=(l+h)/2;
        visit(b,l,m,lower(m),depth+1);visit(b,m,h,L,depth+1);
    } else {
        ++splitP;
        require(w>=2);
        Boxes other=b;
        Z mid=b[index][axis].lo+w/2;
        b[index][axis].hi=other[index][axis].lo=mid;
        visit(b,l,h,L,depth+1);visit(other,l,h,L,depth+1);
    }
}
void enumerate(Z l,Z h,Z L,Boxes& b,int n,int start) {
    if(n==6) {++roots;visit(b,l,h,L,0);return;}
    for(int k=start;k<=9-(6-n);k++){
        int x=k%3,y=k/3;
        b[n][0]={x*(D/3),(x+1)*(D/3)};
        b[n][1]={y*(D/3),(y+1)*(D/3)};
        enumerate(l,h,L,b,n+1,k+1);
    }
}

void check(Z l,Z h,int m) {
    mode=m;
    roots=nodes=nearby=impossible=low=splitT=splitP=0;
    deepest=0;
    Boxes boxes{};
    enumerate(l,h,lower(h),boxes,0,0);
    require(nodes==roots+2*(splitT+splitP));
    require(impossible+low+nearby==roots+splitT+splitP);
    std::cout<<("u6-")<<mode<<": roots="<<roots<<" nodes="<<nodes<<" depth="<<deepest
             <<"\nspacing="<<impossible<<" score="<<low<<" localized="<<nearby
             <<"\nsplit parameter="<<splitT<<" split coordinate="<<splitP
             <<"\nPASS\n";
}


// A second, finer integer scale for isolating the crossing.
namespace crossing {
using W=__int128;
constexpr W H=1000000000000000000LL;
W floorroot(W n){
    require(n>=0 && n<=4*H*H);
    W l=0,r=2*H+1;
    while(r-l>1){
        W m=(l+r)/2;
        if(m*m>n)r=m;else l=m;
    }
    require(l*l<=n && n<(l+1)*(l+1)); return l;
}
struct I { W l,r; };
I plus(I a,I b){return {a.l+b.l,a.r+b.r};}
I minus(I a,I b){return {a.l-b.r,a.r-b.l};}
I twice(I a){return plus(a,a);}
I mag(I a){return {max(W(0),max(a.l,-a.r)),max(a.r,-a.l)};}
I length(I a,I b,bool subtract=false){
    a=mag(a); b=mag(b);
    require(a.r<=H && b.r<=H);
    W l=a.l*a.l+(subtract?-b.r*b.r:b.l*b.l);
    W r=a.r*a.r+(subtract?-b.l*b.l:b.r*b.r);
    return {floorroot(l),floorroot(r)+1};
}
using Point=std::array<I,2>;
I sum(const std::array<Point,6>& a){
    I u{0,0};
    for(int i=0;i<6;i++)for(int j=0;j<i;j++)
        u=plus(u,length(minus(a[i][0],a[j][0]),minus(a[i][1],a[j][1])));
    return u;
}
void at(W X,int side){
    I x{X,X},one{H,H},zero{0,0},half{H/2,H/2};
    W n=2*H*H-4*X*H+3*X*X;
    require(n>0);
    I y{n/(2*H),n/(2*H)+1},t=length(x,y);
    if(side==0){require(t.l>595210000000000000LL && t.r<595216000000000000LL);return;}
    require(t.l>595179839740737000LL && t.r<595179839740739000LL);
    I a=minus(one,x),p=length(t,a,true);
    I h=length(t,half,true),v=minus(one,twice(h)),c=length(t,v,true);
    I w=length(t,minus(one,c),true);
    I A=sum({{{zero,zero},{zero,minus(one,p)},{a,one},{one,minus(one,y)},{twice(x),zero},{x,y}}});
    I B=sum({{{one,zero},{one,one},{v,zero},{w,one},{zero,c},{minus(one,h),half}}});
    require(side<0?A.l>B.r:A.r<B.l);
}
void verify(){
    at(405669969432831000LL,-1);at(405669969432834000LL,1);
    at(406000000000000000LL,0);
}
} // namespace crossing

void run(){
    crossing::verify();
    proveG();
    std::cout<<"u6-crossing and G: pass"<<std::endl;
    check(STOP-1,STOP,2);
    check(595097*(D/1000000),595216*(D/1000000),0);
    check(595210*(D/1000000),STOP,1);
}
} // namespace u6

// Section 7. A separate cross-check. Nothing in the global proof assumes this list.
namespace hinow {
using namespace u6::crossing;
using u6::require;
constexpr W D=10000000000000000LL;
int binom(int n,int k){
    int x=1;
    for(int i=1;i<=k;i++)x=x*(n-i+1)/i;
    return x;
}
void transform(){
    // Coefficients in ascending powers of the disk radius, Hinow, Table 1.
    constexpr int inputs[6][7]={{-1,8,-8,-32,32},{1,-8,13},{1,-6,2},
           {2,-38,293,-1180,2632,-3104,1524},{1,-8,14},{-13,52,92}};
    constexpr int reduced[6][7]={{1,0,-4,0,1},{4,-8,1},{-2,2,3},
           {32,-112,132,-72,24,-8,1},{2,-4,1},{-13,0,36}};
    constexpr int deg[]={4,2,2,6,2,2},factor[]={-16,1,-2,4,2,4};
    for(int i=0;i<6;i++){
        int n=deg[i];
        for(int j=0;j<=n;j++){
            int sum=0;
            for(int k=0;k<=j;k++)sum+=inputs[i][k]*(1<<(n-k))*binom(n-k,j-k);
            require(sum==factor[i]*reduced[i][j]);
        }
    }
}
void sign4(W t,int sign){
    W f=D;
    for(int a:{-8,24,-72,132,-112,32}){
        require(-200*D<f && f<200*D);
        f=f*t/D+W(a)*D;
    }
    // Each truncation contributes less than 1, and 0 < t/D < 1.
    require(sign*f>6);
}
I half(I v){require(v.l>=0);return {v.l/2,(v.r+1)/2};}
I radical(I v){return {floorroot(v.l*H),floorroot(v.r*H)+1};}
void verify(){
    transform();
    I o{0,0},a{H,H},two=twice(a),m=half(a);
    I t1=radical(minus(two,radical(plus(two,a)))),t2=twice(minus(two,radical(plus(two,a))));
    sign4(5590036353240000LL,1);sign4(5590036353250000LL,-1);
    I t4{559003635324000000LL,559003635325000000LL};
    for(int i:{1,2,4}){
        I t=i==1?t1:(i==2?t2:t4),h=length(t,m,true);
        I best=sum({{{o,o},{o,a},{a,a},{a,o},{m,h},{m,minus(a,h)}}}),test{};
        if(i==1)test=sum({{{o,o},{o,a},{a,a},{a,o},{h,m},{m,minus(a,h)}}});
        if(i==2)test=sum({{{o,o},{o,t},{t,o},{t,t},{half(t),a},{a,half(t)}}});
        if(i==4){
            I b=radical(minus(twice(t),a)),L=minus(a,b);
            test=sum({{{o,o},{o,t},{t,o},{a,b},{a,a},
                       {minus(a,length(t,half(L),true)),half(plus(a,b))}}});
            best=sum({{{o,o},{t,o},{a,b},{a,a},{o,a},{m,minus(a,h)}}});
        }
        I gap=minus(best,test);
        W target=i==1?214412717:(i==2?2404935227:1077110705);
        require((target*2-1)*H<gap.l*2000000000 && gap.r*2000000000<(target*2+1)*H);
        std::cout<<"Hinow "<<i<<": gap x 1e18 in ["<<(long long)gap.l<<","<<(long long)gap.r<<"]\n";
    }
    std::cout<<"All six transformations and three strict score gaps passed.\n";
}
}
 
int main(){
    l6::run();
    m6::run();
    r6::run();
    u6::run();
    hinow::verify();
    std::cout<<"All six localization checks and both crossing tests passed.\n";
}
