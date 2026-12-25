#pragma once
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
namespace cover {
using std::min;
using std::max;
using Z = std::int64_t;
constexpr Z D=300000000, START=D/3;
constexpr Z sq(Z x) {return x*x;}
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
using Boxes=std::array<Rect,12>;
using Pt=std::array<Z,2>;

constexpr int N=12;
// All fixed point interval operations use scale F = D * 10^7.
using Wide=__int128_t;
const Z K=10000000, F=D*K;
Z flr(Wide x,Z den){
    require(den>0);
    Wide q=x>=0?x/den:-((den-1-x)/den);
    require(q>-(Wide(1)<<63)&&q<(Wide(1)<<63));
    return Z(q);
}
Z up(Wide x,Z den){return -flr(-x,den);}
Z largeRoot(Wide n) {
    if(n<=0)return 0;
    require(n<=Wide(F)*F*16);
    Z z=Z(std::sqrt(double(n)));
    require(z>=0&&z<=F*5);
    while(Wide(z)*z>n)--z;
    while(Wide(z+1)*(z+1)<=n)++z;
    require(Wide(z)*z<=n&&Wide(z+1)*(z+1)>n);
    return z;
}
struct Iv {
    Z a,b;
    Iv():a(0),b(0){}
    Iv(Z i){require(i>=-32&&i<=32);a=b=i*F;}
    Iv(Z x,Z y):a(x),b(y){require(x<=y&&x>=-32*F&&y<=32*F);}
    friend Iv operator+(Iv x,Iv y){return Iv(x.a+y.a,x.b+y.b);}
    friend Iv operator-(Iv x,Iv y){return Iv(x.a-y.b,x.b-y.a);}
    friend Iv operator*(Iv x,Iv y){
      if(x.a>=0&&y.a>=0)return Iv(flr(Wide(x.a)*y.a,F),up(Wide(x.b)*y.b,F));
      Wide p=Wide(x.a)*y.a,q=Wide(x.b)*y.b,r=Wide(x.a)*y.b,s=Wide(x.b)*y.a;
      return Iv(flr(min(min(p,q),min(r,s)),F),up(max(max(p,q),max(r,s)),F));
    }
    friend Iv operator/(Iv x,Iv y){
      require(y.a>0);
      return Iv(flr(Wide(x.a)*F, x.a>=0?y.b:y.a), up(Wide(x.b)*F,x.b>=0?y.a:y.b));
    }
    friend Iv sqrtNN(Iv x){return Iv(largeRoot(Wide(x.a)*F),largeRoot(Wide(x.b)*F)+1);}
    friend Iv sq(Iv x){return x*x;}
    Interval out()const{
        Interval w{max(Z(0),flr(a,K)),min(Z(D),up(b,K))};
        require(w.lo<=w.hi);
        return w;
    }
};
struct Candidate {
    Boxes centers;
    Z lower;
    void score() {
       lower=0;
       for(int i=0;i<N;i++)for(int j=0;j<i;j++){
          auto&r=centers[i];auto&s=centers[j];
          Z dx=max(max(s[0].lo-r[0].hi,r[0].lo-s[0].hi),Z(0));
          Z dy=max(max(s[1].lo-r[1].hi,r[1].lo-s[1].hi),Z(0));
          lower+=norm(dx,dy);
       }
    }
};

// The defining equation has one root on the indicated bracket, by
// the separate branch tests. sqrtNN clips negative interval endpoints
// when enclosing a radical known to be real on its true parameter domain.
Candidate tail(Z lo,Z hi,int k) {
    require(0<=k&&k<=4&&0<=lo&&lo<=hi&&hi<=D);
    Iv t(lo*K,hi*K),rt3=sqrtNN(Iv(3)),T=t*t;
    auto y=[&](Iv x){return sqrtNN(T-x*x);};
    auto b=[&](Iv x){return 1-2*x;};
    auto w=[&](Iv x){return b(y(x));};
    auto d=[&](Iv x){return y(w(x));};
    auto p=[&](Iv x){return (x+rt3*y(x))/2;};
    auto g=[&](Iv x){return 1-rt3*p(x);};
    auto q=[&](Iv x){return (b(x)-d(x))/2;};
    auto h=[&](Iv x){return (1-rt3*w(x))/2;};
    auto func=[&](Iv x) {
       if(k==0)return sq(b(x)-p(x))+sq(g(x))-T;
       if(k==1)return h(q(x))-x;
       if(k==3)return 1-4*x-d(x);
       require(k==4);return h(x)-x;
    };
    Iv x0,x1;
    if(k==2) x1=(2*rt3+5*sqrtNN(28*T-4))/28;
    else {
       Z lo0=F*19/100,hi0=F*(k==0?23:21)/100;
       if(k==1)lo0=F*18/100;
       require(func(Iv(lo0,lo0)).a>0 && func(Iv(hi0,hi0)).b<0);
       // Uniform brackets over every parameter. No endpoint monotonicity is needed.
       Z a=lo0,b0=hi0,c=lo0,e=hi0;
       while(b0-a>100){
          Z m=(b0+a)/2; Iv y0=func(Iv(m,m));
          if(y0.a>0)a=m;else b0=m;
          if(y0.b<0)e=min(e,m);else c=max(c,m);
       }
       while(e-c>100){
          Z m=(e+c)/2; if(func(Iv(m,m)).b<0)e=m;else c=m;
       }
       x1=Iv(a,e);
    }
    x0=(k==1||k==2)?q(x1):x1;
    using U=std::array<Iv,2>;
    auto gh=[&](Iv x)->U{return {p(x),g(x)};};
    auto gj=[&](Iv x)->U{return {d(x)+x,y(x)};};
    auto hj=[&](Iv x)->U{return {(d(x)+rt3*w(x))/2,(w(x)+rt3*d(x))/2};};
    auto H=[&](Iv v,Iv u)->U {
       Iv B=b(v),W=w(u),L=sqrtNN(T/(B*B+W*W)-Iv(1)/4);
       return {B/2+W*L,W/2+B*L};
    };
    U u0=k==0?gh(x1):k==4?hj(x1):gj(x1);
    U u1=k==0?gh(x0):k==2?H(x1,x0):k==3?gj(x0):hj(x0);
    Candidate A{};
    auto side=[&](int off,Iv x,U u,Iv v) {
       auto put=[&](int i,Iv X,Iv Y) {
          if(off){X=1-X;Y=1-Y;}
          A.centers[i+off]={X.out(),Y.out()};
       };
       put(0,d(v),0);put(1,b(x),0);put(2,u[0],u[1]);put(3,1,0);put(4,1,2*y(x));put(5,1-x,y(x));
    };
    side(0,x0,u0,x1);side(6,x1,u1,x0);
    A.score();
    return A;
}

Boxes enclose(int k,Z l,Z h) {return tail(l,h,k).centers;}
using CenterPoint=std::array<Iv,2>;
CenterPoint circleIntersection(CenterPoint p,CenterPoint q,Iv t) {
    Iv x=q[0]-p[0],y=q[1]-p[1];
    Iv z=sqrtNN(t*t/(x*x+y*y)-Iv(1)/4);
    return {(p[0]+q[0])/2-y*z,(p[1]+q[1])/2+x*z};
}
// k=9 is III/VII, 10 is IV and 11 is V. k>=16 is a side word.
Boxes explicitBox(int k,Z l,Z h){
    require(0<=l&&l<=h&&h<=D);
    Iv t(l*K,h*K);
    std::array<CenterPoint,12> x{};
    if(k>=16){
        Iv u=(1-t)/2,z=sqrtNN(t*t-u*u);
        for(int i=0;i<4;i++){
            x[3*i]={0,0};x[3*i+1]={u,z};x[3*i+2]={1-t,0};
            for(int j=3*i;j<3*i+3;j++){
                auto&v=x[j];if(j%3 && ((k>>i)&1))v[0]=1-v[0];
                for(int a=0;a<i;a++)v={1-v[1],v[0]};
            }
        }
    }else{
        require(k==9||k==10||k==11);
        auto phi=[&](Iv v){return sqrtNN(4*t*t-sq(1-v));};
        Iv s=phi(t),q=k==9?t:phi(s),r=phi(q);
        x[0]={0,0};x[1]={(1-t)/2,s/2};x[2]={1-t,0};x[3]={1,0};x[5]={1,1-r};
        x[6]={1,1};x[7]={(1+q)/2,1-r/2};x[8]={q,1};x[9]={0,1};x[11]={0,s};
        x[4]=circleIntersection(x[k==11?1:2],x[5],t);
        x[10]=k==9?circleIntersection(x[8],x[11],t):CenterPoint{q/2,(1+s)/2};
    }
    Boxes result;
    for(int j=0;j<12;j++)for(int m=0;m<2;m++)result[j][m]=x[j][m].out();
    return result;
}
}
