// Interval certificate for the finite square capacity inequality.
// See papers/square/J120-capacity-zh.md. The geometric proof uses
// only the asserted inequalities. No solver or input data are needed.
// g++ -O3 -std=c++17 scripts/check_j120_capacity.cpp -o capacity && ./capacity
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <unordered_map>
#include <cstdio>
#include <cstdlib>
#ifdef NDEBUG
#error Keep assertions enabled
#endif
using namespace std;
using L=int64_t;
using W=__int128_t;
constexpr int B=40;
constexpr L U=L(1)<<B, cap=L(1)<<61;
static_assert((-3 >> 1)==-2);
struct I {
    L l,h;
    I(int a=0){assert(-1000000<a && a<1000000);l=h=L(a)*U;}
    I(L x,L y):l(x),h(y){assert(-cap<x && x<=y && y<cap);}
    L mag() const{return max(h,-l);}
    I mid() const{L a=(l+h)/2;return {a,a};}
    I rad() const{return {0,(h-l+1)/2};}
    double lo() const{return double(l)/U;}
    double hi() const{return double(h)/U;}
};
I operator+(I a,I b){return {a.l+b.l,a.h+b.h};}
I operator-(I a){return {-a.h,-a.l};}
I operator-(I a,I b){return {a.l-b.h,a.h-b.l};}
I product(W a,W b){
    W x=a>>B,y=-((-b)>>B);
    assert(x>-cap && y<cap);
    return {L(x),L(y)};
}
I operator*(I a,I b){
    if(a.l>=0){
        if(b.l>=0)return product(W(a.l)*b.l,W(a.h)*b.h);
        if(b.h<=0)return product(W(a.h)*b.l,W(a.l)*b.h);
        return product(W(a.h)*b.l,W(a.h)*b.h);
    }
    if(a.h<=0)return -((-a)*b);
    if(b.l>=0)return product(W(a.l)*b.h,W(a.h)*b.h);
    if(b.h<=0)return product(W(a.h)*b.l,W(a.l)*b.l);
    return product(min(W(a.l)*b.h,W(a.h)*b.l),max(W(a.l)*b.l,W(a.h)*b.h));
}
I inv(I a){
    assert(a.l>U/32);
    return {L((W(U)*U)/a.h),L((W(U)*U+a.l-1)/a.l)};
}
I operator/(I a,int b){
    assert(0<b && b<=1000000000);
    return {(a.l-(a.l<0?b-1:0))/b,(a.h+(a.h>0?b-1:0))/b};
}
I rat(int a,int b){
    assert(b>0);
    W x=W(a)*U;
    return {L((x-(a<0?b-1:0))/b),L((x+(a>0?b-1:0))/b)};
}
I absI(I a){return {max(L(0),max(a.l,-a.h)),a.mag()};}
I intersect(I a,I b){return {max(a.l,b.l),min(a.h,b.h)};}
I expand(I a,L h){return {a.l-h,a.h+h};}
I hull(I a,I b){return {min(a.l,b.l),max(a.h,b.h)};}
I digit(L a){return {L(W(a)*U/1000000000000000LL),L(W(a)*U/1000000000000000LL+2)};}
const I pi=digit(3141592653589793LL), s=digit(1732050807568877LL), is=inv(s);
struct Z { I x,y; };
Z operator*(Z a,Z b){return {a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x};}
Z operator*(Z a,I b){return {a.x*b,a.y*b};}
Z operator-(Z a,Z b){return {a.x-b.x,a.y-b.y};}

// sin and cos at midpoint by Taylor through 27, 26. Argument magnitude <= 3.2.
Z phase(I a){
    I t=a.mid();
    assert(t.mag()<=32*U/10);
    I r=-t*t,co=1,si=1;
    for(int j=26;j>=2;j-=2){
        co=1+r*co/((j-1)*j);
        si=1+r*si/(j*(j+1));
    }
    return {expand(co,1),expand(si*t,1)};
}
Z trig(I a){
    Z w=phase(a);
    return {expand(w.x,a.rad().h),expand(w.y,a.rad().h)};
}
struct Jet {I x,d,dd;};
Jet operator+(Jet a,Jet b){return {a.x+b.x,a.d+b.d,a.dd+b.dd};}
Jet operator-(Jet a,Jet b){return {a.x-b.x,a.d-b.d,a.dd-b.dd};}
Jet operator*(Jet a,Jet b){return {a.x*b.x,a.x*b.d+a.d*b.x,a.x*b.dd+2*a.d*b.d+a.dd*b.x};}
Jet operator*(I a,Jet b){return {a*b.x,a*b.d,a*b.dd};}

const I q=(1-is)/2,lam=1-q,cp=rat(1,25);
// beta = 2 / (side of square). Normalized midpoints are in [-1,1]^2.
const I betaLo=rat(39,200),betaHi=rat(23,100),bm=(betaLo+betaHi)/2;
const I betaFull=hull(betaLo,betaHi);
constexpr int nf=19;
using Rates=array<Jet,nf>;
using Poly=array<Z,nf>;
using J=Jet;
J zeroJ(I a){return {a,0,0};}
J operator+(J a,I b){return a+zeroJ(b);}
J operator-(J a,I b){return a-zeroJ(b);}
J operator-(J a){return {-a.x,-a.d,-a.dd};}
J operator/(J a,int b){return {a.x/b,a.d/b,a.dd/b};}
I pospart(I a){return {max(a.l,L(0)),max(a.h,L(0))};}
I atMostOne(I a){return {min(a.l,U),min(a.h,U)};}
I positive(I a){return {max(L(0),a.l),a.h};}
Z operator+(Z a,Z b){return {a.x+b.x,a.y+b.y};}
Z operator-(Z a){return {-a.x,-a.y};}
Z conj(Z a){return {a.x,-a.y};}
Z cc(I a){return {a,0};}
const int coef[12][5]={
        {-1875138,-507634,-207525,-80783},
        {2508439,687714},
        {-3602262,4387209,-1659040,1672110,-500892},
        {-4787438,6362038,-2150336,-30967,80589},
        {35887764,5655231,-213418,-7382500,1535492},
        {-5340435,-44820772,-1046626,4425353,756985},
        {-4602967,2852083,1363969,1828526,-1178372},
        {2027521,-3168709,1523968,-2970933,689531},
        {-3094755,5703783,-1943719,1423524,-2284050},
        {-619514,4024202,-5257717,3126448,-1081847},
        {15043996,-10668917,6876331,2892837,-1638168},
        {-397393,-4026850,4417521,22021,-303029},
};
// The integers in coef are in units of 1e-8. Row zero specifies B3..B6,
// row one C3,C5 and the rest multiply the length-dependent polynomials.
I coeff(int n,int j){return rat(coef[n][j],100000000);}
int freq(int j){return 2*j+1;}
I getB1(I beta){return -s*inv(1-beta/4)/36-3*coeff(0,0)-5*coeff(0,2);}
I getB2(I beta){return -s*inv(1-beta/4)/72-2*coeff(0,1)-3*coeff(0,3);}
using Base=array<I,nf>;
Base init(I beta){
    Base base{};
    for(int j=1;j<=6;j++){
        I b=j==1?getB1(beta):(j==2?getB2(beta):coeff(0,j-3));
        I a=j==1?q-coeff(1,0)-coeff(1,1):(j%2?coeff(1,(j-3)/2):I(0));
        base[3*j-1]=(b-a)/2;
        base[3*j]=(b+a)/2;
    }
    return base;
}
const Base all=init(betaFull),lo=init(betaLo),hi=init(betaHi);
// The values and the first two derivatives in the length variable.
Rates radial(I l,const Base &base=all){
    J r={l,1,0},u=r-1;
    J t=rat(13,5)*u-1;
    J T[5]={zeroJ(1),t};
    for(int j=2;j<=4;j++)T[j]=2*t*T[j-1]-T[j-2];
    Rates A;
    for(int k=0;k<nf;k++){
        A[k]=base[k]*r;
        if(k<10){
            J y=zeroJ(0);
            for(int j=0;j<=4;j++)y=y+coeff(k+2,j)*T[j];
            A[k]=A[k]+u*y;
        }
    }
    return A;
}
Poly powers(I t){
    Z a=phase(t),b=a*a;
    Poly v;
    for(int k=0;k<nf;k++){
        L h=t.rad().h*freq(k);
        v[k]={expand(a.x,h),expand(a.y,h)};
        a=a*b;
    }
    return v;
}
J jetHull(J a,J b){return {hull(a.x,b.x),hull(a.d,b.d),hull(a.dd,b.dd)};}
// chi(x)=psi(x)/x. Join the three polynomial pieces with their common
// values and first derivatives, enclose second derivatives one-sidedly.
J chi(J a){
    J t=2*a-1;
    J r=(a-rat(1,2))*(a-rat(1,2))*(a-s/2)*
           (zeroJ(2)-3*(2*t*t-1)+2*(4*t*t*t-3*t));
    J z=zeroJ(q);
    if(a.x.h>=U/2){
        if(a.x.l<=(s/2).h){
            J u=inv((s-1)/2)*(a-rat(1,2));
            u.x=intersect(u.x,I(0,U));
            J b=q*(zeroJ(1)-2*u*u*(zeroJ(3)-2*u));
            z=a.x.l<=U/2?jetHull(z,b):b;
            if(a.x.h>=(s/2).l)z=jetHull(z,zeroJ(-q));
        }else z=zeroJ(-q);
    }
    return z+r;
}
J psi(J a){return a*chi(a);}
long long wn=0;
void corners(I d){
    J a={d,1,0};
    I v=chi(a).x;
    if(v.l>-U/4)return;
    assert(d.h-d.l>1);
    L h=d.mid().l;
    corners(I(d.l,h));corners(I(h,d.h));
}
// Fixed left wall. x is the inward change in depth, y the increase
// in height. Test the two endpoints of the possible midpoint heights.
J cost(I l,I t,I p,I beta,const Base &base,int j,int k){
    // derivative k=0 length,1 angle,2 initial depth
    Z e=trig(t);
    J r={l,int(k==0),0},a={p,int(k==2),0};
    J x=r*J{e.x,k==1?-e.y:I(0),k==1?-e.x:I(0)};
    J y=r*J{e.y,k==1?e.x:I(0),k==1?-e.y:I(0)};
    x.x=positive(x.x);
    y.x=intersect(y.x,I(U/2,2*U));
    J b=a+x;
    b.x=intersect(b.x,I(0,U));
    J Y=j*(zeroJ(1)-beta*y/2);
    J val=lam*y-1+
         (2*is)*y*(a+b)-rat(1,100)*(r-1)-rat(1,500)*a;
    val=val+(Y-beta*y/2)*psi(a)-(Y+beta*y/2)*psi(b);
    Rates W=radial(l,base);
    Poly P=powers(t);
    J A=zeroJ(0),B=zeroJ(0);
    for(int i=0;i<nf;i++){
        J R=W[i];
        if(k!=0){R.d=R.dd=0;}
        I cs=P[i].x,sn=P[i].y,f=k==1?freq(i):0;
        A=A+R*J{sn,f*cs,-f*f*sn};
        B=B+(i%2?1:-1)*R*J{cs,-f*sn,-f*f*cs};
    }
    val=val-(zeroJ(1)-beta*(a+b)/2)*A+Y*B;
    if((l*l).h>2*U){
        I H=cp*pospart(l*l-2)*atMostOne(2*(a.x+b.x)*inv(y.x));
        val.x=val.x-H;
        // Sentinel. Never allow the derivative test on this branch.
        val.d=val.dd=I(-100*U,100*U);
    }
    return val;
}
bool wallCheck(I l,I t,I p){
    Z e=trig(t);
    if(l.l>(2*e.y).h)return true;
    I x=l*positive(e.x),y=l*e.y;
    if((p+x).l>U)return true;
    if((l*l*(2*p+x)*(2*p+x)).l>((4-l*l)*y*y).h)return true;
    const Base mid=init(bm);
    for(int j:{-1,1}){
        J v=cost(l,t,p,betaFull,all,j,0);
        if(v.x.l>0)continue;
        // At a fixed placement the residual times (1-beta/4) is
        // quadratic in beta. Test the three Bernstein coefficients.
        if(l.h-l.l<U/128){
            I vl=(1-betaLo/4)*cost(l,t,p,betaLo,lo,j,0).x;
            I vh=(1-betaHi/4)*cost(l,t,p,betaHi,hi,j,0).x;
            if(vl.l>0 && vh.l>0 && ((1-bm/4)*cost(l,t,p,bm,mid,j,0).x*4-vl-vh).l>0)continue;
        }
        // Monotone reduction to p=0, l=1 in boxes meeting equality.
        if(l.l==U && p.l==0 && (l*l).h<=2*U && v.d.l>0 && cost(l,t,p,betaFull,all,j,2).d.l>0){
            J w=cost(l,t,p,betaFull,all,j,1);
            if(t.l==(pi/6).l && w.d.l>0)continue;
            if(t.l<=(pi/3).l && t.h>=(pi/3).h && w.dd.l>0)continue;
            if(t.h==(pi/2).h && w.d.h<0)continue;
        }
        return false;
    }
    return true;
}
int wdepth=0;
void walls(I l,I t,I p,int level=0){
    wn++;wdepth=max(wdepth,level);
    if(l.h-l.l<=U/32 && t.h-t.l<=U/32 && wallCheck(l,t,p))return;
    L a=l.h-l.l,b=t.h-t.l,d=p.h-p.l;
    if(level>88||wn>100000000){
        fprintf(stderr,"unresolved wall %.11f %.11f %.11f breadth %.6g %.6g %.6g nodes %lld\n",l.lo(),t.lo(),p.lo(),l.hi()-l.lo(),t.hi()-t.lo(),p.hi()-p.lo(),wn);
        abort();
    }
    if(3*a>=4*b && 3*a>=d){
        L z=l.mid().l;walls(I(l.l,z),t,p,level+1);walls(I(z,l.h),t,p,level+1);
    }else if(4*b>=d){
        L z=t.mid().l;walls(l,I(t.l,z),p,level+1);walls(l,I(z,t.h),p,level+1);
    }else{
        L z=p.mid().l;walls(l,t,I(p.l,z),level+1);walls(l,t,I(z,p.h),level+1);
    }
}
void checkWall(){
    corners(I(0,U));
    walls(I(U,2*U),hull(pi/6,pi/3),I(0,U));
    walls(I(U,2*U),hull(pi/3,pi/2),I(0,U));
    printf("wall nodes %lld, depth %d\n",wn,wdepth);
}
// Triangle part. Parameters are dyadic u,v,w in [0,1].
// A <= B' <= C. D is the diameter of the circumcircle.
struct Shape {
    I angle[3],D,side[3],excess;
    Z sc[3];
    Shape(I u,I v,I w) {
        angle[0]=pi/6*(1+u);
        angle[1]=angle[0]+pi/4*(1-u)*v;
        angle[2]=pi-angle[0]-angle[1];
        for(int i=0;i<3;i++) sc[i]=trig(angle[i]);
        D=intersect(2-(2-inv(sc[0].y))*(1-w),{U,2*U});
        for(int i=0;i<3;i++)side[i]=intersect(D*sc[i].y,{U,2*U});
        excess=2*is*side[0]*side[1]*sc[2].y-1;
    }
};

constexpr int G=1<<18;
I scalar(int p){assert(0<=p && p<=G);return {p*(U/G),p*(U/G)};}
const I eta=rat(995,1000);
const I sqrt2up=rat(1415,1000);
struct Box {int p[3],h[3];};
I range(Box b,int i){return hull(scalar(b.p[i]),scalar(b.p[i]+b.h[i]));}
I norm1(Z v){return absI(v.x)+absI(v.y);}
I norm(Z v){
    L a=v.x.mag(),b=v.y.mag();
    return I(0,max(a,b)) + rat(415,1000)*I(0,min(a,b));
}
// Three independent interpolation directions. Treat the transfer
// between faces by a direct interval bound, without differentiating it.
struct Crit {
    // pure-second-derivative errors, endpoint shifts and wall-transfer term
    L err[3],move[3],transfer;
};
Crit errors(Box b,Shape &t){
    Crit result;
    I u=range(b,0),v=range(b,1),w=range(b,2);
    struct D2 { I a,b,c,d,e,f; };
    D2 H[3]{};
    I tr=0;
    for(int i=0;i<3;i++){
        Rates r=radial(t.side[i]);
        for(int j=0;j<nf;j++){
            I f=freq(j);
            H[i].a=H[i].a+absI(r[j].x);
            H[i].b=H[i].b+absI(r[j].d);
            H[i].c=H[i].c+f*absI(r[j].x);
            H[i].d=H[i].d+absI(r[j].dd);
            H[i].e=H[i].e+2*f*absI(r[j].d);
            H[i].f=H[i].f+f*f*absI(r[j].x);
        }
        tr=tr+cp*pospart(t.side[i]*t.side[i]-2)*atMostOne(2*t.sc[i].x);
    }
    result.transfer=tr.h;
    I A=pi/6,R=pi/4*(1-u);
    I dAng[3][3]={{A,A-pi/4*v,-2*A+pi/4*v},{0,R,-R},{0,0,0}};
    I g=inv(t.sc[0].y);
    I dD[3]={-(1-w)*g*g*t.sc[0].x*A,0,2-g};
    I ddD[3]={(1-w)*(2-t.sc[0].y*t.sc[0].y)*g*g*g*A*A,0,0};
    for(int k=0;k<3;k++){
        Jet area={2*is,0,0};
        I Q=0,B1=0,B2=0,mv=0,acc=0,shift=0;
        for(int i=0;i<3;i++){
            I r=dAng[k][i],q=absI(i==0?I(0):dAng[k][3-i]);
            Jet sn={t.sc[i].y,t.sc[i].x*r,-t.sc[i].y*r*r};
            Jet l=Jet{t.D,dD[k],ddD[k]}*sn;
            l.x=t.side[i];
            area=area*(i<2?l:sn);
            I z=absI(l.d),a=absI(l.dd);
            Q=Q+H[i].a;
            B1=B1+H[i].b*z+H[i].c*q;
            B2=B2+H[i].b*a+H[i].d*z*z+H[i].e*z*q+H[i].f*q*q;
            if(i<2){
                I speed=z+q*l.x;
                shift=I(0,max(shift.h,speed.h));
                mv=mv+speed;
                acc=acc+(a+2*q*z+q*q*l.x);
            }
        }
        I h=scalar(b.h[k]);
        I M=(sqrt2up+2*betaHi)*B2+betaHi*(mv*B1+acc*Q/2)+eta*absI(area.dd);
        result.err[k]=(M*h*h/8).h;
        result.move[k]=(shift*h).h;
    }
    return result;
}
constexpr int MAXN=512;
constexpr int nc=10;
using Wave=Z;
Wave rot[MAXN][nf],four[MAXN][nc];
void precompute(){
    for(int i=0;i<MAXN;i++){
        // e^(ik theta), theta = i*pi/(2 MAXN)
        for(int j=0;j<=37;j++){
            int k=(i*j+2*MAXN)%(4*MAXN)-2*MAXN;
            Z z=trig(pi*k/(2*MAXN));
            assert(z.x.rad().h<10000 && z.y.rad().h<10000);
            Wave t=z;
            if(j%2)rot[i][j/2]=t;
            if(j%4==0)four[i][j/4]=t;

        }
    }
}
// At fixed first site and orientation theta the total directed
// weight is a linear combination of odd modes and modes divisible by 4.
struct Fourier { Poly S; array<Z,nc> C; };
Fourier fourier(Shape &t, const Base &base){
    Z e=cc(t.side[0]),f=conj(t.sc[2])*t.side[1];
    Z centers[3]={e*rat(1,2),f*rat(1,2),(e+f)*rat(1,2)};
    I angle[3]={0,pi-t.angle[2],t.angle[1]-pi};
    Fourier out{};
    for(int i=0;i<3;i++){
        Poly a=powers(angle[i]);
        Rates h=radial(t.side[i],base);
        for(int j=0;j<nf;j++){
            Z v=a[j]*h[j].x;
            out.S[j]=out.S[j]+v;
            int k=(j+1)/2;
            out.C[k]=out.C[k]+v*(j%2?centers[i]:conj(centers[i]));
        }
    }
    return out;
}
struct Gap {L value,slope;}; // d*eta - upper on edge sum, and inflation cost
L mul(L a,L b){return L((W(a)*b)>>B);}
struct Sample {
    Wave S[nf],C[nc],e,f;
    L error;
    I M;
    Sample(Shape &t,Fourier F,Fourier H){
        I sec=0,Q=0;
        error=0;
        for(int j=0;j<nf+nc;j++){
            bool a=j<nf;
            Z x=a?F.S[j]:F.C[j-nf],y=a?H.S[j]:H.C[j-nf];
            Z z={hull(x.x,y.x),hull(x.y,y.y)};
            Wave w=z;
            if(a)S[j]=w;else C[j-nf]=w;
            I weight=a?sqrt2up:betaHi;
            I n=norm(z);
            Q=Q+weight*n;
            int r=a?freq(j):4*(j-nf);
            sec=sec+weight*n*(r*r);
        }
        M=sec;
        error=Q.h;
        e=cc(t.side[0]); f=conj(t.sc[2])*t.side[1];
    }
    I edgeMax(I x,I y) const {
        return I(max({L(0),x.l,y.l}),max({L(0),x.h,y.h}));
    }
    // For a slope t and two vertex offsets x,y, maximize the
    // translation on this coordinate. The result is |t|-beta*loss.
    I loss(I t,I x,I y) const {
        return pospart(t)*edgeMax(x,y)+pospart(-t)*edgeMax(-x,-y);
    }
    void eval(int k,L &upper,L &slope) const {
        I x=0,y=0,t=0;
        for(int j=0;j<nf;j++){
            Z v=S[j]*rot[k][j];
            x=x+v.y;
            y=y+(j%2?v.x:-v.x);
        }
        for(int j=0;j<nc;j++)t=t+(C[j]*four[k][j]).y;
        Z a=rot[k][0]*e,b=rot[k][0]*f;
        I r=absI(x)+absI(y);
        I val=r+betaFull*(t-loss(x,a.x,b.x)-loss(y,a.y,b.y));
        upper=max(upper,val.h);
        slope=max(slope,(betaHi*r).h);
    }
};
long long queries=0;int peakN=0;
Gap vertex(int i,int j,int k){
    if(i==G && k==0)return {0,0};
    Shape t(scalar(i),scalar(j),scalar(k));
    Sample w(t,fourier(t,lo),fourier(t,hi));
    L ref=(eta*t.excess).l;
    // How much clearance is worth resolving at this vertex.
    I penalty=0;
    for(int l=0;l<3;l++)penalty=penalty+cp*pospart(t.side[l]*t.side[l]-2)*atMostOne(2*t.sc[l].x);
    L budget=ref-penalty.h;
    assert(budget>0);
    if(w.error<budget/2)return {ref-w.error,mul(w.error,betaHi.h)+1};
    L m=-100*U,r=0;
    // Linear interpolation in angle. The nearest sample endpoints
    // are feasible after increasing the square by the shift term.
    for(int n=16;n<=MAXN;n*=2){
        int stride=MAXN/n;
        for(int j=n==16?0:stride;j<MAXN;j+=n==16?stride:2*stride)w.eval(j,m,r);
        queries+=(n==16?n:n/2);
        I h=pi/(2*n);
        I shift=h*t.side[1]/2;
        L infl=(w.M*h*h/8+I(0,r)*shift).h;
        if(n==MAXN || 3*infl < budget-m){
            peakN=max(peakN,n);
            return {ref-m-infl,r};
        }
    }
    abort();
}

long long nodes=0,leaves=0;
int maxdepth=0;
using Key=uint64_t;
unordered_map<Key,Gap> cache;
Gap cached(int x,int y,int z){
    Key a=((Key(x)<<19)|y)<<19|z;
    auto it=cache.find(a);
    if(it!=cache.end())return it->second;
    Gap b=vertex(x,y,z);
    cache.emplace(a,b);
    return b;
}
void boxes(Box b,int dep){
    maxdepth=max(dep,maxdepth);nodes++;
    bool tiny=b.p[0]+b.h[0]==G && b.p[2]==0;
    int split=0;
    if(max({b.h[0],b.h[1],b.h[2]})>G/16){
        for(int i=1;i<3;i++)if(b.h[i]>b.h[split])split=i;
    }else{
        Shape t(range(b,0),range(b,1),range(b,2));
        Crit ce=errors(b,t);
        if(tiny)assert(!ce.transfer);
        L *e=ce.err,*d=ce.move;
        L total=d[0]+d[1]+d[2];
        // At u=1,w=0 the three edges form an equilateral triangle.
        // Charge u,w errors at their other ends and v errors to u<1.
        bool pass=true;
        L slope=0;
        for(int mask=0;mask<8;mask++){
            int i=mask&1,j=(mask>>1)&1,k=mask>>2;
            if(tiny && i && !k)continue;
            L cost=tiny?((1-i)*(4*e[0]+e[1])+4*k*e[2]):e[0]+e[1]+e[2];
            Gap a=cached(b.p[0]+i*b.h[0],b.p[1]+j*b.h[1],b.p[2]+k*b.h[2]);
            slope=max(slope,a.slope);
            if(a.value<=ce.transfer+cost+mul(total,a.slope)+1){pass=false;break;}
        }
        if(pass){leaves++;return;}
        if(tiny){e[0]*=4;e[2]*=4;}
        for(int i=0;i<3;i++){
            e[i]+=mul(d[i],slope);
            if(e[i]>e[split])split=i;
        }
    }
    if(b.h[split]<=1){
        fprintf(stderr,"failed at %d %d %d w %d %d %d, nodes %lld\n",b.p[0],b.p[1],b.p[2],b.h[0],b.h[1],b.h[2],nodes);
        abort();
    }
    b.h[split]/=2;boxes(b,dep+1);
    b.p[split]+=b.h[split];boxes(b,dep+1);
}
void triangles(){
    precompute();
    for(int i=0;i<16;i++){
        boxes({{i*(G/16),0,0},{G/16,G,G}},4);
    }
    printf("triangle nodes %lld, depth %d, vertices %zu, angular samples %lld\n",
           nodes,maxdepth,cache.size(),queries);
}
void consequences(){
    // P(L)+1 = 1 + L + (2 L^2 + L)/sqrt(3).
    auto bound=[](I x){return 1+x+(2*x*x+x)*is;};
    assert(bound(rat(9491638,1000000)).h<120*U);
    assert(bound(rat(9491639,1000000)).l>120*U);
    assert(bound(rat(9534107,1000000)).h<121*U);
    assert(bound(rat(9534108,1000000)).l>121*U);
    assert(bound(rat(9643427,1000000)).h<124*U);
    assert(bound(rat(9626844,1000000)).h<124*U);
    assert((rat(952,100)*rat(952,100)*482).l>209*209*U);
    assert(inv(rat(9491638,1000000)).h<rat(1053559,10000000).l);
    assert(inv(rat(9534107,1000000)).h<rat(1048866,10000000).l);
    puts("finite population and covering bounds verified");
}
int main(){
    assert(W(s.l)*s.l<3*W(U)*U && W(s.h)*s.h>3*W(U)*U);
    // (16/5)^28 * 2^40 < 28! since (16/5)^7 < 2^12
    // and 28! > 2^88.
    W f=1;
    for(int j=1;j<=28;j++)f*=j;
    assert((W(1)<<28) < (W(1)<<12)*78125);
    assert(f>(W(1)<<88));
    checkWall();
    triangles();
    consequences();
}
