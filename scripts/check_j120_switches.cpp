// A two-domain triangle estimate for the boundary switch count.
// Derived from check_j120_capacity.cpp. The local estimates and
// enclosure code have different parameter domains and coefficients.
// g++ -O3 -std=c++17 scripts/check_j120_switches.cpp -o switches && ./switches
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

const I cp=rat(404,10000),slope=rat(488,10000),intercept=rat(2678,10000);
const I betaLo=rat(25,119),betaHi=rat(200,949),betaFull=hull(betaLo,betaHi);
constexpr int nf=25;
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
const int coef[12][6]={
    {-329116,6191935,-4453983,-2458068,3306702,-787850},
    {-4671776,5948355,443136,-480374,2410311,-1604925},
    {57354644,6300080,662602,-7608452,1571306,-505528},
    {913065,-55686115,-1032408,3464845,4774180,-1153743},
    {-7971286,4015458,5635844,3289717,-3604969,288117},
    {1151032,-2192019,2764962,-3915942,42051,600788},
    {-4802398,3994959,600809,-61030,-1164972,232372},
    {-2097504,3824175,-8949791,10244317,-5861711,864778},
    {14135155,-12831182,7011818,5771097,143713,-1483165},
    {-240266,-2236165,2415395,-1350752,103823,-180844},
    {220195,-932938,-1504046,-1750610,-610538,703749},
    {756919,-885734,843790,-2305652,3220664,-1112217}
};
const int Bn[]={-1818030,-1298559,-1374232,13458,-57803,-187687,-94012,184923};
const int Cn[]={23375074,2282496,669719,517646};
const int Gn[]={20156744,-11054910,15006449,-17697188,3618819,-8652925,3862326};
I coeff(int a){return rat(a,100000000);}
int freq(int j){return 2*j+1;}
using Base=array<I,nf>;
Base init(){
    Base base{};
    for(int j=1;j<=8;j++){
        I b=coeff(Bn[j-1]),a=j%2?coeff(Cn[(j-1)/2]):I(0);
        base[3*j-1]=(b-a)/2;
        base[3*j]=(b+a)/2;
    }
    return base;
}
const Base all=init();
// The values and the first two derivatives in the length variable.
Rates radial(I l,const Base &base=all){
    J r={l,1,0},u=r-1;
    J t=rat(13,5)*u-1;
    J T[6]={zeroJ(1),t};
    for(int j=2;j<=5;j++)T[j]=2*t*T[j-1]-T[j-2];
    Rates A;
    for(int k=0;k<nf;k++){
        A[k]=base[k]*r;
        if(k<12){
            J y=zeroJ(0);
            for(int j=0;j<=5;j++)y=y+coeff(coef[k][j])*T[j];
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
J chi(J a){
    J t=rat(17,5)*a-1,r=zeroJ(0),h=zeroJ(0);
    for(int k=6;k>=1;k--){
        J v=2*t*r-h+coeff(Gn[k]);
        h=r;r=v;
    }
    return t*r-h+coeff(Gn[0]);
}
J psi(J a){return a*chi(a);}
long long wn=0;
void corners(I d){
    J a={d,1,0};
    I v=chi(a).x;
    if(v.l>slope.h)return;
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

    J Y=j*(zeroJ(1)-beta*y/2);
    J val=(2*is)*y*(a+b)-slope*(y-1)-intercept;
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
    return val;
}
const I clean=inv(trig(pi*3/10).y);
bool wallCheck(I l,I t,I p){
    Z e=trig(t);
    I x=l*positive(e.x),y=l*e.y;
    if(l.l>(clean*e.y).h || (p+x).l>(clean/2).h)return true;
    if((l*l*(2*p+x)*(2*p+x)).l>((clean*clean-l*l)*y*y).h)return true;
    for(int j:{-1,1})for(I beta:{betaLo,betaHi}){
        J a=cost(l,t,p,beta,all,j,0);
        if(a.x.l>0)continue;
        J b=cost(l,t,p,beta,all,j,1);
        J h=cost(l,t,p,beta,all,j,2);
        I M=cost(l.mid(),t.mid(),p.mid(),beta,all,j,0).x;
        if((M-absI(a.d)*l.rad()-absI(b.d)*t.rad()-absI(h.d)*p.rad()).l<=0)return false;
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
    corners(I(0,rat(588,1000).h));
    walls(I(U,rat(1176,1000).h),hull(pi*3/10,pi/2),I(0,rat(619,1000).h));
    printf("wall nodes %lld, depth %d\n",wn,wdepth);
}
// Triangle part. Parameters are dyadic u,v,w in [0,1].
// A <= B' <= C. D is the diameter of the circumcircle.
bool outer=false;
struct Shape {
    I angle[3],D,side[3],excess;
    Z sc[3];
    Shape(I u,I v,I w) {
        if(outer)u=(4+u)/5;
        angle[0]=pi/6*(1+u);
        angle[1]=angle[0]+pi/4*(1-u)*v;
        angle[2]=pi-angle[0]-angle[1];
        for(int i=0;i<3;i++) sc[i]=trig(angle[i]);
        I full=outer?clean:I(2);
        D=intersect(full-(full-inv(sc[0].y))*(1-w),{U,2*U});
        for(int i=0;i<3;i++)side[i]=intersect(D*sc[i].y,{U,2*U});
        excess=2*is*side[0]*side[1]*sc[2].y-1;
    }
};

constexpr int G=1<<18;
I scalar(int p){assert(0<=p && p<=G);return {p*(U/G),p*(U/G)};}
const I eta=rat(101,100);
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
    I A=outer?pi/30:pi/6,R=(outer?pi/20:pi/4)*(1-u);
    I h0=outer?pi/20:pi/4;
    I dAng[3][3]={{A,A-h0*v,-2*A+h0*v},{0,R,-R},{0,0,0}};
    I g=inv(t.sc[0].y),full=outer?clean:I(2);
    I dD[3]={-(1-w)*g*g*t.sc[0].x*A,0,full-g};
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
constexpr int MAXN=1024;
constexpr int nc=13;
using Wave=Z;
Wave rot[MAXN][nf],four[MAXN][nc];
void precompute(){
    for(int i=0;i<MAXN;i++){
        // e^(ik theta), theta = i*pi/(2 MAXN)
        for(int j=0;j<=49;j++){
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
    // translation on this coordinate. The loss from the offsets is supplemented by the inset when required.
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
        I wt=outer?I(0):rat(786,1000);
        I val=r+betaFull*(t-wt*r-loss(x,a.x,b.x)-loss(y,a.y,b.y));
        upper=max(upper,val.h);
        slope=max(slope,(betaHi*r).h);
    }
};
long long queries=0;int peakN=0;
Gap vertex(int i,int j,int k){
    if(i==G && k==0)return {0,0};
    Shape t(scalar(i),scalar(j),scalar(k));
    Sample w(t,fourier(t,all),fourier(t,all));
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

void conclusions(){
    I L0=rat(9519696,1000000);
    I c=rat(3389,1000),k=rat(9816,100000);
    I areaGoal=42+4*is*L0*L0-238;
    assert((c*(42-4*L0)-areaGoal).l>rat(4,10000).h);
    assert((c*rat(149,100)-2*k).l>(2*(c-1)).h);
    assert((trig(2*pi/5).y*2*is-1).l>k.h);
    auto E=[&](int deg){
        Z z=trig(pi*deg/180);
        return c*(1-z.x)-2*is*z.x*z.y;
    };
    assert(E(36).h<k.l && E(32).h<0 && E(30).h<0);
    for(int n:{12,18,24})assert(E(n).h<(-k).l);
    assert((c*trig(pi/10).y).l>(k*3).h);
    assert((4*L0*L0*is+2+2*(1+is)*L0).h<242*U);
    assert((trig(pi/5).y).h<rat(588,1000).l);
    assert((1-clean*clean/4).l>(rat(786,1000)*rat(786,1000)).h);
    I w=rat(99,100);
    assert((w*eta).h<U);
    I R=2+4*is*L0*L0+4*L0-240;
    I bound=39*w*intercept+(1+w*slope)*(4*L0-39);
    assert((bound-R).l>rat(6,1000).h);
}
int main(){
    conclusions();
    checkWall();
    for(bool collar:{false,true}){
        outer=collar;maxdepth=peakN=0;
        nodes=leaves=queries=0;cache.clear();
        triangles();
    }
    puts("40 or 41 boundary switches verified");
}
