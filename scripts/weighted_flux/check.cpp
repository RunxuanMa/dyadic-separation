// Standalone directed edge certificate for the weighted square.
// Interval operations and triangle parameters follow check_wall_flux.cpp.
#include <string>
#include <vector>
#include <fstream>
#include <iostream>
#include <limits>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#ifdef NDEBUG
#error Keep assertions enabled
#endif
using namespace std;
using L=int64_t;
using W=__int128_t;
constexpr int B=43;
constexpr L U=L(1)<<B, cap=L(1)<<61;
static_assert((-3 >> 1)==-2);
struct I {
    L l,h;
    I(int a=0){assert(-1000000<a && a<1000000);l=h=L(a)*U;assert(-cap<l&&h<cap);}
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
    assert(a.l>U/10);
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
constexpr int m=36, R=10;
int f[m], nf, nr, flavors, degree;
using Vec=array<I,m>;
struct Z { I x,y; };
Z operator*(Z a,Z b){return {a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x};}
Z operator*(Z a,I b){return {a.x*b,a.y*b};}
Z operator-(Z a,Z b){return {a.x-b.x,a.y-b.y};}
using Poly=array<Z,m>;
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
using Rates=array<Jet,m>;

Z operator+(Z a,Z b){return {a.x+b.x,a.y+b.y};}
Z conjZ(Z a){return {a.x,-a.y};}
Poly powers(I t){
    Poly a;Z z=phase(t);Z p[7];p[0]=z;
    for(int j=1;j<7;j++)p[j]=p[j-1]*p[j-1];
    for(int j=0;j<nf;j++){
        Z v={1,0};
        for(int b=f[j],k=0;b;b>>=1,k++)if(b&1)v=v*p[k];
        L d=t.rad().h*f[j];a[j]={expand(v.x,d),expand(v.y,d)};
    }
    return a;
}
I r10(L num){
    W a=W(num)*U;
    constexpr L d=10000000000LL;
    return {L((a-(a<0?d-1:0))/d),L((a+(a>0?d-1:0))/d)};
}
I sq(I a){return absI(a)*absI(a);}
Vec a[2],lin[2],c[2][R];
I eta, rebate;
bool exterior;
I twiceCos(int k){
    switch(k%12){
        case 1:case 11:return s;
        case 5:case 7:return -s;
        case 3:case 9:return 0;
    }
    assert(false);return 0;
}
void load(const char *path){
    ifstream fin(path);int wall,up;
    assert(fin>>degree>>nr>>flavors>>wall>>up);
    assert(1<=degree&&degree<=11&&1<=nr&&nr<=R&&1<=flavors&&flavors<=2);
    assert(wall==0||wall==1);
    nf=3*degree+1;exterior=wall;
    eta=rat(up,1000000);
    rebate=exterior?rat(12,1000):I(0);
    assert((exterior&&0<up&&up<=920000)||(!exterior&&up>=1000000&&up<=1200000));
    f[0]=1;
    for(int j=1;j<=degree;j++){
        f[2*j-1]=6*j-1; f[2*j]=6*j+1; f[2*degree+j]=6*j-3;
    }
    for(int w=0;w<flavors;w++)for(int k=0;k<nf;k++){
        L v;assert(fin>>v);
        assert(-10000000000LL<v&&v<10000000000LL);
        a[w][k]=r10(v);
        if(f[k]%3==0)assert(!v);
        for(int j=0;j<nr;j++){assert(fin>>v);assert(-10000000000LL<v&&v<10000000000LL);c[w][j][k]=r10(v);}
    }
    string extra;assert(!(fin>>extra));
    if(exterior){
        assert(flavors==2);
        I q=(1-is)/2;
        I b0=q,b1=-q,a0=0,a1=0,d1=is/6,e1=0;
        for(int j=2;j<=degree;j++){
            I aj=a[1][2*j-1]+a[1][2*j],bj=a[0][2*j]-a[0][2*j-1];
            d1=d1-j*(a[0][2*j-1]+a[0][2*j]);
            e1=e1-j*(a[1][2*j-1]-a[1][2*j]);
            if(j%2){a1=a1-aj;b1=b1-bj;}else{a0=a0-aj;b0=b0-bj;}
        }
        a[0][0]=b0;a[0][1]=(d1-b1)/2;a[0][2]=(d1+b1)/2;
        a[1][0]=a0;a[1][1]=(a1+e1)/2;a[1][2]=(a1-e1)/2;
    }
    for(int w=0;w<flavors;w++)for(int k=0;k<nf;k++)lin[w][k]=(twiceCos(f[k])-1)*a[w][k];
    if(exterior){
        I b=(s-1)*is;
        for(int k=0;k<nf;k++)b=b+(f[k]%4==1?1:-1)*lin[0][k];
        c[0][0][0]=0;
        I t=2*s-3,prev=0,u=1;
        for(int j=0;j<nr;j++){
            for(int k=0;k<nf;k++)b=b-u*((f[k]%4==1?1:-1)*c[0][j][k]);
            I v=j?2*t*u-prev:t;prev=u;u=v;
        }
        c[0][0][0]=b;
    }
}
Jet clip(Jet a,int j){
    I d=2*j*j,dd=4*j*j*(j*j-1)/3;
    a.x=intersect(a.x,{-U,U});
    a.d=intersect(a.d,{-d.h,d.h});
    a.dd=intersect(a.dd,{-dd.h,dd.h});
    return a;
}
void radial(I l, Rates *out){
    Jet t={2*l-3,2,0},T[R];T[0]={1,0,0};T[1]=t;
    for(int j=2;j<nr;j++)T[j]=clip(2*t*T[j-1]-T[j-2],j);
    Jet u=(s+1)/2*Jet{l-1,1,0},w=u-u*u;
    for(int d=0;d<flavors;d++)for(int k=0;k<nf;k++){
        Jet z={c[d][0][k],0,0};
        for(int j=1;j<nr;j++)z=z+c[d][j][k]*T[j];
        out[d][k]=Jet{a[d][k],0,0}+lin[d][k]*u+w*z;
    }
}

struct Shape {
    I angle[3],D,side[3],excess;
    Z sc[3];
    Shape(I u,I v,I w) {
        angle[0]=pi/6*(1+u);
        angle[1]=angle[0]+pi/4*(1-u)*v;
        angle[2]=pi-angle[0]-angle[1];
        for(int i=0;i<3;i++) sc[i]=trig(angle[i]);
        D=intersect(inv(sc[0].y)*(1-w)+2*w,{U,2*U});
        for(int i=0;i<3;i++)side[i]=intersect(D*sc[i].y,{U,2*U});
        excess=2*is*side[0]*side[1]*sc[2].y-1;
    }
};

constexpr int G=1<<19;
I scalar(int p){assert(0<=p && p<=G);return {p*(U/G),p*(U/G)};}
constexpr int baseGrid=64, depthGrid=7, grid=baseGrid<<depthGrid;
constexpr int bitSin=17;
using TrigTable=array<int,2*m>;
TrigTable table[grid];
void fillTable(){
    for(int i=0;i<grid;i++){
        Poly t=powers(pi*i/grid);
        for(int j=0;j<nf;j++){
            auto convert=[](I z){
                int k=z.mid().l>>(B-bitSin);
                assert(k>=-(1<<bitSin)-1&&k<=(1<<bitSin));
                assert((z-I(L(k)*(U>>bitSin),L(k)*(U>>bitSin))).mag()<=2*(U>>bitSin));
                return k;
            };
            table[i][2*j]=convert(t[j].y);
            table[i][2*j+1]=convert(t[j].x);
        }
    }
}
L upperTrig(const Poly &P,L tol){
    L err=0,l1=0,l2=0;
    L x[2*m];
    for(int j=0;j<nf;j++){
        x[2*j]=P[j].x.mid().l;x[2*j+1]=P[j].y.mid().l;
        assert(P[j].x.mag()<=16*U&&P[j].y.mag()<=16*U);
        err+=P[j].x.rad().h+P[j].y.rad().h;
        L a=abs(x[2*j])+abs(x[2*j+1]);
        assert(a<=16*U);l1+=a;
        W next=W(l2)+W(f[j])*f[j]*a;assert(next<cap);l2=L(next);
    }
    assert(W(l1)*((1<<bitSin)+1)<numeric_limits<L>::max()-(1<<bitSin));
    err+=(l1*2+((1<<bitSin)-1))>>bitSin;
    L costs[depthGrid+1];
    for(int i=0;i<=depthGrid;i++){
        L n=baseGrid<<i;
        costs[i]=L((W(l2)*10+8*n*n-1)/(8*n*n));
    }
    auto sample=[&](int i){
        L sum=0;
        for(int j=0;j<2*nf;j++)sum+=x[j]*table[i][j];
        return (abs(sum)+((1<<bitSin)-1))>>bitSin;
    };
    L values[baseGrid+1],mx=0;
    for(int i=0;i<baseGrid;i++){
        values[i]=sample(i<<depthGrid);mx=max(mx,values[i]);
    }
    values[baseGrid]=values[0];
    tol=max(tol,costs[depthGrid]);
    auto refine=[&](auto &self,int i,L a,L b,int depth)->void{
        if(max(a,b)+costs[depth]<=mx+tol)return;
        assert(depth<depthGrid);
        int j=i+(1<<(depthGrid-depth-1));L w=sample(j);mx=max(mx,w);
        self(self,i,a,w,depth+1);self(self,j,w,b,depth+1);
    };
    for(int i=0;i<baseGrid;i++)refine(refine,i<<depthGrid,values[i],values[i+1],0);
    assert(err>=0&&err<cap&&mx<cap&&tol<cap);
    return mx+tol+err;
}
struct Entry {uint64_t key; L val;};
constexpr int cacheBits=20;
Entry cache[1<<cacheBits];
long long evals=0;
L vertex(int u,int v,int w){
    if((u==G&&w==0)||(u==0&&v==0))return 0;
    uint64_t key=(uint64_t(u)<<40)|(uint64_t(v)<<20)|w;
    Entry &e=cache[(key*11400714819323198485ull)>>(64-cacheBits)];
    if(e.key==key)return e.val;
    evals++;
    Shape t(scalar(u),scalar(v),scalar(w));
    Rates r[3][2];
    for(int i=0;i<3;i++)radial(t.side[i],r[i]);
    Poly y=powers(-t.angle[2]),z=powers(t.angle[1]),p;
    L gap=numeric_limits<L>::max();
    for(int d=0;d<flavors;d++){
        for(int j=0;j<nf;j++){
            auto coef=[&](int i){
                return Z{r[i][0][j].x,flavors==2?r[i][1][j].x:I(0)};
            };
            p[j]=coef(0)-(d?conjZ(y[j]):y[j])*coef(1)-(d?conjZ(z[j]):z[j])*coef(2);
        }
        gap=min(gap,(eta*t.excess).l-upperTrig(p,max(L(1),t.excess.l/4000)));
    }
    e={key,gap};return gap;
}

struct Box {int p[3],h[3];};
I range(Box b,int i){return hull(scalar(b.p[i]),scalar(b.p[i]+b.h[i]));}
// Upper bounds on pure second derivatives, multiplied by h^2/8.
// In the v direction every derivative includes the factor (1-u).
array<L,3> errors(Box b,Shape &t){
    I u=range(b,0),v=range(b,1),w=range(b,2);
    Rates r[3][2];I H[3][3]{};
    for(int i=0;i<3;i++){
        radial(t.side[i],r[i]);
        for(int d=0;d<flavors;d++)for(int j=0;j<nf;j++){
            H[i][0]=H[i][0]+absI(r[i][d][j].dd);
            H[i][1]=H[i][1]+(2*f[j])*absI(r[i][d][j].d);
            H[i][2]=H[i][2]+(f[j]*f[j])*absI(r[i][d][j].x);
        }
    }
    I A=pi/6,R=pi/4*(1-u);
    I dAng[3][3]={{A,A-pi/4*v,-2*A+pi/4*v},{0,R,-R},{0,0,0}};
    I g=inv(t.sc[0].y);
    I dD[3]={-(1-w)*g*g*t.sc[0].x*A,0,2-g};
    I ddD[3]={(1-w)*(2-t.sc[0].y*t.sc[0].y)*g*g*g*A*A,0,0};
    if(!b.p[0]&&!b.p[1])dD[2]=I(0,2*u.h);
    array<L,3> E;
    for(int k=0;k<3;k++){
        Jet area={2*is,0,0};
        I M=0;
        for(int i=0;i<3;i++){
            I B1=dAng[k][i],q=absI(i==0?I(0):dAng[k][3-i]);
            Jet sn={t.sc[i].y,t.sc[i].x*B1,-t.sc[i].y*B1*B1};
            Jet l=Jet{t.D,dD[k],ddD[k]}*sn;
            l.x=t.side[i];
            area=area*(i<2?l:sn);
            I lp=absI(l.d);
            M=M+H[i][0]*lp*lp+H[i][1]*lp*q+H[i][2]*q*q;
            for(int d=0;d<flavors;d++)for(int j=0;j<nf;j++) M=M+absI(r[i][d][j].d)*absI(l.dd);
        }
        I h=scalar(b.h[k]);
        E[k]=((M+eta*absI(area.dd))*h*h/8).h;
    }
    return E;
}
long long leaves=0,nodes=0;
int maxdepth=0;
void boxes(Box b,int depth){
    nodes++;maxdepth=max(depth,maxdepth);
    if(nodes%1000000==0)fprintf(stderr,"nodes %lld vertices %lld, u=%f\n",nodes,evals,1.*b.p[0]/G);
    // The two lines of zero excess require relative interpolation bounds.
    bool tiny=(b.p[0]+b.h[0]==G&&b.p[2]==0),flat=!b.p[0]&&!b.p[1];
    int split=0;
    if(max({b.h[0],b.h[1],b.h[2]})>G/16){
        for(int i=1;i<3;i++)if(b.h[i]>b.h[split])split=i;
    }else{
        Shape t(range(b,0),range(b,1),range(b,2));
        bool pay=exterior&&t.side[2].l>=rat(8,5).h&&t.sc[2].x.h<=(-rat(1,3)).l;
        if(pay)flat=false;
        auto e=errors(b,t);
        for(auto v:e)assert(0<=v&&v<cap/16);
        if(tiny){e[0]=4*e[0]+e[1];e[1]=0;e[2]*=4;}
        if(flat){e[0]=4*e[0]+e[2];e[1]*=4;e[2]=0;}
        bool pass=true;
        for(int mask=0;mask<8;mask++){
            int i=mask&1,j=(mask>>1)&1,k=mask>>2;
            if((tiny&&i&&!k)||(flat&&!i&&!j))continue;
            int x=b.p[0]+i*b.h[0],y=b.p[1]+j*b.h[1],z=b.p[2]+k*b.h[2];
            L cost=tiny?((1-i)*e[0]+k*e[2]):flat?(i*e[0]+j*e[1]):e[0]+e[1]+e[2];
            L gap=vertex(x,y,z)+(pay?rebate.l:0);
            if(gap<=cost){
                if(gap<0&&(!exterior||pay)){
                    fprintf(stderr,"failed vertex %.12g %.12g %.12g gap %.12g\n",1.*x/G,1.*y/G,1.*z/G,1.*gap/U);
                    exit(2);
                }
                pass=false;break;
            }
        }
        if(pass){leaves++;return;}
        for(int i=1;i<3;i++)if(e[i]>e[split])split=i;
    }
    if(b.h[split]<=1){
        fprintf(stderr,"at %d %d %d, h %d %d %d, nodes %lld\n",b.p[0],b.p[1],b.p[2],b.h[0],b.h[1],b.h[2],nodes);
        exit(3);
    }
    b.h[split]/=2;
    boxes(b,depth+1);b.p[split]+=b.h[split];boxes(b,depth+1);
}

// Wall and comparison with the linear ramp. The angle is measured
// from the inward normal. Both choices of the normal sign are needed.
long long wallCount=0, rampCount=0;
bool wallTest(I l,I t){
    Z u=trig(t);
    if(l.l>(2*u.y).h)return true;
    I x=l*u.x,y=l*u.y;
    Rates r[2];radial(l,r);
    Poly P=powers(t);
    for(int sign:{-1,1}){
        I val=0,dl=0,dt=0,ddt=0,ddl=0;
        for(int k=0;k<nf;k++)for(int w=0;w<2;w++){
            I p=w?sign*P[k].x:P[k].y, dp=w?-sign*P[k].y:P[k].x;
            val=val+r[w][k].x*p;
            dl=dl+r[w][k].d*p;
            dt=dt+f[k]*r[w][k].x*dp;
            ddt=ddt-f[k]*f[k]*r[w][k].x*p;
            ddl=ddl+r[w][k].dd*p;
        }
        I g=is*y+2*is*x*y-1+val;
        if(l.h>=rat(8,5).l&&max(g.l,(is*y+2*is*y*y/3-1+val).l)<=rebate.h)return false;
        if(g.l>0)continue;
        I gl=is*u.y+4*is*l*u.x*u.y+dl;
        I gt=is*x+2*is*(x*x-y*y)+dt;
        I gtt=-is*y-8*is*x*y+ddt;
        I gll=4*is*u.x*u.y+ddl;
        if(l.l==U && gl.l>0){
            if(t.l==(pi/6).l && t.h>=(pi/6).h && gt.l>0)continue;
            if(t.l<=(pi/3).l && t.h>=(pi/3).h && gtt.l>0)continue;
            if(t.h==(pi/2).h && t.l<=(pi/2).l && gt.h<0)continue;
        }
        if(l.l<=s.l && l.h>=s.h && t.h==(pi/2).h &&
           t.l<=(pi/2).l && gll.l>0 && gt.h<0)continue;
        return false;
    }
    return true;
}
void wall(I l,I t,int depth=0){
    if(l.h-l.l<=U/16&&wallTest(l,t)){wallCount++;return;}
    if(depth>=62){
        fprintf(stderr,"wall? %.12f %.12f\n",l.lo(),t.lo());exit(4);
    }
    if(l.h-l.l>t.h-t.l){
        L q=(l.l+l.h)/2;
        wall({l.l,q},t,depth+1);wall({q,l.h},t,depth+1);
    }else{
        L q=(t.l+t.h)/2;
        wall(l,{t.l,q},depth+1);wall(l,{q,t.h},depth+1);
    }
}
void ramp(I u,int depth=0){
    if(depth>=5){
        Z z=trig(u*pi),w=z;
        I val=(1-is)*u-a[0][0],der=1-is;
        for(int j=1;j<=degree;j++){
            I b=a[0][2*j]-a[0][2*j-1],e=a[1][2*j-1]-a[1][2*j];
            val=val-b*w.x-e*w.y;
            der=der+j*pi*(b*w.y-e*w.x);
            w=w*z;
        }
        if(val.l>0||(u.l==0&&der.l>0)||(u.h==U&&der.h<0)){
            rampCount++;return;
        }
    }
    if(depth>=40){fprintf(stderr,"ramp? %.12g\n",u.lo());exit(5);}
    L m=(u.l+u.h)/2;
    ramp({u.l,m},depth+1);ramp({m,u.h},depth+1);
}


// Unit-edge coefficients of the rotated vector differences, with the
// mean of the two orientations set to zero. Only 15 degree steps.
struct Witness {
    int h;
    Z dir[12];
    I limit;
};
vector<Witness> witnesses;
void remember(){
    const Z quadrants[4]={{1,0},{0,1},{-1,0},{0,-1}};
    for(int k=0;k<12;k++){
        Witness v; v.h=degree;
        Z rot=trig(k*pi/12);
        v.limit=rat(598,1000)*eta;
        for(int j=1;j<=degree;j++){
            I D=a[0][2*j-1]+a[0][2*j], B1=a[0][2*j]-a[0][2*j-1];
            I A=0,E=0;
            if(flavors==2){
                A=a[1][2*j-1]+a[1][2*j]; E=a[1][2*j-1]-a[1][2*j];
            }
            Z t=quadrants[(j*k)%4];
            v.dir[j]=rot*Z{D*t.x+A*t.y,E*t.x+B1*t.y};
        }
        witnesses.push_back(v);
    }
}
// 2 sin(j pi x/2) / x, including the limit at zero.
void weights(I x,I *ws){
    I a=x*pi/2,t=a.mid();
    Z p=phase(t),z=p;
    for(int j=1;j<=11;j++){
        I y=j*t,h;
        if(y.l>U/10){
            h=z.y*inv(y);
        }else{
            I r=-y*y;
            h=1;
            for(int b=10;b>=2;b-=2)h=1+r*h/(b*(b+1));
            h=expand(h,1);
        }
        h=expand(h,(j*a.rad()/2).h);
        ws[j]=j*pi*h;
        z=z*p;
    }
}
long long rectangles=0;
void coverage(I x,I t,int depth=0){
    I ws[12];weights(x,ws);
    Z tau=trig(t*pi);
    for(const auto &v:witnesses){
        Z z={0,0};
        for(int j=1;j<=v.h;j++)z=z+v.dir[j]*ws[j];
        if(absI(z.x*tau.x+z.y*tau.y).l>v.limit.h){rectangles++;return;}
    }
    if(depth>=32){
        fprintf(stderr,"coverage? %.12f %.12f\n",x.lo(),t.lo());exit(6);
    }
    if(x.h-x.l>=t.h-t.l){
        L m=(x.l+x.h)/2;coverage({x.l,m},t,depth+1);coverage({m,x.h},t,depth+1);
    }else{
        L m=(t.l+t.h)/2;coverage(x,{t.l,m},depth+1);coverage(x,{m,t.h},depth+1);
    }
}

int main(int argc,char**argv){
    assert(argc==4);
    for(int i=1;i<argc;i++){
        load(argv[i]);assert(exterior==(i==1));
        if(exterior){
            for(I l:{hull(1,s),hull(s,2)})for(I t:{hull(pi/6,pi/3),hull(pi/3,pi/2)})wall(l,t);
            ramp({0,U});
            printf("%lld wall boxes, %lld ramp intervals\n",wallCount,rampCount);
        }else remember();
        fillTable();
        for(auto &e:cache)e={0,0};
        leaves=nodes=evals=maxdepth=0;
        boxes({{0,0,0},{G,G,G}},0);
        printf("%s: %lld triangle boxes, %lld vertex tests, depth %d\n",argv[i],leaves,evals,maxdepth);
        fflush(stdout);
    }
    coverage({0,U},{0,U});
    printf("%lld angular rectangles\n",rectangles);
}
