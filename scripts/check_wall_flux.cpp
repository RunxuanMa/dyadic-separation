// Integer interval verification for papers/square/WallFlux.md.
// clang++ -O3 -std=c++17 scripts/check_wall_flux.cpp -o wall && ./wall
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
constexpr int B=38;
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
constexpr int m=5, f[m]={1,5,7,11,13};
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
Poly powers(I t){
    Z a=phase(t),b=a*a,c=b*b;
    Z p=a*c,q=p*b,r=q*c;
    Poly v={a,p,q,r,r*b};
    for(int k=0;k<m;k++){
        L h=t.rad().h*f[k];
        v[k]={expand(v[k].x,h),expand(v[k].y,h)};
    }
    return v;
}
Vec a,lin;
array<Vec,6> c;
void init(bool sector=false){
    int tab[m][7]={
        {0,0,-2648260,8132188,-3604945,2748259,-15056918},
        {0,-22255656,-33888836,-12474761,-1028044,5013876,-1263008},
        {0,-14104589,66347424,42523580,24597959,3070778,1933935},
        {827403,6994875,30638086,37633498,17266600,14126988,963126},
        {944474,-2533601,-8714781,161699,-8747682,-12256048,-14199312}
    };
    for(int k=0;k<m;k++){
        a[k]=rat(tab[k][0],100000000);
        for(int j=0;j<6;j++) c[j][k]=rat(tab[k][j+1],100000000);
    }
    I q=(1-is)/2;
    a[0]=q+a[3]-a[4];
    a[1]=is/12+q/2-a[3]-a[4];
    a[2]=a[1]-q;
    if(sector){
        // A second calibration for SquareSurface.md. The same exact
        // interpolation constraints apply. Reset every coefficient.
        int t[m][6]={
            {0,18294230,-1283322,-12561567,-25344935,-16762132},
            {-37402270,-54875237,-28398892,7304247,10401702,8364183},
            {-44944436,64450306,43042067,20860862,5274903,-2133560},
            {-12216274,15542043,10518541,828175,-7360324,770617},
            {19197675,32125068,69997487,32346815,16581834,-13768202}
        };
        a={q,q/2,-q/2,is/24,is/24};
        for(int k=0;k<m;k++)for(int j=0;j<6;j++) c[j][k]=rat(t[k][j],100000000);
    }
    for(int k=0;k<m;k++) lin[k]=(((k==1||k==2)?-s:s)-1)*a[k];
    I p=1,t=2*s-3,r=t;
    for(int j=0;j<6;j++){
        I val=c[j][0]+c[j][1]-c[j][2]-c[j][3]+c[j][4];
        c[0][0]=c[0][0]-p*val;
        I h=2*t*r-p;p=r;r=h;
    }
}
struct Jet {I x,d,dd;};
Jet operator+(Jet a,Jet b){return {a.x+b.x,a.d+b.d,a.dd+b.dd};}
Jet operator-(Jet a,Jet b){return {a.x-b.x,a.d-b.d,a.dd-b.dd};}
Jet operator*(Jet a,Jet b){return {a.x*b.x,a.x*b.d+a.d*b.x,a.x*b.dd+2*a.d*b.d+a.dd*b.x};}
Jet operator*(I a,Jet b){return {a*b.x,a*b.d,a*b.dd};}
using Rates=array<Jet,m>;
Rates radial(I l){
    Jet t={2*l-3,2,0},p={1,0,0},r=t;
    Jet u=(s+1)/2*Jet{l-1,1,0},w=u-u*u;
    Rates b;
    for(int k=0;k<m;k++)b[k]={c[0][k],0,0};
    for(int j=1;j<6;j++){
        for(int k=0;k<m;k++) b[k]=b[k]+c[j][k]*r;
        Jet t2=2*t*r-p;p=r;r=t2;
    }
    for(int k=0;k<m;k++) b[k]=Jet{a[k],0,0}+lin[k]*u+w*b[k];
    return b;
}
// Wall: t = unsigned angle from the wall normal between pi/6 and pi/2.
// The projection of the chord on the wall is at least length^2/2.
long long wallCount[2]={};
bool wallTest(I l,I t,bool horizontal){
    Z u=trig(t);
    if(l.l>(2*u.y).h)return true;
    I x=l*u.x,y=l*u.y;
    Rates r=radial(l);
    Poly P=powers(t);
    I val=0,dl=0,dt=0,ddt=0,ddl=0;
    for(int k=0;k<m;k++){
        I p=horizontal?((k==2||k==3)?-P[k].x:P[k].x):P[k].y;
        I dp=horizontal?((k==2||k==3)?P[k].y:-P[k].y):P[k].x;
        val=val+r[k].x*p;
        dl=dl+r[k].d*p;
        dt=dt+f[k]*r[k].x*dp;
        ddt=ddt-f[k]*f[k]*r[k].x*p;
        ddl=ddl+r[k].dd*p;
    }
    I h=horizontal?I(1):is;
    for(int j=0;j<=int(horizontal);j++){
        int sign=j?-1:1;
        I g=h*y+2*is*x*y-1+sign*val;
        if(l.h>=rat(8,5).l){
            // A boundary edge facing a rebated triangle has
            // sum of depths >= max(x,y/3).
            if(max(g.l,(h*y+2*is*y*y/3-1+sign*val).l)<=rat(12,1000).h)
                return false;
        }
        if(g.l>0)continue;
        I gl=h*u.y+4*is*l*u.x*u.y+sign*dl;
        I gt=h*x+2*is*(x*x-y*y)+sign*dt;
        I gtt=-h*y-8*is*x*y+sign*ddt;
        I gll=4*is*u.x*u.y+sign*ddl;
        // Boxes are anchored at l=1,s and t=pi/6,pi/3,pi/2 by construction.
        if(l.l==U && gl.l>0){
            if(t.l==(pi/6).l && t.h>=(pi/6).h && gt.l>0)continue;
            if(!horizontal && t.l<=(pi/3).l && t.h>=(pi/3).h && gtt.l>0)continue;
            if(t.h==(pi/2).h && t.l<=(pi/2).l && gt.h<0)continue;
        }
        if(!horizontal && l.l<=s.l && l.h>=s.h && t.h==(pi/2).h &&
           t.l<=(pi/2).l && gll.l>0 && gt.h<0)continue;
        return false;
    }
    return true;
}
void wall(I l,I t,bool horiz,int depth=0){
    if(l.h-l.l<=U/16 && wallTest(l,t,horiz)){wallCount[horiz]++;return;}
    if(depth>=62){
        fprintf(stderr,"wall? %d %.10f %.10f\n",int(horiz),l.lo(),t.lo());abort();
    }
    if(l.h-l.l > t.h-t.l){
        L q=(l.l+l.h)/2;
        wall({l.l,q},t,horiz,depth+1);wall({q,l.h},t,horiz,depth+1);
    }else{
        L q=(t.l+t.h)/2;
        wall(l,{t.l,q},horiz,depth+1);wall(l,{q,t.h},horiz,depth+1);
    }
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
        D=intersect(inv(sc[0].y)*(1-w)+2*w,{U,2*U});
        for(int i=0;i<3;i++)side[i]=intersect(D*sc[i].y,{U,2*U});
        excess=2*is*side[0]*side[1]*sc[2].y-1;
    }
};
constexpr int N=90;
Poly angles[N];
I upperTrig(const Poly &P){
    L err=0,l1=0;
    array<L,m> x,y;
    for(int j=0;j<m;j++){
        assert(P[j].x.mag()<100*U && P[j].y.mag()<100*U);
        x[j]=P[j].x.mid().l;
        y[j]=P[j].y.mid().l;
        err+=P[j].x.rad().h+P[j].y.rad().h;
        l1+=f[j]*f[j]*(abs(x[j])+abs(y[j]));
    }
    L mx=0;
    for(int i=0;i<N;i++){
        W sum=0;
        for(int j=0;j<m;j++)
            sum+=W(x[j])*angles[i][j].y.l+W(y[j])*angles[i][j].x.l;
        if(sum<0)sum=-sum;
        mx=max(mx,L((sum+U-1)>>B));
    }
    return I(mx,mx)+I(err,err)+I(l1,l1)*(rat(10,8*N*N)+I(0,10000));
}
constexpr int G=1<<18;
I scalar(int p){assert(0<=p && p<=G);return {p*(U/G),p*(U/G)};}
I eta=rat(92,100), rebate=rat(12,1000);
L vertex(int u,int v,int w){
    if(u==G && w==0)return 0; // exact equilateral
    Shape t(scalar(u),scalar(v),scalar(w));
    Rates r[3];
    for(int i=0;i<3;i++) r[i]=radial(t.side[i]);
    Poly Y=powers(-t.angle[2]),Z1=powers(t.angle[1]),P;
    for(int j=0;j<m;j++)
        P[j]=Z{r[0][j].x,0}-Y[j]*r[1][j].x-Z1[j]*r[2][j].x;
    return (eta*t.excess-upperTrig(P)).l;
}
struct Box {int p[3],h[3];};
I range(Box b,int i){return hull(scalar(b.p[i]),scalar(b.p[i]+b.h[i]));}
// Upper bounds on pure second derivatives, multiplied by h^2/8.
// In the v direction every derivative includes the factor (1-u).
array<L,3> errors(Box b,Shape &t){
    I u=range(b,0),v=range(b,1),w=range(b,2);
    Rates r[3];I H[3][3]{};
    for(int i=0;i<3;i++){
        r[i]=radial(t.side[i]);
        for(int j=0;j<m;j++){
            H[i][0]=H[i][0]+absI(r[i][j].dd);
            H[i][1]=H[i][1]+(2*f[j])*absI(r[i][j].d);
            H[i][2]=H[i][2]+(f[j]*f[j])*absI(r[i][j].x);
        }
    }
    I A=pi/6,R=pi/4*(1-u);
    I dAng[3][3]={{A,A-pi/4*v,-2*A+pi/4*v},{0,R,-R},{0,0,0}};
    I g=inv(t.sc[0].y);
    I dD[3]={-(1-w)*g*g*t.sc[0].x*A,0,2-g};
    I ddD[3]={(1-w)*(2-t.sc[0].y*t.sc[0].y)*g*g*g*A*A,0,0};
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
            for(int j=0;j<m;j++) M=M+absI(r[i][j].d)*absI(l.dd);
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
    bool tiny=(b.p[0]+b.h[0]==G && b.p[2]==0);
    int split=0;
    if(max({b.h[0],b.h[1],b.h[2]})>G/16){
        for(int i=1;i<3;i++)if(b.h[i]>b.h[split])split=i;
    }else{
        Shape t(range(b,0),range(b,1),range(b,2));
        bool pay=t.side[2].l>=rat(8,5).h && t.sc[2].x.h<=(-rat(1,3)).l;
        auto e=errors(b,t);
        for(auto v:e)assert(0<=v && v<cap/8);
        bool pass=true;
        for(int mask=0;mask<8;mask++){
            int i=mask&1,j=(mask>>1)&1,k=mask>>2;
            if(tiny && i && !k)continue;
            L cost=tiny?((1-i)*(4*e[0]+e[1])+4*k*e[2]):e[0]+e[1]+e[2];
            L gap=vertex(b.p[0]+i*b.h[0],b.p[1]+j*b.h[1],b.p[2]+k*b.h[2]);
            if(gap+(pay?rebate.l:0)<=cost){pass=false;break;}
        }
        if(pass){leaves++;return;}
        // At u=1,w=0 the error vanishes. Charge the u and w errors
        // to their other ends, and the v error to the lower u end.
        if(tiny){e[0]*=4;e[2]*=4;}
        for(int i=1;i<3;i++)if(e[i]>e[split])split=i;
    }
    if(b.h[split]<=1){
        fprintf(stderr,"at %d %d %d, h %d %d %d, nodes %lld\n",b.p[0],b.p[1],b.p[2],b.h[0],b.h[1],b.h[2],nodes);
        abort();
    }
    b.h[split]/=2;
    boxes(b,depth+1);
    b.p[split]+=b.h[split];
    boxes(b,depth+1);
}
void triangles(){
    for(int i=0;i<N;i++){
        angles[i]=powers(pi*i/N);
        for(auto z:angles[i])assert(z.x.h-z.x.l<=10000 && z.y.h-z.y.l<=10000);
    }
    boxes({{0,0,0},{G,G,G}},0);
    printf("triangles: %lld boxes, depth %d\n",leaves,maxdepth);
}
// Extra bottom-wall estimate including the phase modulo one.
// Here t is measured from the horizontal, x is along-wall length.
bool phaseTest(I l,I t){
    Z u=trig(t);
    if(l.l>(2*u.x).h)return true;
    I x=l*u.x,y=l*u.y;
    Rates r=radial(l);
    Poly P=powers(t);
    I val=0,dl=0,dt=0,ddt=0;
    for(int k=0;k<m;k++){
        val=val+r[k].x*P[k].y;
        dl=dl+r[k].d*P[k].y;
        dt=dt+f[k]*r[k].x*P[k].x;
        ddt=ddt-f[k]*f[k]*r[k].x*P[k].y;
    }
    I z=y-s/2,F=y*z*z/5,Fp=z*(z+2*y)/5,Fpp=(4*z+2*y)/5;
    for(int j:{1,-1}){
        I loss=x+2*is*x*y-1+j*(F-val);
        if(loss.l>(rat(1,2)+rebate).h)continue;
        if(l.h>=rat(8,5).l)return false;
        I delta=x+j*is*y;
        I pl=u.x+4*is*l*u.x*u.y+j*(Fp*u.y-dl);
        I pt=-y+2*is*(x*x-y*y)+j*(Fp*x-dt);
        I ptt=-x-8*is*x*y+j*(Fpp*x*x-Fp*y-ddt);
        bool found=false;
        for(int n:{0,1,2}){
            bool ok=true;
            for(int b:{1,-1}){
                if((loss+b*(delta-n)).l>0)continue;
                I gl=pl+b*(u.x+j*is*u.y);
                I gt=pt+b*(-y+j*is*x);
                I gtt=ptt-b*delta;
                if(t.l==0 && n==1 && gt.l>0 && (b==-1 || (l.l==U && gl.l>0)))continue;
                if(l.l==U && t.h==(pi/3).h && t.l<=(pi/3).l && n==(j==1?1:0) && gl.l>0){
                    if(gt.h<0 || (b==-1 && j==-1 && gtt.l>0))continue;
                }
                ok=false;break;
            }
            if(ok){found=true;break;}
        }
        if(!found)return false;
    }
    return true;
}
long long phaseCount=0;
void bottom(I l,I t,int depth=0){
    if(l.h-l.l<=U/16 && phaseTest(l,t)){phaseCount++;return;}
    if(depth>=60){
        fprintf(stderr,"bottom? %.10f %.10f\n",l.lo(),t.lo());abort();
    }
    if(l.h-l.l > t.h-t.l){
        L q=(l.l+l.h)/2;
        bottom({l.l,q},t,depth+1);bottom({q,l.h},t,depth+1);
    }else{
        L q=(t.l+t.h)/2;
        bottom(l,{t.l,q},depth+1);bottom(l,{q,t.h},depth+1);
    }
}
int main(){
    init();
    for(int i=0;i<2;i++){
        for(I l:{hull(1,s),hull(s,2)}) for(I t:{hull(pi/6,pi/3),hull(pi/3,pi/2)}) wall(l,t,i);
        printf("wall %d: %lld\n",i,wallCount[i]);fflush(stdout);
    }
    bottom(hull(1,2),hull(0,pi/3));
    printf("phase: %lld\n",phaseCount);fflush(stdout);
    triangles();
    init(true);
    wallCount[0]=wallCount[1]=leaves=nodes=maxdepth=0;
    for(int i=0;i<2;i++){
        for(I l:{hull(1,s),hull(s,2)}) for(I t:{hull(pi/6,pi/3),hull(pi/3,pi/2)}) wall(l,t,i);
        printf("sector wall %d: %lld\n",i,wallCount[i]);fflush(stdout);
    }
    triangles();
}
