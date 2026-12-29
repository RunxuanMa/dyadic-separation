// Integer interval audit for the oriented perimeter bound.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>

using i64 = long long;
using i128 = __int128_t;
using std::min;
using std::max;
constexpr i64 S = 100000000;
constexpr i64 S2 = S*S;
constexpr i64 C = 145*S/100;

i64 root(i128 x) {
    assert(x>=0);
    i64 r=static_cast<i64>(std::sqrt((long double)x));
    while (i128(r)*r>x) --r;
    while (i128(r+1)*(r+1)<=x) ++r;
    return r;
}
struct I {i64 l,h;};
I operator+(I a,I b) { return {a.l+b.l,a.h+b.h}; }
I operator-(I a) { return {-a.h,-a.l}; }
I operator-(I a,I b) { return a+(-b); }
// Products and quotients at scale S, with one unit of outward rounding.
I operator*(I a,I b) {
    i64 p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,t=a.h*b.h;
    return {min(min(p,q),min(r,t))/S-1,max(max(p,q),max(r,t))/S+1};
}
I operator/(I a,I b) {
    assert(b.l>0);
    return {a.l*S/(a.l<0?b.l:b.h)-1, a.h*S/(a.h<0?b.h:b.l)+1};
}
I ab(I a) {return {max(0LL,max(a.l,-a.h)),max(a.h,-a.l)};}
I small(I a,I b){return {min(a.l,b.l),min(a.h,b.h)};}
I clip(I a,i64 l,i64 h){
    a={max(a.l,l),min(a.h,h)};
    assert(a.l<=a.h);
    return a;
}
I complement(I a) {return {root(S2-a.h*a.h),root(S2-a.l*a.l)+1};}
I times(I a,i64 n){assert(n>0);return {a.l*n,a.h*n};}
I part(I a,i64 n){assert(n>0);return {a.l/n-1,a.h/n+1};}
const I One{S,S}, R{root(3*S2),root(3*S2)+1};
const I Top=times(One,2)/R;

struct Edge {i64 lo,hi,high,low,dmin,dmax;int sg;};
Edge bound(I l,I x,I y) {
    // unit vector (x,y). u and v enclose sines of distances to the lattice
    // directions for the edge and for the auxiliary offset x_l.
    I u=clip(small(ab(y),part(ab(ab(x)*R-ab(y)),2)),0,S/2);
    I v0={root(4*S2-l.h*l.h),root(4*S2-l.l*l.l)+1};
    I v=clip(small(part(R*l-v0,4),part(v0,2)),0,S/2);
    I cu=complement(u),cv=complement(v);
    I f=(cu+u/R)*cv+(cu/R-u)*v;
    f=clip(f,S,Top.h);
    I hi=part(times(cu,4),3);
    I lo=part(times(cu,2),3)+times(u,2)/R;
    // sign of cos(3 theta), 0 for an undecided interval
    int sg=0;
    if (x.l>0 || x.h<0){
        int sign=x.l>0?1:-1;
        if (2*ab(x).l>R.h) sg=sign;
        if (2*ab(x).h<R.l) sg=-sign;
    }
    // d_l = (l*sqrt(4-l*l)/sqrt(3)-1)_+; use exact endpoint extrema
    auto zz=[](i64 i)->i128{return i128(i)*i*(4*S2-i*i);};
    i128 z1=zz(l.l),z2=zz(l.h);
    i128 zu=l.l*l.l<=2*S2 && l.h*l.h>=2*S2?i128(4)*S2*S2:max(z1,z2);
    i64 d=max(0LL,root(min(z1,z2)/3)/S-S);
    i64 D=max(0LL,root(zu/3)/S+1-S);
    return {f.l,f.h,(hi*l).h,(lo*l).h,d,D,sg};
}
using Box=std::array<I,4>;
i64 nodes=0;
int depth=0;
bool test(Box z,int k) {
    I a=z[0],b=z[1],c=z[2],y=z[3];
    i64 aa=a.l*a.l,bb=b.l*b.l,cc=c.l*c.l,AA=a.h*a.h,BB=b.h*b.h,CC=c.h*c.h;
    i64 p=max(0LL,max(aa+bb-CC,cc-AA-BB));
    i128 hh=i128(4)*AA*BB-i128(p)*p;
    i128 vol=i128(aa)*bb;
    // A feasible Delaunay triangle has (4 area)^2 >= a^2 b^2 c^2.
    i128 hmin=max(i128(3)*S2*S2,(vol/S2)*cc);
    if (hh<hmin) return true;
    auto h2=[](i64 i,i64 j,i64 t)->i128{return i128(4)*i*j-i128(i+j-t)*(i+j-t);};
    i128 lb=hh;
    for(i64 i:{aa,AA})for(i64 j:{bb,BB})for(i64 t:{cc,CC})lb=min(lb,h2(i,j,t));
    i64 h=root(max(lb,hmin)),H=root(hh)+1;
    i64 cot=0;
    if(k>=1)cot+=AA+BB-cc;
    if(k>=2)cot+=AA+CC-bb;
    if(k>=3)cot+=BB+CC-aa;
    i64 budget=h/R.h-S-i64(i128(cot)*S/(4*(cot>=0?h:H)))-1;
    if(budget<=0) return false;
    auto ratio=[](i64 n,i64 N,i64 d,i64 D)->I{
        return {max(0LL,i64(i128(n)*S/D)-1),min(S,i64(i128(N)*S/d)+1)};
    };
    I ca=ratio(bb+cc-AA,BB+CC-aa,2*b.l*c.l,2*b.h*c.h);
    I cb=ratio(aa+cc-BB,AA+CC-bb,2*a.l*c.l,2*a.h*c.h);
    I sa=ratio(h,H,2*b.l*c.l,2*b.h*c.h), sb=ratio(h,H,2*a.l*c.l,2*a.h*c.h);
    I x=complement(ab(y));
    Edge e[]={bound(a,-x*cb+y*sb,-x*sb-y*cb),bound(b,-x*ca-y*sa,x*sa-y*ca),bound(c,x,y)};
    i64 peak=max({e[0].hi,e[1].hi,e[2].hi});
    for(int sign:{1,-1}) {
        i64 cost=0,mindiff=100*S;
        for(auto d:e) {
            i64 gap=S2/d.lo-S2/peak+1;
            int j=sign*d.sg;
            i64 neg=j>0?-10*S:d.low*gap/S+1+d.dmax/3+1;
            i64 pos=j<0?-10*S:d.high*gap/S+1-d.dmin/3;
            i64 v=max(neg,pos);
            if (j==0) v=max(v,max(d.high,d.low)*gap/S+1);
            cost+=v;
            if(d.hi>=max({e[0].lo,e[1].lo,e[2].lo})) mindiff=min(mindiff,v-(j>0?-d.dmin/3:d.dmax/3+1));
        }
        // Every edge possibly attaining the peak is eligible
        // for the zero gap. Subtract the smallest possible saving.
        if (cost-mindiff>=budget) return false;
    }
    return true;
}
void search(Box z,int k,int t=0) {
    ++nodes;depth=max(depth,t);
    for(int j=0;j<2;++j)z[j+1].l=max(z[j+1].l,z[j].l);
    for(int j=2;j>0;--j)z[j-1].h=min(z[j-1].h,z[j].h);
    for(auto v:z)if(v.h<v.l)return;
    if(test(z,k))return;
    int i=0;
    for(int j=1;j<4;++j)if((z[j].h-z[j].l)*(j==3?1:2)>2*(z[i].h-z[i].l))i=j;
    if(t>110||z[i].h-z[i].l<2){
       for(auto v:z)printf(" %lld..%lld",v.l,v.h);
       puts(" FAILED");exit(1);
    }
    auto r=z;
    r[i].h=z[i].l=(z[i].l+z[i].h)/2;
    search(r,k,t+1);search(z,k,t+1);
}
int main(int argc,char **argv) {
    for(int k=0;k<=3;++k){
        if(argc>1&&k!=atoi(argv[1]))continue;
        nodes=depth=0;
        Box z;
        for(int j=0;j<3;++j)z[j]=j<3-k?I{S,C}:I{C,2*S};
        z[2].l=max(z[2].l,11*S/10);
        z[3]={-S/2,S/2};
        search(z,k);
        printf("long edges %d boxes %lld depth %d\n",k,nodes,depth);fflush(stdout);
    }
}
