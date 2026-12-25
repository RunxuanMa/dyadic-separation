// Exact global localization in the twelve-site problem.
// Compile with g++ -std=c++17 -O3 cover.cpp -o cover ; run ./cover
#include "bounds.h"
using namespace cover;
constexpr Z S2=109807621,S3=111866696,S4=112022542,S5=112085708,S6=112085739;
constexpr Z S7=114620818,S8=115690369,S9=115752966,S10=116225128,S11=116236058,T=116619037;
// Si=floor(D si) and T=floor(D T12) are isolated in the branch proofs.
// 0,1,2,4,3 correspond to VIII--XII. 9 is III or VII, 10 is IV,
// 11 is V, and 16 denotes row II. FIX2 and FIX5 designate fixed centres.
constexpr int FRAME=16,FIX2=20,FIX5=21;
struct Part {
    Z l,h;
    int a,b;
    Z R,R2;
};
constexpr Part runs[]={
   {START,109779000,FRAME,-1,300000,0},
   {109779000,109836000,FIX2,-1,7500000,0},
   {109836000,111855000,9,-1,300000,0},
   {111855000,S4+1,9,10,300000,300000},
   {S4,112084500,9,11,300000,300000},
   {112084500,112085790,9,FIX5,300000,750000},
   {112085790,S7+1,9,-1,300000,0},
   {S7,114651000,0,-1,450000,0},
   {114651000,115650000,0,-1,300000,0},
   {115650000,115698000,0,1,300000,60000},
   {115698000,115752000,1,-1,60000,0},
   {115752000,115758000,1,2,60000,60000},
   {115758000,116205000,2,-1,60000,0},
   {116205000,116226900,2,4,9000,9000},
   {116226900,S11+1,4,-1,9000,0},
   {S11,T+1,3,-1,300000,0},
   {T,T+1,3,-1,300000,0} // 16: feasibility only at the packing limit
};
int which;
constexpr int PACK=16;
Boxes refBox(int k,Z l,Z h){
    if(k==FIX2)return explicitBox(16,S2,S2+1);
    if(k==FIX5)return explicitBox(11,S5,S5+1);
    if(k>=9)return explicitBox(k,l,h);
    return enclose(k,l,h);
}
// Upper endpoint scores. Crossing slabs ([s4], [s7], [s11], T)
// are intersected with their true parameter intervals before use.
Candidate endpoint(Z t){
    int k=t<=S2?FRAME:t<=S3?9:t<=S4?10:t<=S5?11:t<=S7?9:
          t<=S8?0:t<=S9?1:t<=S10?2:t<=S11?4:3;
    Z l=t,h=t;
    // Scores for VI may use the feasible row VII even where it loses.
    // Clip right endpoints for the slabs ending at the listed thresholds.
    if(t==S4+1&&which==3){k=10;--l;}
    if(t==S7+1&&which==6){k=9;--l;}
    if(t==S11+1&&which==14){k=4;--l;}
    if(t==T+1){k=3;--l;}
    Candidate c; c.centers=refBox(k,l,h); c.score(); return c;
}
struct Range {
    Z l,h;
    Candidate left,right;
    Boxes refs[2]{};
    Range(Z low,Z high):l(low),h(high),left(endpoint(low)),right(endpoint(high)) {
       if(which==PACK)left.lower=right.lower=0;
       auto s=runs[which];
       if(s.a!=FRAME)refs[0]=refBox(s.a,l,h);
       if(s.b!=-1)refs[1]=refBox(s.b,l,h);
    }
};
bool spacing(Boxes& b,Z l) {
    for(int pass=0;pass<6;pass++){
        bool changed=false;
        for(int i=0;i<N;i++)for(int j=0;j<i;j++)for(int k=0;k<2;k++){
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
    Z penalty[N][2][2],total=0;
    Pt a[N];
    for(int i=0;i<N;i++)a[i]={b[i][0].anchor(),b[i][1].anchor()};
    for(int i=0;i<N;i++){
        Z l=2*b[i][0].lo-a[i][0],r=2*b[i][0].hi-a[i][0];
        Z u=2*b[i][1].lo-a[i][1],v=2*b[i][1].hi-a[i][1];
        Z lu=11,lv=11,ru=11,rv=11; // add one unit for each floored distance
        for(int j=0;j<N;j++)if(i!=j){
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
    for(int i=0;i<N;i++)for(int k=0;k<2;k++){
        Interval& x=b[i][k];
        Z w=x.width(),p=penalty[i][k][0],q=penalty[i][k][1];
        require(w>=0 && min(p,q)==0);
        if(!w)continue;
        // Linear interpolation between the two opposite edges.
        // slack < penalty <= 33D+11 in either product below.
        if(p>slack)x.lo=x.hi-(slack*w+p-1)/p;
        if(q>slack)x.hi=x.lo+(slack*w+q-1)/q;
        if(x.width()*4<=w*3)again=true;
    }
    return true;
}



// Possible contact rows. At a local maximum they span all 24 columns.
struct Bound {
    int cnt=0;
    int n[N]={};
    int mask[N]={};
};
Z gapmin(Interval a, Interval b){return max(Z(0),max(a.lo-b.hi,b.lo-a.hi));}
Z capped(Z a,Z v){return (a>v?root(sq(a)-sq(v))+1:0);}
bool reduce(Boxes& b, const Range& rg) {
    if(which==PACK)return spacing(b,rg.l); // no local maximality or rank required
    for(int step=0;step<6;step++) {
        if(!spacing(b,rg.l))return false;
        Bound A;
        for(int i=0;i<N;i++){
           for(Interval x:b[i]) A.n[i]+=(x.lo==0)+(x.hi==D);
           A.cnt+=A.n[i];
        }
        for(int i=0;i<N;i++)for(int j=0;j<i;j++) {
           Z x=gapmin(b[i][0],b[j][0]),y=gapmin(b[i][1],b[j][1]);
           if(sq(x)+sq(y)<=sq(rg.h)){
              ++A.cnt;++A.n[i];++A.n[j]; A.mask[i]|=1<<j;A.mask[j]|=1<<i;
           }
        }
        if(A.cnt<24)return false;
        for(int n:A.n) if(n<2)return false;
        bool changed=false;
        for(int i=0;i<N;i++) {
          bool must=(A.cnt==24||A.n[i]==2);
          if(must){
             for(auto&x:b[i])if(x.width()){
                if(x.lo==0){x.hi=0;changed=true;}
                else if(x.hi==D){x.lo=D;changed=true;}
             }
          }
          if(must)for(int f=A.mask[i];f;f&=f-1) {
             int j=__builtin_ctz(f);
             for(int k=0;k<2;k++) {
               Z v=gapmin(b[i][1-k],b[j][1-k]);
               if(v>rg.h)return false;
               Z r=capped(rg.h,v);
               auto&x=b[i][k];auto&y=b[j][k];
               if(x.lo<y.lo-r){x.lo=y.lo-r;changed=true;}
               if(x.hi>y.hi+r){x.hi=y.hi+r;changed=true;}
               if(y.lo<x.lo-r){y.lo=x.lo-r;changed=true;}
               if(y.hi>x.hi+r){y.hi=x.hi+r;changed=true;}
               if(x.lo>x.hi || y.lo>y.hi)return false;
             }
          }
          for(int k=0;k<2;k++) {
           auto&x=b[i][k];
           if(!x.width())continue;
           bool minus=x.hi<D/3,plus=x.lo>D-D/3;
           if(!minus&&!plus)continue;
           for(int f=A.mask[i];f;f&=f-1){
              auto&y=b[__builtin_ctz(f)][k];
              if(y.lo<x.hi)minus=false;
              if(y.hi>x.lo)plus=false;
           }
           if(!minus&&!plus)continue;
           // Conservative gradient lower bound in chosen direction.
           Z good=0,bad=0;
           for(int j=0;j<N;j++)if(i!=j){
             Z dx=minus?b[j][k].lo-x.hi:x.lo-b[j][k].hi;
             if(dx>0)good+=dx; else bad-=dx;
           }
           if(2*good*rg.l<=3*bad*D)continue;
           if(minus&&x.lo>0)return false;
           if(plus&&x.hi<D)return false;
           x.lo=x.hi=minus?0:D;
           changed=true;
          }
        }
        if(!changed)return true;
    }
    return true;
}

// Non-rigorous pivot choices only suggest non-negative integer weights.
// No inequalities decided by the simplex iterate are used to discard boxes.
struct Proposal {
  double a[96][26],*cost;
  int base[96],non[26],m=0,n=25;
  Proposal(){for(int j=0;j<n;j++)non[j]=j;}
  double* add(double rhs) {
      double* v=a[m];base[m]=m+n;++m;
      for(int j=0;j<=n;j++)v[j]=0;
      v[n]=rhs;
      return v;
  }
  bool pivot(int i,int j) {
      double v=a[i][j];
      if(!(std::abs(v)>1e-13))return false;
      v=1/v;
      for(int k=0;k<=n;k++)a[i][k]*=v;
      a[i][j]=v;
      for(int r=0;r<m;r++)if(r!=i&&a[r][j]!=0){
          double d=a[r][j];
          for(int k=0;k<=n;k++)a[r][k]-=d*a[i][k];
          a[r][j]=-d*v;
      }
      std::swap(base[i],non[j]);
      return true;
  }
  void run() {
     const int rows=m-1;
     int i=0;for(int r=1;r<rows;r++)if(a[r][n]<a[i][n])i=r;
     if(a[i][n]<0 && !pivot(i,n-1))return;
     for(int pass=0;pass<70;pass++){
        int j=-1;
        for(int k=0;k<n;k++)if(cost[k]<-1.e-7&&(j==-1||cost[k]<cost[j]))j=k;
        if(j==-1)return;
        int r0=-1;double best=1.e100;
        for(int r=0;r<rows;r++)if(a[r][j]>1.e-10){
           double score=a[r][n]/a[r][j];
           if(score<best){best=score;r0=r;}
        }
        if(r0==-1||!pivot(r0,j))return;
     }
  }
};
struct Row {
   int i,j;
   Z x,y,c,weight=0;
};
// A weighted upper bound on 2S. Return -1 to discard, 0 to keep, 1 if contracted.
int dual(Boxes& b,const Range&rg){
    // On [u,v] we use x^2 <= (u+v)x - uv. Each row gives a
    // nonnegative affine slack on the feasible portion of this node.
    constexpr Z L=1000000;
    Row row[66];int count=0;
    Proposal lp;
    for(int i=0;i<N;i++)for(int j=0;j<i;j++) {
       auto &X=b[i][0],&Y=b[i][1],&U=b[j][0],&V=b[j][1];
       if(sq(gapmin(X,U))+sq(gapmin(Y,V))>sq(rg.h))continue;
       Z x=X.lo-U.hi,X0=X.hi-U.lo,y=Y.lo-V.hi,Y0=Y.hi-V.lo;
       Z c=-x*X0-y*Y0-sq(rg.l);
       Z dx=x+X0,dy=y+Y0;
       row[count++]={i,j,dx,dy,c};
       auto r=lp.add(double(c+dx*(X.lo-U.lo)+dy*(Y.lo-V.lo))/D);
       r[2*i]=-(r[2*j]=double(dx)/D);r[2*i+1]=-(r[2*j+1]=double(dy)/D);
       r[24]=-1;
    }
    for(int i=0;i<24;i++)lp.add(b[i/2][i%2].width())[i]=1;
    auto z=lp.cost=lp.add(0);
    z[24]=100000;
    Z P[N][4];
    Pt a[N];for(int i=0;i<N;i++)a[i]={b[i][0].anchor(),b[i][1].anchor()};
    for(int i=0;i<N;i++){
        auto&X=b[i][0];auto&Y=b[i][1];
        Z l=2*X.lo-a[i][0],r=2*X.hi-a[i][0],u=2*Y.lo-a[i][1],v=2*Y.hi-a[i][1];
        auto p=P[i];std::fill(p,p+4,11);
        for(int j=0;j<N;j++)if(i!=j){
           p[0]+=norm(l-a[j][0],u-a[j][1]);p[1]+=norm(r-a[j][0],u-a[j][1]);
           p[2]+=norm(l-a[j][0],v-a[j][1]);p[3]+=norm(r-a[j][0],v-a[j][1]);
        }
        double d=(p[0]+p[3]-p[1]-p[2])/2.;
        z[2*i]=X.width()?-(p[1]-p[0]+d)/X.width():0;
        z[2*i+1]=Y.width()?-(p[2]-p[0]+d)/Y.width():0;
    }
    lp.run();
    for(int j=0;j<25;j++){
       int k=lp.non[j]-25;
       if(k>=0&&k<count && z[j]>0&&z[j]<1.e7)row[k].weight=Z(z[j]*L+.5);
    }
    // From here to return, all bounds are computed in signed integers.
    // The objective multiplier LD is positive and row weights lie in [0,10^13].
    using I=__int128_t;
    constexpr Z LD=L*D;
    I lin[N][2]={},slack=-I(2)*rg.right.lower*LD;
    for(int k=0;k<count;k++){
       auto [i,j,x,y,c,t]=row[k];
       if(!t)continue;
       require(0<t&&t<=10000000*L);
       lin[i][0]+=I(x)*t;lin[i][1]+=I(y)*t;
       lin[j][0]-=I(x)*t;lin[j][1]-=I(y)*t;
       slack+=I(c)*t;
    }
    I pen[N][2][2];
    for(int i=0;i<N;i++){
       auto X=b[i][0],Y=b[i][1];auto p=P[i];
       I ax=lin[i][0],ay=lin[i][1];
       I A=I(p[0])*LD+X.lo*ax+Y.lo*ay,B=I(p[1])*LD+X.hi*ax+Y.lo*ay;
       I C=I(p[2])*LD+X.lo*ax+Y.hi*ay,E=I(p[3])*LD+X.hi*ax+Y.hi*ay;
       I M=max(max(A,B),max(C,E));
       slack+=M;
       pen[i][0][0]=M-max(A,C);pen[i][0][1]=M-max(B,E);
       pen[i][1][0]=M-max(A,B);pen[i][1][1]=M-max(C,E);
    }
    if(slack<0)return -1;
    int changed=0;
    for(int i=0;i<N;i++)for(int k=0;k<2;k++){
       auto&r=b[i][k];auto w=r.width();if(!w)continue;
       I p=pen[i][k][0],q=pen[i][k][1];
       if(p>slack&&slack< (I(1)<<96))r.lo=r.hi-Z((slack*w+p-1)/p);
       if(q>slack&&slack< (I(1)<<96))r.hi=r.lo+Z((slack*w+q-1)/q);
       if(r.width()*4<=3*w)changed=1;
    }
    return changed;
}

bool frame(const Boxes& b,const Range& rg){
    Z zl=root(4*sq(rg.l)-sq(D-rg.l))/2, zh=root(4*sq(rg.h)-sq(D-rg.h))/2;
    constexpr Z R=300000;
    if(zh-zl>R*2+4)return false;
    // four independent sides
    int free=4095;
    auto fit=[&](int i, int g, int step)->int{
        Z x=0,X=0,y=0,Y=0;
        if(step==1){x=(D-rg.h)/2;X=(D-rg.l+1)/2;y=zl;Y=zh+1;}
        if(step==2){x=D-rg.h;X=D-rg.l;}
        if(i && step){Z tmp=x;x=D-X;X=D-tmp;}
        for(int j=0;j<g;j++){Z tmp=x, tmp2=X;x=D-Y;X=D-y;y=tmp;Y=tmp2;}
        for(int f=free;f;f&=f-1){
            int j=__builtin_ctz(f);
            if(b[j][0].lo>=X-R && b[j][0].hi<=x+R && b[j][1].lo>=Y-R && b[j][1].hi<=y+R)return 1<<j;
        }
        return 0;
    };
    for(int i=0;i<4;i++){
      int m=fit(0,i,0);if(!m)return false;free^=m;
      int f=free;
      bool ok=false;
      for(int flip=0;flip<2;flip++){
         free=f;int j=fit(flip,i,1);if(!j)continue;free^=j;
         int k=fit(flip,i,2);if(!k)continue;free^=k;ok=true;break;
      }
      if(!ok)return false;
    }
    return !free;
}

// Try a single square symmetry and permutation valid for the whole box.
bool fit(const Boxes& b,const Boxes& ref,Z r,Z slide){
    for(int g=0;g<8;g++){
        int mask=0;
        for(int i=0;i<N;i++){
            Interval x=b[i][g&1],y=b[i][1-(g&1)];
            if(g&2)x=x.flip();
            if(g&4)y=y.flip();
            int j=0;
            for(;j<N;j++){
                const auto &p=ref[j];
                Z dx=(j==0||j==6)?slide:r;
                if(x.lo>=p[0].hi-dx && x.hi<=p[0].lo+dx &&
                   y.lo>=p[1].hi-r && y.hi<=p[1].lo+r) break;
            }
            if(j==N)break;
            mask|=1<<j;
        }
        if(mask==4095)return true;
    }
    return false;
}
bool localized(const Boxes& b,const Range& rg){
    auto s=runs[which];
    if(s.a==FRAME)return frame(b,rg);
    if(fit(b,rg.refs[0],s.R,which==7?9000000:s.R))return true;
    return s.b!=-1 && fit(b,rg.refs[1],s.R2,s.R2);
}
Z roots=0,nodes=0,nearby=0,impossible=0,low=0,splitT=0,splitP=0;
int deepest=0;
void visit(Boxes b,const Range& rg,int depth) {
    require(depth<=300);
    ++nodes;
#ifdef TRACE
    if(nodes%200000==0)std::cerr<<nodes<<" roots="<<roots<<" "<<rg.l<<"/"<<rg.h<<" depth="<<depth<<" accepted="<<nearby<<std::endl;
#endif
    deepest=max(deepest,depth);
    for(int pass=0;pass<2;pass++){
        if(!reduce(b,rg)){++impossible;return;}
        bool again=false;
        // An upper endpoint candidate (clipped when crossing algebraic
        // thresholds) supplies a score floor throughout this node.
        if(which!=PACK&&!objective(b,rg.right.lower,again)){++low;return;}
        if(!again)break;
    }
    if(localized(b,rg)){++nearby;return;}
    if(depth>13) {
        int k=dual(b,rg);
        if(k<0){++low;return;}
        if(k>0){
           if(!reduce(b,rg)){++impossible;return;}
           if(localized(b,rg)){++nearby;return;}
        }
    }
    int index=-1,axis=-1; Z w=-1;
    for(int i=0;i<N;i++)for(int k=0;k<2;k++)if(b[i][k].width()>w){
        w=b[i][k].width(); index=i;axis=k;
    }
    // This test is just a choice of coordinate to split. Neither child is omitted.
    if(rg.h-rg.l>1 && (w<=100 || rg.left.lower-rg.right.lower>=2*w)){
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


int nx=5;
void enumerate(const Range& rg,Boxes& b,int n,int start,int mask) {
    if(n==N) {
        for(int g=1;g<(nx==4?8:4);g++){
            // Reflect in either midline and transpose only for a square grid.
            int image=0;
            for(int k=0;k<4*nx;k++)if(mask&(1<<k)){
                int x=k%nx,y=k/nx;
                if(g&1)x=nx-1-x;
                if(g&2)y=3-y;
                if(g&4)std::swap(x,y);
                image|=1<<(nx*y+x);
            }
            if(image<mask)return;
        }
        ++roots;visit(b,rg,0);return;
    }
    for(int k=start;k<=4*nx-(N-n);k++){
        int x=k%nx,y=k/nx;
        b[n][0]={x*(D/nx),(x+1)*(D/nx)};
        b[n][1]={y*(D/4),(y+1)*(D/4)};
        enumerate(rg,b,n+1,k+1,mask|(1<<k));
    }
}

int main(int argc,char**argv) {
    int nr=sizeof(runs)/sizeof(*runs);
    int start=0, stop=nr;
    if(argc>1){
        char* end=nullptr; long k=std::strtol(argv[1],&end,10);
        require(argc==2 && end!=argv[1] && *end==0 && 0<=k && k<nr);
        start=int(k);stop=start+1;
    }
    Z tot=0;
    for(which=start;which<stop;which++){
       roots=nodes=nearby=impossible=low=splitT=splitP=0;deepest=0;
       Z lo=runs[which].l,hi=runs[which].h;
       nx=sq(lo)>sq(D/4)*2?4:5;
       require(sq(D/nx)+sq(D/4)<sq(lo));
       Range all(lo,hi);Boxes boxes{};enumerate(all,boxes,0,0,0);
       require(nodes==roots+2*(splitT+splitP));
       require(impossible+low+nearby==roots+splitT+splitP);
       std::cout<<"slab "<<which<<" ["<<lo<<","<<hi<<"] roots="<<roots<<" nodes="<<nodes<<" depth="<<deepest
                <<" constraints="<<impossible<<" score="<<low<<" localized="<<nearby
                <<" split-t="<<splitT<<" split-p="<<splitP<<std::endl;
       tot+=nodes;
    }
    std::cout<<(argc>1?"Selected slab passed":"All slabs passed")<<"; nodes="<<tot<<std::endl;
}
