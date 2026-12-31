// Smoothed packing bound. See RampPacking.md in the proofs directory.
// g++ -std=c++20 -O3 median.cpp -o /tmp/median && /tmp/median
#include "dyadic.hpp"
namespace ramp {
template<class T> T P(T h) {return 303_m-933_m*h*sq(h)+40_m*pos(1-8*h);}
template<class T> T L(T h,T r) {
    return 389_m*sq(h)+1120_m*pos(h-500_m)+(r-1)*P(h);
}
template<class T> T penalty(T r,T co) {
    return pos(r-1400_m)*(3012_m*co+319_m*clip(co,-300_m,300_m));
}
template<class T> T R(T y) {return sq(y)*(1-sq(y))*(1-3*sq(y));}
template<class T> T core(T x,T y,T d) {
    T h=R(y);
    return x*(579_m*d-58_m*h+439_m*d*h);
}
template<class T> T B(T x,T y,T p,T r) {
    T z=r-1;
    return core(x,y,y*ab(1-sq(y)))+
        z*x*r*(147_m*ab(p-1)+158_m-425_m*z+252_m*z*y-84_m*y);
}
template<class T> T F(T p) {return root(1-750_m*sq(p));}
template<class T> T phi(T p) {return (2-p)*inv(3*(1-500_m*p+root((4-sq(p))*rat(1,12))));}
A C(A u,A p,A r) {
    if(p.x.l>=one) return A(0);
    A a=pos(1-p)*L(p,r);
    if(u.x.l>0) return a;
    if(u.x.r<0) return -a;
    a.x=a.x.join(-a.x);
    a.c=a.c.join(-a.c);
    for(I& d:a.d) d=d.join(-d);
    return a;
}
struct Cuts {
    Box b;
    Z size=-1;
    int axis=-1;
    bool changed=false;
    Cuts(Box const& q,A const& g,bool move):b(q) {
        for(int i=0;i<4;i++) {
            if(!q[i].wid()) continue;
            if(move && g.d[i].l>=0) {b[i].r=b[i].l; changed=true;continue;}
            if(move && g.d[i].r<=0) {b[i].l=b[i].r; changed=true;continue;}
            Z s=ceil_prod(W(q[i].wid())*((220_m).l+min(12*one,g.d[i].wid())));
            if(s>size) {size=s; axis=i;}
        }
    }
};
struct Count {
    Z calls=0;
    void step() {++calls;assert(calls<=50000000);}
    template<class T> void split(T check,Box b,int axis) {
        if(axis<0 || b[axis].wid()<(one>>20)) {
            for(I x:b) std::fprintf(stderr,"[%ld,%ld]/2^40 ",long(x.l),long(x.r));
            std::fprintf(stderr,"\n");
            std::abort();
        }
        I r=b[axis];
        Z m=(r.l+r.r)/2;
        b[axis].r=m;
        check(b);
        b[axis]={m,r.r};
        check(b);
    }
};
// All triangles, t=1 and t=q+1.
struct Global : Count {
    int k,j;
    Global(int kk,int jj):k(kk),j(jj) {}
    void run(Box const& Q) {
        step();
        if(j==4 && Q[0].r==0 && Q[2].r==0) return; // unit equilateral
        A d(Q[0],0),t(Q[1],1),z(Q[2],2),o(Q[3],3);
        A ang[3],co[3],r[3],x[3],y[3],h[3],b[3];
        A a=(2-d)*rat(1,6);
        ang[k]=a;
        ang[(k+1)%3]=(a+500_m*d*t).cut(rat(1,6),rat(2,3));
        ang[(k+2)%3]=(a+500_m*d*(1-t)).cut(rat(1,6),rat(2,3));
        A si=sc(a).first.cut(500_m,alpha);
        A rk=(1+z*(2*si-1)).cut(1,rt);
        A diameter=(rk*inv(si)).cut(inv(alpha),2);
        for(int i=0;i<3;i++) {
            auto [s,c]=sc(ang[i]);
            co[i]=c;
            r[i]=(i==k?rk:(diameter*s.cut(500_m,1)).cut(1,2));
        }
        bool aligned=j==1 && Q[0].l==one && ((k==0 && Q[1].r==0) || (k==1 && Q[1].l==one));
        if(aligned) {
            if(Q[3].l==one/2 && Q[3].r==one/2) return;
            r[0]=A(1); r[1]=A(1);
        }
        A lm=ang[2]*o,mh=ang[2]*(1-o),lh=(lm+ang[1]).cut(rat(1,6),rat(5,6));
        A dir[]={lm,mh,lh};
        for(int i=0;i<3;i++) {
            auto [s,c]=sc(dir[i]);
            x[i]=(i==1?-c:c);
            y[i]=s*inv(alpha);
            if(aligned && i!=2) {
                if(Q[3].l>=one*49/100 && Q[3].r<=one/2)
                    y[i]=(i==0?y[i].cut(0,1):y[i].cut(1,2));
                if(Q[3].l>=one/2 && Q[3].r<=one*51/100)
                    y[i]=(i==1?y[i].cut(0,1):y[i].cut(1,2));
            }
            h[i]=(r[i]*y[i]).cut(0,2*inv(alpha));
            b[i]=B(x[i],y[i],h[i],r[i]);
        }
        A u=r[0]*x[0],v=r[1]*x[1],w=r[2]*x[2];
        A p=h[0],q=h[1],s=h[2];
        A D=(r[0]*r[1]*r[2]*inv(diameter)*inv(alpha)).cut(1,5);
        A a1=b[0]-penalty(r[0],co[0]);
        A b23=b[1]-b[2]-penalty(r[1],co[1])-penalty(r[2],co[2]);
        A g;
        if(j==4) {
            g=D-1+a1+b23-1_m*(r[0]+r[1]+r[2]-3);
        } else {
            if(Q[3].r==0 && r[0].x.r<=(1010_m).l) return;
            if(Q[0].r==0 && Q[2].r==0 && q.x.r<=(50_m).l) return;
            if(r[0].x.r<=(1060_m).l && p.x.r<=(40_m).l && (q.x.l>=one || v.x.l>=0)) return;
            A gap=pos(1-q);
            if(q.x.l>=one) {
                g=u-1-v*p+a1;
            } else {
                A diff=C(v,q,r[1])-C(w,s,r[2]);
                if(p.x.r<=(150_m).l) g=u-1-v*p+a1+gap*(b23-u)+(1-gap)*diff;
                else g=D-1+a1+(1-gap)*diff+gap*b23-u*pos(q-1);
            }
        }
        if(g.low(Q)>=0) return;
        Cuts t1(Q,g,true);
        if(t1.changed) run(t1.b);
        else split([this](Box const& part){run(part);},Q,t1.axis);
    }
};

// s<=1. The two rectangles also contain triangles with R_circ>1.
// A monotone face is evaluated *without* any feasibility test.
struct Short : Count {
    int k,j;
    Short(int kk,int jj):k(kk),j(jj) {}
    bool point(Box const& Q,A& g,bool can_exclude) {
        if(k==1 && Q[0].l==one && Q[2].r==0) return true; // q=1, r1=1
        if(k==0 && Q[0].r==0 && Q[1].r==0 && Q[2].r==0 && Q[3].r==0) return true;
        A h(Q[0],0),t(Q[1],1),a(Q[2],2),b(Q[3],3);
        A c=(t*phi(h)).cut(0,424_m);
        A s=(1-(1-h)*c).cut(577_m,1);
        A p=k==0?h:((1-h)*(1-c)).cut(0,1);
        A q=k==0?((1-h)*(1-c)).cut(0,1):h;
        A u,v,w;
        if(k==0) {v=-F(q)-a; w=F(s)+b; u=w-v;}
        else {u=F(p)+a; w=-F(s)-b; v=w-u;}
        A x[]={u,v,w},y[]={p,q,s},r[3],co[3];
        for(int i=0;i<3;i++) r[i]=root(sq(x[i])+750_m*sq(y[i])).cut(1,5);
        A D=u*q-v*p;
        if(can_exclude && (r[k].x.l>2*one || D.x.r<one ||
              (r[0].x*r[1].x*r[2].x).l>(rt*D.x).r)) return true;
        co[0]=(v*w+750_m*q*s)*inv(r[1]*r[2]);
        co[1]=(u*w+750_m*p*s)*inv(r[0]*r[2]);
        co[2]=-(u*v+750_m*p*q)*inv(r[0]*r[1]);
        A bb[3],pen[3];
        for(int i=0;i<3;i++) {
            A ir=inv(r[i]);
            bb[i]=B(x[i]*ir,y[i]*ir,y[i],r[i]);
            pen[i]=penalty(r[i],co[i]);
        }
        A a1=bb[0]-pen[0],b23=bb[1]-bb[2]-pen[1]-pen[2];
        A l1=L(p,r[0]),l2=L(q,r[1]),l3=k==0?L(s,r[2]):-L(s,r[2]);
        A z=u-1+a1-(1-q)*l2+p*l1;
        A e=p*l1-s*l3;
        if(j==2) e=e-1+a1+b23;
        if(z.low(Q)>=0 && e.low(Q)>=0) return true;
        g=(k==0 ? (1-c)*z+c*e : q*z+(1-q)*c*e);
        return g.low(Q)>=0;
    }
    void run(Box const& Q) {
        step();
        A g,f;
        if(point(Q,g,true)) return;
        Cuts face(Q,g,true);
        if(face.changed && point(face.b,f,false)) return;
        split([this](Box const& part){run(part);},Q,Cuts(Q,g,false).axis);
    }
};

// Auxiliary inequalities for t=0 and the part s>=1 of t=1-p,q.
// The coordinates of each computation range over a closed unit square.
struct Aux : Count {
    int j;
    static constexpr int M=4096;
    array<Z,M+1> cost{};
    explicit Aux(int jj):j(jj) {
        for(int i=1;i<=M;i++) {
            I q=1-I((i-1)*(one/M),i*(one/M));
            cost[i]=max(cost[i-1],((1-q)*upper(L(q,I(1)),L(q,I(2)))).r);
        }
    }
    I maxcost(I p) const {return pt(cost[(p.r+one/M-1)/(one/M)]);}
    I loss(I r) const {return penalty(r,root(pos(1-250_m*sq(r))));}
    I kres(I r,I y) const {
        return 147_m*ab(r*y-1)+158_m-425_m*(r-1)+252_m*(r-1)*y-84_m*y;
    }
    I divided(I p) const {
        I a=1-sq(p);
        return -750_m*p*inv(1+F(p))+F(p)*(579_m*a-58_m*p*a*(1-3*sq(p))
            +439_m*a*R(p))+L(p,I(1));
    }
    I sec(I x) const {return 750_m*(2-x)*inv(500_m+F(1-x));}
    bool check(Box const& b) {
        I x=b[0],t=b[1];
        switch(j) {
        case 0: {
            I a=L(x,I(1)),c=L(x,I(2));
            return min(a.l,c.l)>=0 && (750_m*(1+x)*inv(F(x)+500_m)-upper(a,c)).l>=0
                && (579_m+439_m*R(x)-58_m*x*(1-3*sq(x))).l>=0;
        }
        case 1: {
            if(!x.r && !t.r) return true;
            A p(x,0),c=A(t,1)*phi(p);
            A s=(1-(1-p)*c).cut(577_m,1);
            A q=((1-p)*(1-c)).cut(0,1);
            A r=root(sq(F(s)+F(q))+750_m*sq(p));
            A g=L(p,A(1))+(r-1)*pos(P(p))-pos(-P(p))-c*L(s,A(1));
            if(g.low(b)>=0) return true;
            Cuts face(b,g,true);
            return face.changed && check(face.b);
        }
        case 2: {
            A p(x),r(1+400_m*t); r.d[1]=1;
            A u=root(sq(r)-750_m*sq(p)),y=(p*inv(r)).cut(0,1);
            A g=u-1+B(u*inv(r),y,p,r)+p*L(p,r);
            return g.d[1].l>=(700_m).r;
        }
        case 3: {
            I p=300_m+700_m*x;
            p=p.cut(0,1);
            return (p*divided(p)-maxcost(p)).l>=0;
        }
        case 4: {
            I p=x,r=(1400_m+600_m*t).cut(1,2);
            I u=root(sq(r)-750_m*sq(p)),y=p*inv(r);
            I w=u-1+B(u*inv(r),y,p,r)+p*L(p,r)-loss(r);
            return (w-upper(maxcost(p),L(p,r)-500_m)).l>=0;
        }
        case 5: {
            I p=300_m*x,q=1-t*p;
            I v=divided(p)-t*L(q,I(1));
            if(v.l>=0) return true;
            if(t.l<(550_m).r) return false;
            I s=1+p*(1-t);
            I r=root(sq(F(p)+F(s))+750_m*sq(q));
            I surplus=t*sec(t*p)-(1-t)*sec(-p*(1-t))+750_m*p*inv(1+F(p));
            return P(q).r<=0 && (v-t*P(q)*(r-1)).l>=0 &&
                   (v+700_m*F(p)*pos(surplus)).l>=0;
        }
        case 6: {
            I r=1+t;
            A q(x);
            q.d[0]=x*inv(r);
            A g=(1-q)*L(q,A(r,0));
            return g.d[0].r<=F(x*inv(r)).l;
        }
        case 7: {
            I r=1+t,y=1+x*(inv(alpha)-1);
            I a=1+r*F(x)*kres(r,x);
            I d=1-r*500_m*ab(kres(r,y));
            if(r.r>(1400_m).l && t.l==0) return false;
            I ratio=(r.r<=(1400_m).l ? I(0) :
                     loss(r)*inv(t));
            return min(a.l,d.l)>=ratio.r;
        }
        case 8: {
            A z((1+x)*rat(1,3)); z.d[0]=1; auto [s,c]=sc(z);
            A y=s*inv(alpha);
            A g=core(c,y,y*(sq(y)-1));
            return g.d[0].r<=(300_m*pi).l;
        }
        case 9: {
            if(x.l==one || x.r==0) return true;
            A q(x,0),f=F(q),p=f+500_m*q,u=750_m*q-500_m*f;
            A g=750_m*q*inv(1+f)+f-1-(1-q)*L(q,A(1))+core(u,p,p*(sq(p)-1));
            if(g.low(b)>=0) return true;
            Cuts face(b,g,true);
            return face.changed && check(face.b);
        }
        }
        std::abort();
    }
    void run(Box const& Q) {
        step();
        if(check(Q)) return;
        int axis=(j==0 || j==3 || j==8 || j==9 || Q[0].wid()>=Q[1].wid())?0:1;
        split([this](Box const& part){run(part);},Q,axis);
    }
};

// Unanchored half-plane, see FreeRamp.md.
struct Boundary : Count {
    int j;
    Boundary(int jj):j(jj) {}
    void run(Box const& box) {
        step();
        if(box[0].l==one && (box[1].r==0 || box[1].l==one)) return;
        A z(box[0],0),t(box[1],1);
        A r=2-sq(z);
        A c=(z*root(1-250_m*sq(z))).cut(0,alpha);
        A y=(t*c*inv(alpha)).cut(0,1),p=r*y;
        A x=F(y),u=r*x;
        A deficit=(r-1)+p*pos(1-p);
        A g;
        if(j==0) {
            g=2*u-1-pos(1-p)*(u+L(p,r));
        } else {
            A b=core(x,y,y*(1-sq(y)))+(r-1)*u*
                 (147_m*ab(p-1)+158_m-425_m*(r-1)+252_m*(r-1)*y-84_m*y);
            g=u*(1+p)-1-b-penalty(r,c);
        }
        g=g-100_m*deficit;
        if(g.low(box)>=0) return;
        Cuts f(box,g,true);
        if(f.changed) run(f.b);
        else split([this](Box const& b){run(b);},box,f.axis);
    }
};
} // namespace ramp

int main(int argc,char** argv) {
    using namespace ramp;
    Box Q{};
    for(I& x:Q) x=I(0,one);
    int task=0;
    auto test=[&](const char* label,int j,int k,auto& fn) {
        if(argc==1 || ++task==std::atoi(argv[1])) {
            std::printf("%s %d %d ... ",label,j,k);
            std::fflush(stdout);
            fn.run(Q);
            std::printf("%ld ok\n",long(fn.calls));
        }
    };
    for(int j=0;j<=9;j++) {Aux v(j);test("aux",j,0,v);}
    for(int j:{2,3}) for(int k=0;k<2;k++) {Short v(k,j);test("short",j,k,v);}
    for(int j:{1,4}) for(int k=0;k<3;k++) {Global v(k,j);test("all",j,k,v);}
    Q[2]=Q[3]=I(0);
    for(int j:{0,1}) {Boundary v(j);test("boundary",j,0,v);}
}
