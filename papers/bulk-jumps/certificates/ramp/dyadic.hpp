// Dyadic interval arithmetic with four partials. No floating point in the proof.
#pragma once
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <utility>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
namespace ramp {
using std::min;
using std::max;
using std::array;
using Z = int64_t;
using W = __int128_t;
constexpr int shift = 40;
constexpr Z one = Z(1)<<shift;
inline Z narrow(W v) {
    assert(-(W(1)<<60)<v && v<(W(1)<<60));
    return Z(v);
}
// Signed right shift is floor division in C++20.
inline Z floor_prod(W v) { return narrow(v>>shift); }
inline Z ceil_prod(W v) { return -floor_prod(-v); }
inline Z floor_div(W a, W b) {
    assert(b>0);
    return narrow(a>=0 ? a/b : -((-a+b-1)/b));
}
struct I {
    Z l=0,r=0;
    I()=default;
    I(int x) { l=r=narrow(W(x)*one); }
    I(Z lo,Z hi) : l(narrow(lo)),r(narrow(hi)) { assert(lo<=hi); }
    Z mag() const {return max(-l,r);}
    Z wid() const {return r-l;}
    I cut(I a,I b) const {return {max(l,a.l),min(r,b.r)};}
    I join(I b) const {return {min(l,b.l),max(r,b.r)};}
};
inline I rat(Z a,Z b) {
    W v=W(a)*one;
    return {floor_div(v,b),-floor_div(-v,b)};
}
inline I operator""_m(unsigned long long i) {return rat(i,1000);}
inline I pt(Z x) {return {x,x};}
inline I operator-(I x) {return {-x.r,-x.l};}
inline I operator+(I x,I y) {return {x.l+y.l,x.r+y.r};}
inline I operator-(I x,I y) {return {x.l-y.r,x.r-y.l};}
inline I operator*(I x,I y) {
    W a=W(x.l)*y.l,b=W(x.l)*y.r,c=W(x.r)*y.l,d=W(x.r)*y.r;
    return {floor_prod(min(min(a,b),min(c,d))),ceil_prod(max(max(a,b),max(c,d)))};
}
inline I sq(I x) {
    Z t=x.mag(),u=max(Z(0),max(x.l,-x.r));
    return {floor_prod(W(u)*u),ceil_prod(W(t)*t)};
}
inline I inv(I x) {
    assert(x.l>0);
    return {floor_div(W(one)*one,x.r),-floor_div(-W(one)*one,x.l)};
}
inline I pos(I x) {return {max(Z(0),x.l),max(Z(0),x.r)};}
inline I ab(I x) {return {max(Z(0),max(x.l,-x.r)),x.mag()};}
inline I upper(I x,I y) {return {max(x.l,y.l),max(x.r,y.r)};}
inline I clip(I x,I lo,I hi) {
    I z=upper(x,lo);
    return {min(z.l,hi.l),min(z.r,hi.r)};
}
inline Z isqrt(Z v) {
    assert(v>=0);
    if (!v) return 0;
    W n=W(v)*one;
    Z u=Z(1)<<((64-__builtin_clzll(v)+shift+1)/2);
    for (;;) {
        Z w=(u+Z(n/u))/2;
        if(w>=u) break;
        u=w;
    }
    assert(W(u)*u<=n && W(u+1)*(u+1)>n);
    return u;
}
inline I root(I a) {
    Z v=isqrt(a.r);
    return {isqrt(a.l),v+(W(v)*v!=W(a.r)*one)};
}
const I alpha=root(750_m), rt=2*alpha;
const I pi=rat(3141592653589LL,1000000000000LL).join(rat(3141592653590LL,1000000000000LL));
// Enclose sin(pi*v/one), cos(pi*v/one). Taylor through 17,
// omitted terms at most 1/18! < 2^-40 on [-1,1].
inline std::pair<I,I> sc(Z v) {
    assert(0<=v && v<=one);
    if(v==0) return {0,1};
    if(v==one/2) return {1,0};
    if(v==one) return {0,-1};
    int k=int((v+one/4)/(one/2));
    I x=pt(v-k*(one/2))*pi;
    assert(x.mag()<=one);
    I z=-sq(x),s=1,c=1;
    for(int i=16;i>0;i-=2) {
        s=1+z*s*rat(1,i*(i+1));
        c=1+z*c*rat(1,i*(i-1));
    }
    s=x*s+I(-1,1);
    c=c+I(-1,1);
    if(k==1) return {c,-s};
    if(k==2) return {-s,-c};
    return {s,c};
}
inline std::pair<I,I> sc(I x) {
    auto [s,c]=sc(x.l);
    if(x.l==x.r) return {s,c};
    auto [t,d]=sc(x.r);
    s=s.join(t);
    if(x.l<=one/2 && x.r>=one/2) s.r=max(s.r,one);
    return {s.cut(0,1),c.join(d).cut(-1,1)};
}

using Box=array<I,4>;
struct A {
    I x,c;
    Box d{};
    A()=default;
    explicit A(I u):x(u),c(u) {}
    A(I u,int i):x(u),c(pt((u.l+u.r)/2)) {
        assert((u.l+u.r)%2==0);
        d[i]=1;
    }
    A cut(I l,I r) const {
        A a=*this;
        a.x=x.cut(l,r);
        a.c=c.cut(l,r);
        return a;
    }
    Z low(Box const &b) const {
        Z l=c.l;
        for(int i=0;i<4;i++) l=narrow(W(l)-ceil_prod(W(b[i].wid()/2)*d[i].mag()));
        return max(l,x.l);
    }
};
inline A operator+(A a,const A& b) {
    a.x=a.x+b.x; a.c=a.c+b.c;
    for(int i=0;i<4;i++) a.d[i]=a.d[i]+b.d[i];
    return a;
}
inline A operator-(A a) {
    a.x=-a.x; a.c=-a.c;
    for(I& t:a.d) t=-t;
    return a;
}
inline A operator-(A a,const A& b) {return a+(-b);}
inline A operator*(const A& a,const A& b) {
    A z; z.x=a.x*b.x; z.c=a.c*b.c;
    for(int i=0;i<4;i++) z.d[i]=a.x*b.d[i]+a.d[i]*b.x;
    return z;
}
inline A operator+(A a,I b) {a.x=a.x+b; a.c=a.c+b; return a;}
inline A operator+(I a,A b) {return b+a;}
inline A operator-(A a,I b) {return a+(-b);}
inline A operator-(I a,A b) {return a+(-b);}
inline A operator*(A a,I b) {
    a.x=a.x*b; a.c=a.c*b;
    for(I& t:a.d) t=t*b;
    return a;
}
inline A operator*(I a,A b) {return b*a;}
inline A sq(A a) {
    for(I& t:a.d) t=2*a.x*t;
    a.x=sq(a.x); a.c=sq(a.c);
    return a;
}
inline A inv(A a) {
    a.x=inv(a.x); a.c=inv(a.c);
    I h=-sq(a.x);
    for(I& t:a.d) t=t*h;
    return a;
}
inline A root(A a) {
    a.x=root(a.x); a.c=root(a.c);
    I h=inv(2*a.x);
    for(I& t:a.d) t=t*h;
    return a;
}
inline A pos(A a) {
    if(a.x.l>=0) return a;
    if(a.x.r<=0) return A(0);
    a.x=pos(a.x); a.c=pos(a.c);
    for(I& t:a.d) t=t.join(0);
    return a;
}
inline A ab(A a) {
    if(a.x.l>=0) return a;
    if(a.x.r<=0) return -a;
    a.x=ab(a.x); a.c=ab(a.c);
    for(I& t:a.d) t=t.join(-t);
    return a;
}
inline A clip(A a,I l,I h) {
    if(a.x.l>=l.r && a.x.r<=h.l) return a;
    if(a.x.r<=l.l) return A(l);
    if(a.x.l>=h.r) return A(h);
    a.x=clip(a.x,l,h); a.c=clip(a.c,l,h);
    for(I& t:a.d) t=t.join(0);
    return a;
}
inline std::pair<A,A> sc(A a) {
    auto [s,c]=sc(a.x);
    auto [sm,cm]=sc(a.c);
    A b(s),d(c);
    b.c=sm; d.c=cm;
    for(int i=0;i<4;i++) {
        b.d[i]=pi*c*a.d[i];
        d.d[i]=-pi*s*a.d[i];
    }
    return {b,d};
}
} // namespace ramp
