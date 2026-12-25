#pragma once

// Geometry of the six-site leaves. See Online Resource 1, Section 2.
// The proof stream supplies the subdivision, not these model coordinates,
// derivative limits, transition brackets or tests on the final boxes.
namespace cert { namespace six {
using List = Boxes<6>;
constexpr Z m = D/1000;
constexpr Z d0 = 164575131;    // lower endpoint of the d_6 bracket
constexpr Z e0 = 175735931;    // lower endpoint of the e_6 bracket
constexpr Z alpha0 = 174567050;
constexpr Z rowVIend = 178529357;
constexpr Z packing = 180277564;
constexpr Z vFirst = 582*m;
constexpr Z ivLast = 5822*(D/10000);
constexpr Z transLast = 586*m;
constexpr Z bridgeStart = 595097*(D/1000000);
constexpr Z bridgeEnd = 595216*(D/1000000);
constexpr Z finalStart = 595210*(D/1000000);

inline I hull(I a,I b) { return {std::min(a.lo,b.lo),std::max(a.hi,b.hi)}; }
inline I radical(Z low,Z high) {
    require(low<=high && high>=0,"six: empty radical domain");
    return {root(std::max(Z(0),low)),root(high)+1};
}
inline I bcoord(I t) {
    return radical(D*(2*t.lo-D),D*(2*t.hi-D));
}
inline I side(I hyp,I leg) {
    require(leg.lo>=0 && hyp.lo>=0,"six: negative side");
    return radical(sq(hyp.lo)-sq(leg.hi),sq(hyp.hi)-sq(leg.lo));
}
inline I half(I x) { return {x.lo/2,(x.hi+1)/2}; }
inline I plus(I x,I y) { return {x.lo+y.lo,x.hi+y.hi}; }
inline I minus(I x,I y) { return {x.lo-y.hi,x.hi-y.lo}; }
inline I product(I x,I y) {
    require(x.lo>=0 && y.lo>=0,"six: signed interval product");
    return {(x.lo*y.lo)/D,(x.hi*y.hi+D-1)/D};
}
const I zero = point(0), unit = point(D), mid = point(D/2);
const Box O{zero,zero}, K{unit,zero}, Y{zero,unit}, Zed{unit,unit};

inline List second(I z) {
    return {O,K,Y,Zed,Box{mid,z},Box{mid,z.flip()}};
}
inline List fifth(I t) {
    const I b=bcoord(t);
    return {O,Box{t,zero},Box{unit,b},Zed,Box{t.flip(),unit},Box{zero,b.flip()}};
}

// For integer N,H, floor(D sqrt(N/(4H))) can be taken by doing the
// rational division before the root. All arguments are scaled squares.
// Clipping to zero is used where the bracket straddles a domain endpoint.
inline Z radius2(Z N,Z H) {
    require(H>0,"six: zero radius denominator");
    return static_cast<Z>((Wide(std::max(Z(0),N))*sq(D))/(4*Wide(H)));
}

inline Box fourthPoint(I t,I b,bool coarse) {
    I L=b.flip();
    Z low=std::max(Z(0),4*sq(t.lo)-sq(D)-sq(L.hi));
    Z high=4*sq(t.hi)-sq(D)-sq(L.lo);
    I r=radical(radius2(low,sq(D)+sq(L.hi)),radius2(high,sq(D)+sq(L.lo)));
    I x=minus(mid,product(L,r));
    I y=minus(half(plus(unit,b)),r);
    if(!coarse) return {x,y};

    // Match the deliberately coarser quotient used for score cuts.
    // The inclusion check is independent of its rounding convention.
    I outer{D*root(low)/(2*(length(D,L.hi)+1)),
            1+D*(root(high)+1)/(2*length(D,L.lo))};
    I X{D/2-1-L.hi*outer.hi/D,D/2-L.lo*outer.lo/D};
    I W=minus(half(plus(unit,b)),outer);
    require(X.lo<=x.lo && x.hi<=X.hi && W.lo<=y.lo && y.hi<=W.hi,
            "six: invalid row IV enclosure");
    return {X,W};
}

inline List threeFour(I t,bool coarse=false) {
    I b=bcoord(t);
    Box q{};
    if(t.lo<=alpha0) q={mid,side(t,mid).flip()};
    if(t.hi>alpha0) {
        auto other=fourthPoint(t,b,coarse);
        if(t.lo>alpha0) q=other;
        else for(int a:{0,1}) q[a]=hull(q[a],other[a]);
    }
    return {O,Box{t,zero},Box{unit,b},Zed,Y,q};
}

inline List sixth(I t,bool coarse=false) {
    I L=bcoord(t).flip(), c=side(t,L).flip();
    auto r2=[](Z v) { return radius2(3*sq(v)-sq(D),sq(D)+sq(v)); };
    I r=radical(r2(t.lo),r2(t.hi)+Z(coarse));
    Box q{plus(half(t),r),minus(mid,product(t,r))};
    return {O,Y,Box{t,unit},Box{unit,L},Box{c,zero},q};
}

inline Z middleFloor(Z u) {
    // At the true endpoint e_6 the interval [e0,e0+1] encloses t.
    Z bound=0;
    if(u<=ivLast) bound=lower_bound_sum(threeFour(point(u),true));
    if(u>=vFirst) {
        auto t=I{std::min(u,e0),u};
        bound=std::max(bound,lower_bound_sum(fifth(t)));
    }
    return bound;
}

inline Z finalFloor(Z u) {
    if(u==packing) {
        // v=w=h=1/3 and c=1/2 at the exact packing endpoint.
        I third=point(D/3);
        return lower_bound_sum(List{K,Zed,Box{third,zero},Box{third,unit},
                  Box{zero,mid},Box{third.flip(),mid}})-65;
    }
    // Direct enclosure of all four nested quantities. Independently
    // bound the error of the rounded coordinates chosen for the tree.
    I t=point(u), h=side(t,mid);
    I v=plus(h,h).flip();
    I c=side(t,v);
    I w=side(t,c.flip());
    require(h.width()<=1 && v.width()<=2 && c.width()<=3 && w.width()<=7,
            "six: row VIII rounding budget exceeded");
    List rounded{K,Zed,Box{point(v.hi),zero},Box{point(w.lo),unit},
                 Box{zero,point(c.lo)},Box{point(h.lo).flip(),mid}};
    return lower_bound_sum(rounded)-5*(1+2+3+7);
}

// Fixed boxes in the last three forests, recorded in thousandths.
inline I per(Z l,Z h) { return {l*m,h*m}; }
inline Box box(Z a,Z b,Z c,Z d) { return {per(a,b),per(c,d)}; }
const List bridge{
    box(0,20,0,20),box(0,20,940,1000),box(585,605,990,1000),
    box(990,1000,554,575),box(800,820,0,10),box(395,415,426,446)};
const List last{
    box(980,1000,0,20),box(980,1000,980,1000),box(270,365,0,20),
    box(270,365,980,1000),box(0,20,470,530),box(650,680,490,510)};

// For x in [a,b], sup{|x-c| : c in [b-D,a+D]} <= D, and conversely.
// Thus even fixed rectangles can use the certified matching routine.
inline List opposite(List target) {
    for(auto &p:target) for(auto &a:p) a=I{a.hi-D,a.lo+D};
    return target;
}
const List bridgeTest=opposite(bridge), lastTest=opposite(last);

// Derivatives are sums of signed cosines. Bound each extremal cosine
// directly by squaring and doing one exact rational division. No
// approximation of a distance in the denominator is needed.
constexpr Z scale=10000000;
inline Z cosineFloor(Z x,I transverse) {
    Z a=std::min(std::abs(transverse.lo),std::abs(transverse.hi));
    if(transverse.lo<=0 && 0<=transverse.hi) a=0;
    Z b=std::max(std::abs(transverse.lo),std::abs(transverse.hi));
    Z denom=sq(x)+sq(x<0?a:b);
    require(denom>0,"six: singular cosine");
    Wide numerator=Wide(sq(x))*sq(scale);
    Z mag=root(static_cast<Z>(numerator/denom));
    if(x>=0) return mag;
    return -mag-(Wide(sq(mag))*denom!=numerator);
}

using Bounds=std::array<int,12>;  // gradient limits in hundredths
inline void gradient(const List &X,const Bounds &lower,const Bounds &upper) {
    std::array<Z,12> lo{},hi{};
    for(std::size_t i=0;i<6;i++) for(std::size_t j=i+1;j<6;j++) {
        I delta[2]={minus(X[i][0],X[j][0]),minus(X[i][1],X[j][1])};
        require(delta[0].lo>0 || delta[0].hi<0 || delta[1].lo>0 || delta[1].hi<0,
                "six: gradient rectangles touch");
        for(int k:{0,1}) {
            Z a=cosineFloor(delta[k].lo,delta[1-k]);
            Z b=-cosineFloor(-delta[k].hi,delta[1-k]);
            lo[2*i+k]+=a; hi[2*i+k]+=b;
            lo[2*j+k]-=b; hi[2*j+k]-=a;
        }
    }
    for(std::size_t j=0;j<12;j++)
        require(lo[j]>lower[j]*(scale/100) && hi[j]<upper[j]*(scale/100),
                "six: derivative outside claimed bounds");
}

inline void derivativeChecks() {
    gradient({box(0,5,0,5),box(543,588,0,5),box(995,1000,306,411),
              box(995,1000,995,1000),box(0,5,995,1000),box(482,505,676,780)},
             {-350,-320,0,-400,300,-150,280,280,-350,270,-65,110},
             {-270,-270,60,-300,400,-80,350,350,-270,330,0,180});
    gradient({box(0,25,0,25),box(557,611,0,25),box(975,1000,379,440),
              box(975,1000,975,1000),box(389,443,975,1000),box(0,25,560,621)},
             {-350,-350,50,-380,300,-120,280,280,-120,300,-380,50},
             {-280,-280,120,-300,380,-50,350,350,-50,380,-300,120});
    // Thin strips covering the full VI interval, including its
    // decreasing right extension and the transposed-Q alternative.
    constexpr Z tick=D/10000;
    for(Z l=e0;l<rowVIend;l+=tick) {
        Z u=std::min(l+tick,rowVIend);
        List p=sixth({l,u});
        Z x=p[5][0].lo,c=p[4][0].lo;
        require(Wide(2)*x*c*D>Wide(sq(u))*(D+c),"six: row VI auxiliary inequality");
        auto area=[](List z,bool swapped) {
            if(swapped) std::swap(z[5][0],z[5][1]);
            for(auto &q:z) for(auto &i:q) {
                i.lo=std::max(Z(0),i.lo-12*tick);
                i.hi=std::min(D,i.hi+12*tick);
            }
            z[4][0].hi=std::min(D,z[4][0].hi+10*tick);
            Bounds lo{-400,-400,-400,280,0,300,300,0,210,-400,-110,-65};
            Bounds hi{-270,-270,-290,320,110,400,400,100,310,-280,-67,-40};
            if(swapped) {std::swap(lo[10],lo[11]); std::swap(hi[10],hi[11]);}
            gradient(z,lo,hi);
        };
        area(p,false);
        if(l<transLast) area(sixth({l,std::min(u,transLast)}),true);
    }
    // A coordinate derivative is a sum of five terms in [-1,1].
    // +/-600 denotes a side where only the opposite sign is needed.
    gradient(bridge,{-600,-600,-600,270,0,0,0,0,0,-600,-600,-70},
                    {0,0,0,600,600,600,600,70,240,0,0,0});
    gradient(last,{0,-600,0,0,-200,-600,-200,0,-600,-27,77,-25},
                  {600,0,600,600,0,0,0,600,0,27,600,25});
}

// Analytic input from Section 2: the score on each active model decreases
// towards the right, with the stated extensions at the ends. On the overlap
// the larger of two lower bounds is still a lower bound for the optimum.
constexpr Z oldLo=2257*(D/10000),oldHi=2258*(D/10000);
const List oldII=second({oldLo,oldHi});
const I eBracket{e0,e0+1};
const List oldV{O,Box{eBracket,zero},Box{unit,eBracket.flip()},
                Zed,Box{eBracket.flip(),unit},Box{zero,eBracket}};

enum Mode { Left, Middle, Right, Endpoint, Both, Final };
struct Band {
    Z sep2, lower;
    int stage;
    List first{}, secondChoice{};
    bool firstValid=true, secondValid=false;

    Band(Z l,Z h,int mode) : sep2(sq(l)),lower(0),stage(mode) {
        require(0<=l && l<h && h<=D,"six: invalid slab");
        I t{l,h};
        switch(stage) {
        case Left:
            require(h<=226*m,"six: row II domain");
            // This parameter is the inward displacement, not the spacing.
            sep2+=sq(D/2);
            first=second(t);
            lower=lower_bound_sum(second(point(h)));
            break;
        case Middle:
            require(d0<=l && h<=e0+1,"six: rows III-V domain");
            firstValid=h<=ivLast;
            secondValid=l>=vFirst;
            if(firstValid) first=threeFour(t);
            if(secondValid) secondChoice=fifth(t);
            lower=middleFloor(h);
            break;
        case Right:
            require(e0<=l && h<=rowVIend,"six: row VI domain");
            first=sixth(t);
            secondValid=h<=transLast;
            if(secondValid) {
                secondChoice=first;
                std::swap(secondChoice[5][0],secondChoice[5][1]);
            }
            lower=lower_bound_sum(sixth(point(h),true));
            break;
        case Endpoint:
            require(l==packing-1 && h==packing,"six: packing domain");
            break;
        case Both:
            require(bridgeStart<=l && h<=bridgeEnd,"six: bridge domain");
            lower=finalFloor(h);
            break;
        case Final:
            require(finalStart<=l && h<=packing,"six: final domain");
            lower=finalFloor(h);
            break;
        default: require(false,"six: invalid mode");
        }
    }

    bool accepts(char tag,const List& b) const {
        if(tag=='X') return (stage==Middle && near(b,oldII,D/5))
                         || (stage==Right && near(b,oldV,D/100));
        if(tag!='N') return false;
        if(stage==Left) return near(b,first,D/200);
        if(stage==Middle) return (firstValid && near(b,first,D/200))
                              || (secondValid && near(b,secondChoice,D/40));
        if(stage==Right) return near(b,first,D/1000)
                             || (secondValid && near(b,secondChoice,D/1000));
        return near(b,lastTest,D) || (stage==Both && near(b,bridgeTest,D));
    }
};

inline void endpoints() {
    static_assert(D==300000000 && D%6==0);
    require(2*sq(D/3)<sq(D/2),"six: separation within cells");
    require(sq(3*d0+D)<7*sq(D) && sq(3*(d0+1)+D)>7*sq(D)
            && 2*oldLo<=D-d0-1 && D-d0<=2*oldHi && oldHi<226*m,
            "six: row II endpoint");
    require(sq(2*D-e0)>2*sq(D) && sq(2*D-e0-1)<2*sq(D),
            "six: row V endpoint");
    require(4*sq(alpha0)<sq(D)+sq(D-bcoord(point(alpha0)).hi)
            && 4*sq(alpha0+1)>sq(D)+sq(D-bcoord(point(alpha0+1)).lo),
            "six: rows III-IV switch");
    auto cubic=[](Z t) {
        return Wide(9*t-3*D)*sq(t)+Wide(7*t-5*D)*sq(D);
    };
    require(bridgeStart<=rowVIend-1 && cubic(rowVIend-1)<0 && cubic(rowVIend)>0,
            "six: rows VI-VII switch");
    Z x=406*m;
    require((3*sq(x))%(2*D)==0,"six: inexact bridge coordinate");
    Z y=D-2*x+3*sq(x)/(2*D);
    require(sq(finalStart)<sq(x)+sq(y) && sq(x)+sq(y)<sq(bridgeEnd),
            "six: bridge coverage");
    require(36*sq(packing-1)<13*sq(D) && 36*sq(packing)>13*sq(D),
            "six: packing endpoint");
}

inline void run(Reader& in) {
    endpoints();
    derivativeChecks();
    forest<6,Band>(in,"six II",0,226*m,Left,Method::Convex);
    forest<6,Band>(in,"six III-V",d0,e0+1,Middle,Method::Convex);
    forest<6,Band>(in,"six VI",e0,rowVIend,Right,Method::Convex);
    forest<6,Band>(in,"six endpoint",packing-1,packing,Endpoint,Method::Terminal);
    forest<6,Band>(in,"six VII-VIII",bridgeStart,bridgeEnd,Both,Method::Pairs);
    forest<6,Band>(in,"six VIII",finalStart,packing,Final,Method::Pairs);
}
}} // namespace cert::six
