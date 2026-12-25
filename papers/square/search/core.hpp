#pragma once
// Integer checker for the subdivision proofs. This file neither links the
// search programs nor reads any of their summaries, node counts or bounds.
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>
#include <cmath>

namespace cert {
using Z = std::int64_t;
using Wide = __int128_t;
constexpr Z D = 300000000;
inline void require(bool test, const char* reason) {
    if (!test) throw std::runtime_error(reason);
}
constexpr Z sq(Z a) { return a*a; }

// Newton descent from a power of two above the root. No libm rounding.
inline Z root(Z a) {
    require(a >= 0, "negative radicand");
    if (a < 2) return a;
    const auto v = static_cast<std::uint64_t>(a);
    std::uint64_t r = 1ULL << ((65-__builtin_clzll(v))/2);
    for (;;) {
        const auto next = (r + v/r)/2;
        if (next >= r) break;
        r = next;
    }
    require(r*r <= v && v < (r+1)*(r+1), "invalid integer square root");
    return static_cast<Z>(r);
}
inline Z length(Z dx,Z dy) { return root(sq(dx)+sq(dy)); }
struct I {
    Z lo, hi;
    I flip() const { return {D-hi,D-lo}; }
    Z width() const { return hi-lo; }
};
inline I point(Z v) { return {v,v}; }
using Box = std::array<I,2>;
template<std::size_t N> using Boxes = std::array<Box,N>;

struct Reader {
    std::size_t offset = 0;
    unsigned byte() {
        require(offset < 32u*1024*1024, "proof exceeds 32 MiB limit");
        int c = std::cin.get();
        require(c != std::char_traits<char>::eof(), "unexpected end of certificate");
        ++offset;
        return static_cast<unsigned>(c);
    }
    unsigned word(int n) {
        unsigned v=0;
        for (int j=0;j<n;++j) v |= byte() << (8*j);
        return v;
    }
    void finish() const {
        require(std::cin.peek()==std::char_traits<char>::eof() &&
                std::cin.eof() && !std::cin.bad(), "trailing data or input failure");
    }
};

inline Z extent(I x,I y) { return std::max(x.hi-y.lo,y.hi-x.lo); }
inline Z gap(I x,I y) { return std::max({Z(0),x.lo-y.hi,y.lo-x.hi}); }

template<std::size_t N> Z lower_bound_sum(const Boxes<N>& a) {
    Z ans=0;
    for (std::size_t i=1;i<N;++i) for (std::size_t j=0;j<i;++j)
        ans += length(gap(a[i][0],a[j][0]),gap(a[i][1],a[j][1]));
    return ans;
}

// Build the bipartite relation from complete interval containment. Require
// a bijection, including if the target neighborhoods overlap.
template<std::size_t N> bool near(const Boxes<N>& b,const Boxes<N>& ref,Z radius) {
    for (unsigned g=0; g<8; ++g) {
        std::array<unsigned,N> edges{};
        std::size_t i=0;
        for (;i<N;++i) {
            I x=b[i][g&1],y=b[i][1-(g&1)];
            if (g&2) x=x.flip();
            if (g&4) y=y.flip();
            for (std::size_t j=0;j<N;++j)
                if (extent(x,ref[j][0])<=radius && extent(y,ref[j][1])<=radius)
                    edges[i] |= 1u<<j;
            if (!edges[i]) break;
        }
        if (i!=N) continue;
        auto match = [&](auto&& next,std::size_t at,unsigned used)->bool {
            if (at==N) return true;
            for (unsigned a=edges[at]&~used;a;a&=a-1)
                if (next(next,at+1,used|(a&-a))) return true;
            return false;
        };
        if (match(match,0,0)) return true;
    }
    return false;
}

// Retain the projection of both possible orders. If only one can realize
// the required gap, intersect both intervals with the forced half-spaces.
// The sweep order fixes the coordinates subsequently bisected by the proof.
template<std::size_t N> bool separate(Boxes<N>& b,Z min2) {
    for (int sweep=0;sweep<6;++sweep) {
        bool changed=false;
        for (std::size_t i=1;i<N;++i) for (std::size_t j=0;j<i;++j)
            for (unsigned k : {0u,1u}) {
                const Z need = min2 - sq(extent(b[i][1-k],b[j][1-k]));
                if (need<=0) continue;
                Z d = root(need);
                I& x=b[i][k]; I& y=b[j][k];
                bool xy=x.lo+d<=y.hi, yx=y.lo+d<=x.hi;
                if (!xy && !yx) return false;
                if (xy && yx) continue;
                I& left=xy?x:y; I& right=xy?y:x;
                Z end=std::min(left.hi,right.hi-d);
                Z start=std::max(right.lo,left.lo+d);
                changed |= end!=left.hi || start!=right.lo;
                left.hi=end;
                right.lo=start;
            }
        if (!changed) break;
    }
    return true;
}

template<std::size_t N> Z pair_upper(const Boxes<N>& b) {
    Z sum=0;
    for (std::size_t i=0;i<N;++i) for (std::size_t j=i+1;j<N;++j)
        sum += 1+length(extent(b[i][0],b[j][0]),extent(b[i][1],b[j][1]));
    return sum;
}

enum class Result { Keep, Again, Reject };
// Bound twice the sum by the sum of one-site convex functions. Compute all
// vertex caps before intersecting with a single edge-interpolation inequality.
template<std::size_t N> Result trim(Boxes<N>& b,Z threshold) {
    std::array<std::array<Z,2>,N> anchor;
    for (std::size_t i=0;i<N;++i) for (unsigned k : {0u,1u}) {
        I a=b[i][k];
        anchor[i][k] = a.lo+a.hi<D ? a.lo : a.hi;
    }
    std::array<std::array<Z,4>,N> caps{};
    std::array<Z,N> best{};
    Z total=0;
    for (std::size_t i=0;i<N;++i) {
        for (unsigned v=0;v<4;++v) {
            Z x=2*((v&1)?b[i][0].hi:b[i][0].lo)-anchor[i][0];
            Z y=2*((v&2)?b[i][1].hi:b[i][1].lo)-anchor[i][1];
            for (std::size_t j=0;j<N;++j) if (j!=i)
                caps[i][v]+=length(x-anchor[j][0],y-anchor[j][1])+1;
        }
        best[i]=*std::max_element(caps[i].begin(),caps[i].end());
        total+=best[i];
    }
    if (total<2*threshold) return Result::Reject;
    const Z spare=total-2*threshold;
    bool repeat=false;
    for (std::size_t i=0;i<N;++i) for (unsigned k : {0u,1u}) {
        I& a=b[i][k];
        const Z w=a.width();
        if (!w) continue;
        const auto& c=caps[i];
        const Z left=std::max(c[0],c[2-k]), right=std::max(c[1+k],c[3]);
        const Z loss=best[i]-std::min(left,right);
        if (loss<=spare) continue;
        // Round the discarded fraction down. The product is widened first.
        const Z remove=static_cast<Z>(Wide(w)*(loss-spare)/loss);
        if (left<right) a.lo+=remove;
        else a.hi-=remove;
        repeat |= 4*remove >= w;
    }
    return repeat ? Result::Again : Result::Keep;
}

enum class Method { Convex, Pairs, Terminal };
struct Counts { Z roots=0,nodes=0,spacing=0,score=0,nearby=0,excluded=0,parameter=0,axis=0; };
template<std::size_t N,class Band> struct Verifier {
    Reader& reader;
    int mode;
    Method method;
    Counts count{};

    void visit(Boxes<N> b,Z l,Z h,const Band& range,unsigned depth) {
        require(depth<=450,"excessive proof depth");
        ++count.nodes;
        const unsigned op=reader.byte();
        for (int pass=0;pass<5;++pass) {
            if (!separate(b,range.sep2)) {
                require(op=='S',"expected a spacing contradiction");
                ++count.spacing;
                return;
            }
            if (method==Method::Terminal) break;
            const Result result = method==Method::Convex ? trim(b,range.lower) :
                (pair_upper(b)<range.lower ? Result::Reject : Result::Keep);
            if (result==Result::Reject) {
                require(op=='L',"expected an objective contradiction");
                ++count.score;
                return;
            }
            if (result==Result::Keep) break;
        }
        if (op=='N' || op=='X') {
            require(range.accepts(static_cast<char>(op),b),"unproved neighborhood or exclusion");
            ++(op=='N' ? count.nearby : count.excluded);
        } else if (op=='T' || op=='A') {
            const Z m=op=='T' ? (l+h)/2 : reader.word(4);
            require(l<m && m<h,"non-interior parameter cut");
            ++count.parameter;
            visit(b,l,m,Band(l,m,mode),depth+1);
            visit(b,m,h,Band(m,h,mode),depth+1);
        } else {
            require(op<2*N,"unknown command or unjustified leaf");
            I& a=b[op/2][op%2];
            require(a.width()>=2,"degenerate coordinate bisection");
            const Z mid=a.lo+a.width()/2;
            ++count.axis;
            auto left=b;
            left[op/2][op%2].hi=mid;
            a.lo=mid;
            visit(left,l,h,range,depth+1);
            visit(b,l,h,range,depth+1);
        }
    }
};

template<std::size_t N,class Band>
void forest(Reader& in,const char* name,Z l,Z h,int mode,Method method) {
    constexpr unsigned cols=N==9?5:3, rows=N==9?4:3, cells=cols*rows;
    constexpr Z w=D/cols, v=D/rows;
    static_assert(D%cols==0 && D%rows==0);
    const Band initial(l,h,mode);
    require(l<h && sq(w)+sq(v)<initial.sep2,"grid diameter too large");
    Verifier<N,Band> checker{in,mode,method};
    auto& c=checker.count;
    // Distinct masks of the right cardinality + binomial count prove coverage.
    std::vector<bool> used(1u<<cells);
    unsigned number=1;
    for (unsigned i=1;i<=N;++i) number=number*(cells+1-i)/i;
    for (unsigned r=0;r<number;++r) {
        const unsigned mask=in.word(3);
        require(mask<used.size() && __builtin_popcount(mask)==int(N),"invalid root mask");
        require(!used[mask],"duplicate root");
        used[mask]=true;
        Boxes<N> b{};
        unsigned i=0;
        for (unsigned cell=0;cell<cells;++cell) if ((mask>>cell)&1) {
            const Z x=(cell%cols)*w, y=(cell/cols)*v;
            b[i++]={I{x,x+w},I{y,y+v}};
        }
        ++c.roots;
        checker.visit(b,l,h,initial,0);
    }
    require(c.nodes==c.roots+2*(c.parameter+c.axis) &&
            c.nodes==c.spacing+c.score+c.nearby+c.excluded+c.parameter+c.axis,
            "inconsistent proof tree");
    std::cout << name << " roots=" << c.roots << " nodes=" << c.nodes
              << " spacing=" << c.spacing << " score=" << c.score
              << " localized=" << c.nearby << " excluded=" << c.excluded
              << " parameter=" << c.parameter << " axis=" << c.axis << std::endl;
}
} // namespace cert
