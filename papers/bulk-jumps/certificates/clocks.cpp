// Exact check for the row energy price certificate. No solver is used here.
// g++ -O2 -std=c++17 clocks.cpp -o /tmp/clocks && /tmp/clocks
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <deque>
#include <iostream>
#include <vector>

using Int = std::int64_t;
using Wide = __int128;
using std::min;
using std::max;
void require(bool ok, const char* what) {
    if (!ok) {
        std::cerr << "failed " << what << '\n';
        std::exit(1);
    }
}

constexpr int M = 160, H = M/2, K = 33173, J = 13;
constexpr Int target = 17320508078;
constexpr Int P[M+1] = {
    0, 1803570, 7214280, 16232130, 28857119, 45089249, 65186948,
    88213409, 115654603, 145766130, 180033959, 217908928, 259404497, 304157249,
    352938647, 404995648, 484464476, 518732305, 523998400, 533387374, 539873983,
    547589424, 563821554, 583919253, 606945714, 635722074, 664498435, 702373404,
    744352068, 798469502, 854485792, 912400941, 972214946, 1043423585, 1232959564,
    1246653142, 1291959219, 1310588475, 1312392045, 1334966201, 1379541347, 1426589202,
    1464367802, 1539813274, 1603159624, 1631935984, 1795601532, 2015382209, 2044158569,
    2056257113, 2058060683, 2063471393, 2075641892, 2109591531, 2114657714, 2132371978,
    2161148339, 2195416168, 2233291137, 2274786706, 2319539458, 2368320856, 2420377857,
    2499846685, 2534114514, 2562890874, 2574989418, 2580255513, 2589644487, 2596131096,
    2640008352, 2646852549, 2651104283, 2679880644, 2997808706, 3209311443, 3228289335,
    3301496659, 3388954223, 3404718420, 3692543783, 3980369147, 3982172717, 4036203607,
    4143973451, 4175776124, 4387278861, 4705206924, 4733983284, 4735786854, 4741197564,
    4750215414, 4762840403, 4779072533, 4799170232, 4822196693, 4850973054, 4885240883,
    4923115852, 4964611421, 5009364173, 5058145571, 5110202572, 5189671400, 5223939229,
    5252715589, 5265340578, 5267370658, 5273857267, 5281572708, 5297804838, 5317902537,
    5340928998, 5369705359, 5445459500, 5449558992, 5503676426, 5559692716, 5617607865,
    5677421870, 5748630509, 5938166488, 5966942848, 5997166143, 6025942503, 6044571759,
    6046375329, 6084748271, 6131796126, 6188188735, 6245020198, 6308366548, 6337142908,
    6500808456, 6720589133, 6749365493, 6778141853, 6790240397, 6792043967, 6797454677,
    6814798455, 6843574815, 6848640998, 6866355263, 6900623092, 6938498061, 6979993630,
    7024746382, 7073527780, 7125584781, 7205053609, 7239321438, 7268097798, 7296874158,
    7309499147, 7321597691, 7323627771, 7345215276, 7373991636, 7380835833, 7385087568
};
constexpr Int L[H+1] = {
    0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 101690492, 101690492, 101690492,
    101690492, 101690492, 101690492, 130753873, 130753873, 130753873, 130753873,
    130753873, 130753873, 130753873, 130753873, 130753873, 130753873, 130753873,
    130753873, 130753873, 884848608, 884848608, 884848608, 884848608, 884848608,
    884848608, 884848608, 1175435176, 1175435176, 1175435176, 1175435176, 1492291149,
    1492291149, 1492291149, 1492291149, 1492291149, 1492291149, 1938521858, 1938521858,
    1938521858, 1938521858, 2454443225, 2454443225, 2532447803, 2532447803, 2532447803,
    2532447803, 2532447803, 2532447803, 2560075681, 2614912433, 2614912433, 2614912433,
    2614912433, 2614912433, 2614912433, 2614912433, 2614912433, 2614912433, 2614912433,
    2614912433, 2614912433, 2614912433, 2614912433
};

Int Lc(int j) {
    require(0 <= j && j <= M, "L index");
    return L[min(j,H)];
}
Int W(int j) {
    require(0 <= j && j <= M, "W index");
    return P[j]+L[H]-Lc(M-j);
}
int square(int j) { return j*j; }
Int cost(int x, int y, int q) {
    // One first entry, q identical copies of the second.
    return W(x)+P[y]+max<Int>(0,Lc(y)-Lc(M-x))+(q-1)*W(y);
}
using Row = std::vector<Int>;
using Matrix = std::vector<Row>;
Int D(const Row& r, int energy) { return r[max(energy,0)]; }

void fill(int j, Matrix& whole, Matrix& frac) {
    const int b=square(j-1), a=square(j), d=a-b;
    const Int w0=W(j-1), w1=W(j);
    Row& u=whole[j];
    Row& v=frac[j];
    for (int e=1;e<=K;++e)
        u[e]=min(whole[j-1][e],w1+D(u,e-a));
    // At most one fractional entry. Round its price down.
    // e-b-r units of its interpolated energy are above the lower endpoint.
    std::deque<int> candidates;
    auto price = [&](int r) { return d*u[r]-(w1-w0)*r; };
    for (int e=0;e<=K;++e) {
        if (e>=1) v[e]=min(frac[j-1][e],w1+D(v,e-a));
        if (e<b) continue;
        int r=e-b;
        while (!candidates.empty() && price(candidates.back())>=price(r))
            candidates.pop_back();
        candidates.push_back(r);
        while (candidates.front()<e-a) candidates.pop_front();
        const int p=candidates.front();
        v[e]=min(v[e],u[p]+w0+(w1-w0)*(r-p)/d);
        require(0<=v[e] && v[e]<=u[e] && u[e]<=target, "DP range");
    }
}

long long segments=0, cuts=0;
void segment(const Row& r, int x0, int y0, int x1, int y1, int q) {
    ++segments;
    int a=square(x0)+q*square(y0), b=square(x1)+q*square(y1);
    Int u=cost(x0,y0,q), v=cost(x1,y1,q);
    if (a>b) { std::swap(a,b); std::swap(u,v); }
    require(u+D(r,K-a)>=target && v+D(r,K-b)>=target, "endpoints");
    if (a==b || v<=u || u>=target) return;
    for (int k=max(0,K-b+1);k<K-a;++k) {
        ++cuts;
        // Energy K-k in first two entries with multiplicities.
        require(Wide(u+r[k]-target)*(b-a)+Wide(v-u)*(K-k-a)>=0,
                "segment energy cut");
    }
}

int main() {
    static_assert(M==2*H && M<=200 && M*M<K && K<60000 && 1<=J && J<H);
    require(P[0]==0 && L[0]==0, "origin");
    for (int i=1;i<=M;++i) {
        require(P[i]>=P[i-1] && Lc(i)>=Lc(i-1), "monotonicity");
        for (int j=1;j<i;++j) require(P[i]>=P[j]+P[i-j], "superadditivity");
    }
    require(W(M)>0 && target<30000000000LL && W(M)<target, "price range");
    require(Wide(target)*target>Wide(3)*W(M)*W(M), "strict gap");
    for (int i=1;i<=J;++i)
        require((K-M*M)*P[i]>=(target-P[H])*square(i), "small second");
    Matrix whole(M+1,Row(K+1,target)), frac=whole;
    for (int j=0;j<=M;++j) whole[j][0]=frac[j][0]=0;
    for (int j=1;j<=M;++j) fill(j,whole,frac);
    require(frac[H][K]>=target, "all entries small");
    for (int j=J;j<=M;++j) {
        for (int i=max(H,j);i<=M;++i) {
            require(cost(i,j,1)+D(frac[j],K-square(i)-square(j))>=target,
                    "integer first two");
            if (i<M) segment(whole[j],i,j,i+1,j,1);
        }
        if (j==M) continue;
        for (int q=1;q<=(K+square(j)-1)/square(j);++q) {
            if ((q+1)*P[j]>=target) break;
            for (int i=max(H,j+1);i<=M;++i)
                segment(whole[j],i,j,i,j+1,q);
            if (j>=H) segment(whole[j],j,j,j+1,j+1,q);
            else segment(whole[j],M-j,j,M-j-1,j+1,q);
        }
    }
    std::cout<<"verified "<<K<<'/'<<square(M)<<", price "<<target
             <<", budget "<<W(M)<<", segments "<<segments
             <<", cuts "<<cuts<<'\n';
}
