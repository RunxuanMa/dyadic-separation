// Integer enclosures of the change of support in MidpointTransition.md.
// Run with a C++17 compiler. All certificate decisions use integer arithmetic.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error "Run with assertions enabled"
#endif
using namespace std;
using I = int64_t;
using Big = __int128_t;
constexpr int M=768, P=100000, W=2*M+1;
static int dist0[W][W], dist1[W][W];
struct Box { int low, high; bool full; };
using Bounds = array<Box,M>;
struct Cell { int a,b,mult; I mid; };
vector<Cell> sure, maybe;
I weightCount;

int root(I n) {
    I x = sqrt(double(n));
    assert(0 <= x && x < 1000000000);
    while (x*x > n) --x;
    while ((x+1)*(x+1)<=n) ++x;
    assert(x*x<=n && n<(x+1)*(x+1));
    return int(x);
}
void build_distances() {
    for (int i=0;i<W;i++) for (int j=0;j<W;j++) {
        I a=I(i)*P, b=I(j)*P;
        dist0[i][j]=root(a*a+b*b);
        a+=P/2; b+=P/2;
        dist1[i][j]=root(a*a+b*b);
    }
}
// The orbit sum in units of 1/P. Use half-integer sources. The observer
// is at an integer node for sign tests and at a cell center for the norm.
template<bool center>
inline I kernel(int x, int y, int i, int j) {
    auto &d = center ? dist0 : dist1;
    auto near = [](int u,int v){return u<=v?v-u:u-v-int(!center);};
    int a=near(x,i), b=x+i+int(center), c=near(y,j), e=y+j+int(center);
    int f=near(x,j), g=x+j+int(center), h=near(y,i), k=y+i+int(center);
    return I(d[a][c])+d[a][e]+d[b][c]+d[b][e]
          +d[f][h]+d[f][k]+d[g][h]+d[g][k];
}
void classify(const Bounds &B) {
    sure.clear(); maybe.clear(); weightCount=0;
    for (int j=0;j<M;j++) {
        auto [l,u,all] = B[j];
        assert(j<=l && l<u && u<=M);
        for (int i=l;i<M;i++) {
            Cell S{i,j,i==j ? 1 : 2,kernel<false>(M,0,i,j)};
            if (all || i>=u) {
                sure.push_back(S);
                weightCount+=S.mult;
            } else maybe.push_back(S);
        }
    }
}
I sum_sure(int x,int y) {
    I s=0;
    for (auto [i,j,h,m] : sure) s+=h*(kernel<false>(x,y,i,j)-m);
    return s;
}
// Twice the integral, multiplied by P. Midpoint error on complete
// squares <= 2M before doubling. Optional pieces use a Lipschitz bound.
I error_sure() { return 4*I(M)*P+8*weightCount; }
I estimate(int x, int y, int sign) {
    I s=sign*sum_sure(x,y) - error_sure();
    for (auto [i,j,h,m] : maybe) {
        I diff=sign*(kernel<false>(x,y,i,j)-m);
        s+=h*min(I(0),diff-12*P-8);
    }
    return s;
}
Bounds refine(const Bounds &B) {
    classify(B);
    auto out=B;
    for (int j=0;j<M;j++) {
        auto [l,u,all]=B[j];
        if (all) continue;
        int a=l-1,b=u;
        while (b-a>1) {
            int x=(a+b)/2;
            if (estimate(x,j,1)>0) b=x;
            else a=x;
        }
        if (b==j) {
            out[j]={j,j+1,true};
            continue;
        }
        a=l; int c=b+1;
        while (c-a>1) {
            int x=(a+c)/2;
            if (estimate(x,j+1,-1)>0) a=x;
            else c=x;
        }
        out[j]={a,b,false};
    }
    return out;
}
I weight(int j) {return I(M)*M/16+I(j)*j*j/M;}
void contract(const Bounds &B) {
    const int k=M/12;
    double worst=0;
    int row=-1;
    for(int j=0;j<M;j++) {
        auto [l,u,all]=B[j];
        if(all) continue;
        assert(l>k);
        // Lower bound for 2 P k times the horizontal derivative at any
        // possible threshold, using convexity and y within one grid step.
        I slope=sum_sure(l,j)-sum_sure(l-k,j)-2*error_sure()-16*P*weightCount;
        assert(slope>0);
        for(int i=l;i<u;i++) {
            Big total=0;
            for(int v=0;v<M;v++) if (!B[v].full) {
                I mx=0;
                for(int h=B[v].low;h<B[v].high;h++) {
                    I diff=kernel<true>(i,j,h,v)-kernel<false>(M,0,h,v);
                    mx=max(mx,abs(diff)+17*P+8);
                }
                total+=Big(mx)*weight(v);
            }
            Big num=total*2*k, den=Big(slope)*weight(j);
            assert(num*100 < 68*den);
            if(double(num)/double(den)>worst) {
                worst=double(num)/double(den);
                row=j;
            }
        }
    }
    cout<<"contraction "<<worst<<" at "<<row<<endl;
}

// Exact rational trial polygon. Its accuracy follows from the checks below.
using Vec = array<I,M+1>;
Vec witness() {
    Vec v{};
    for (int j=0;j<=M;j++) v[j]=j*P;
    constexpr int start[] = {
        76800000, 76799972, 76799888, 76799749, 76799554, 76799303, 76798996, 76798634, 76798216,
        76797742, 76797212, 76796626, 76795985, 76795288, 76794535, 76793726, 76792862, 76791941,
        76790965, 76789933, 76788844, 76787700, 76786501, 76785245, 76783933, 76782565, 76781141,
        76779662, 76778126, 76776534, 76774886, 76773182, 76771422, 76769606, 76767734, 76765805,
        76763821, 76761780, 76759683, 76757529, 76755320, 76753053, 76750731, 76748352, 76745917,
        76743425, 76740877, 76738272, 76735611, 76732893, 76730118, 76727287, 76724399, 76721455,
        76718453, 76715395, 76712280, 76709108, 76705879, 76702593, 76699250, 76695850, 76692392,
        76688878, 76685306, 76681678, 76677992, 76674248, 76670447, 76666589, 76662673, 76658699,
        76654668, 76650580, 76646433, 76642229, 76637967, 76633647, 76629269, 76624833, 76620339,
        76615787, 76611177, 76606509, 76601782, 76596997, 76592153, 76587251, 76582290, 76577271,
        76572193, 76567056, 76561860, 76556606, 76551292, 76545920, 76540488, 76534997, 76529447,
        76523838, 76518169, 76512440, 76506652, 76500805, 76494897, 76488930, 76482903, 76476816,
        76470669, 76464461, 76458194, 76451866, 76445478, 76439029, 76432520, 76425950, 76419319,
        76412627, 76405875, 76399061, 76392186, 76385251, 76378253, 76371195, 76364075, 76356893,
        76349649, 76342344, 76334977, 76327548, 76320056, 76312503, 76304887, 76297208, 76289468,
        76281664, 76273798, 76265869, 76257877, 76249821, 76241703, 76233521, 76225276, 76216967,
        76208595, 76200159, 76191659, 76183095, 76174466, 76165774, 76157017, 76148195, 76139309,
        76130359, 76121343, 76112262, 76103116, 76093905, 76084628, 76075286, 76065878, 76056405,
        76046865, 76037260, 76027588, 76017849, 76008044, 75998173, 75988235, 75978230, 75968157,
        75958018, 75947811, 75937536, 75927194, 75916784, 75906306, 75895760, 75885146, 75874463,
        75863712, 75852892, 75842002, 75831044, 75820017, 75808920, 75797754, 75786517, 75775211,
        75763835, 75752389, 75740872, 75729285, 75717627, 75705898, 75694097, 75682226, 75670283,
        75658268, 75646182, 75634024, 75621793, 75609490, 75597114, 75584666, 75572145, 75559550,
        75546882, 75534141, 75521326, 75508437, 75495474, 75482437, 75469325, 75456138, 75442877,
        75429540, 75416128, 75402641, 75389077, 75375438, 75361723, 75347931, 75334062, 75320117,
        75306095, 75291995, 75277818, 75263563, 75249230, 75234820, 75220330, 75205762, 75191115,
        75176389, 75161584, 75146699, 75131735, 75116690, 75101565, 75086360, 75071073, 75055706,
        75040257, 75024727, 75009115, 74993421, 74977645, 74961786, 74945844, 74929820, 74913712,
        74897520, 74881244, 74864885, 74848440, 74831911, 74815298, 74798599, 74781814, 74764944,
        74747987, 74730944, 74713815, 74696598, 74679294, 74661903, 74644424, 74626857, 74609201,
        74591456, 74573623, 74555700, 74537687, 74519585, 74501392, 74483109, 74464734, 74446269,
        74427711, 74409062, 74390321, 74371487, 74352561, 74333541, 74314427, 74295220, 74275918,
        74256522, 74237031, 74217444, 74197762, 74177984, 74158110, 74138139, 74118071, 74097905,
        74077642, 74057280, 74036820, 74016261, 73995603, 73974845, 73953987, 73933029, 73911970,
        73890809, 73869547, 73848183, 73826716, 73805147, 73783474, 73761698, 73739818, 73717833,
        73695743, 73673548, 73651247, 73628840, 73606327, 73583706, 73560978, 73538142, 73515198,
        73492145, 73468982, 73445710, 73422328, 73398835, 73375231, 73351515, 73327687, 73303747,
        73279694, 73255527, 73231247, 73206851, 73182341, 73157716, 73132974, 73108116, 73083141,
        73058048, 73032838, 73007509, 72982061, 72956493, 72930805, 72904996, 72879067, 72853015,
        72826841, 72800544, 72774124, 72747580, 72720911, 72694118, 72667198, 72640152, 72612980,
        72585679, 72558251, 72530694, 72503008, 72475192, 72447245, 72419167, 72390958, 72362616,
        72334141, 72305532, 72276790, 72247912, 72218898, 72189748, 72160462, 72131037, 72101475,
        72071773, 72041932, 72011950, 71981827, 71951563, 71921156, 71890606, 71859912, 71829073,
        71798088, 71766958, 71735681, 71704256, 71672682, 71640960, 71609087, 71577064, 71544889,
        71512562, 71480081, 71447447, 71414658, 71381713, 71348612, 71315354, 71281938, 71248362,
        71214627, 71180731, 71146674, 71112454, 71078071, 71043523, 71008810, 70973932, 70938886,
        70903673, 70868290, 70832738, 70797015, 70761121, 70725053, 70688812, 70652397, 70615805,
        70579037, 70542092, 70504967, 70467663, 70430178, 70392511, 70354662, 70316628, 70278409,
        70240004, 70201412, 70162631, 70123661, 70084500, 70045147, 70005602, 69965862, 69925927,
        69885795, 69845466, 69804937, 69764209, 69723279, 69682146, 69640810, 69599268, 69557520,
        69515564, 69473399, 69431023, 69388436, 69345636, 69302621, 69259390, 69215943, 69172276,
        69128389, 69084281, 69039950, 68995395, 68950613, 68905605, 68860367, 68814899, 68769199,
        68723265, 68677097, 68630692, 68584048, 68537165, 68490040, 68442672, 68395059, 68347199,
        68299092, 68250734, 68202125, 68153262, 68104144, 68054769, 68005136, 67955241, 67905084,
        67854663, 67803975, 67753019, 67701793, 67650295, 67598523, 67546475, 67494149, 67441542,
        67388654, 67335481, 67282022, 67228274, 67174236, 67119905, 67065279, 67010355, 66955132,
        66899608, 66843779, 66787644, 66731199, 66674444, 66617375, 66559991, 66502287, 66444263,
        66385915, 66327242, 66268239, 66208906, 66149238, 66089234, 66028891, 65968206, 65907176,
        65845798, 65784071, 65721990, 65659553, 65596757, 65533598, 65470075, 65406184, 65341922,
        65277285, 65212271, 65146877, 65081099, 65014934, 64948378, 64881429, 64814082, 64746336,
        64678185, 64609626, 64540657, 64471273, 64401471, 64331247, 64260597, 64189518, 64118005,
        64046055, 63973664, 63900828, 63827543, 63753805, 63679609, 63604952, 63529830, 63454237,
        63378170, 63301624, 63224595, 63147078, 63069068, 62990562, 62911555, 62832041, 62752015,
        62671474, 62590412, 62508823, 62426704, 62344048, 62260851, 62177107, 62092811, 62007958,
        61922542, 61836558, 61749999, 61662861, 61575138, 61486823, 61397911, 61308396, 61218272,
        61127532, 61036171, 60944183, 60851561, 60758298, 60664389, 60569826, 60474602, 60378712,
        60282148, 60184904, 60086972, 59988346, 59889020,
    };
    copy(begin(start),end(start),v.begin());
    return v;
}
// Floor of twice P times the area to the right of a linear segment.
I occupancy(int i, I p, I q) {
    if(p>q) swap(p,q);
    I a=I(i)*P, b=a+P;
    if (q<=a) return 2*P;
    if (p>=b) return 0;
    assert(q-p<=P);
    if (p<a) return 2*P-((q-a)*(q-a)+q-p-1)/(q-p);
    if (q>b) return (b-p)*(b-p)/(q-p);
    return 2*b-p-q;
}
I point_kernel(I X, int y, int i, int j) {
    I out=0;
    for (int s:{1,-1}) for (int t:{1,-1}) {
        I a=I(i)*P+P/2, b=I(j)*P+P/2;
        for(int h=0;h<2;h++) {
            I dx=X-s*a,dy=I(y)*P-t*b;
            out+=root(dx*dx+dy*dy);
            swap(a,b);
        }
    }
    return out;
}

void tighten(const Bounds &B) {
    constexpr int k=M/12;
    I poly=0;
    auto x=witness();
    for(int j=0;j<M;j++) poly+=x[j]+x[j+1]-(2*j+1)*P;
    assert((I(M)*M*P-poly)*10 < 2*I(M)*M*P);
    Vec g=witness(),slope{},res{},maxK{},U{};
    vector<Vec> lips(M);
    for(int j=0;j<M;j++){
        auto [l,u,all]=B[j];
        assert(l*P<=g[j] && g[j]<=u*P && l*P<=g[j+1] && g[j+1]<=u*P);
        assert(abs(g[j+1]-g[j])<=P);
        if(all) {
            assert(g[j]==j*P && g[j+1]==(j+1)*P);
            continue;
        }
        U[j]=I(u-l)*P;
        slope[j]=sum_sure(l,j)-sum_sure(l-k,j)-2*error_sure()-16*P*weightCount;
        assert(slope[j]>0);
        I val=0, err=8*weightCount+2*P*M;
        for(auto [i,v,h,m] : sure)
            val+=h*(point_kernel(g[j],j,i,v)-m);
        for(auto [i,v,h,m] : maybe) {
            I diff=point_kernel(g[j],j,i,v)-m;
            I occ=occupancy(i,g[v],g[v+1]);
            assert(0<=occ && occ<=h*P);
            val+=occ*diff/P;
            if (occ==h*P)
                err+=8*h;
            else
                err+=12*(occ+1)+(8*(occ+1)+P-1)/P+8*M+2;
            lips[j][v]=max(lips[j][v],abs(diff)+12*P+8);
            maxK[j]=max(maxK[j],lips[j][v]);
        }
        res[j]=err+(g[j]==j*P ? max(I(0),-val) : abs(val));
    }
    assert(g[0]==M*P && g[M]==M*P);
    U[0]=0;
    for(int it=0;it<24;it++) {
        Vec next=U;
        for(int j=1;j<M;j++) if(!B[j].full) {
            Big v=Big(res[j])*P+Big(3*P/4)*maxK[j];
            for(int h=0;h<M;h++) v+=Big(lips[j][h])*(U[h]+U[h+1]);
            Big q=(k*v+slope[j]-1)/slope[j];
            if(q<next[j]) next[j]=I(q);
        }
        U=next;
    }
    I S=I(M)*M*P, E=3*P/4;
    for(int j=0;j<M;j++) {
        S-=g[j]+g[j+1]-(2*j+1)*P;
        E+=U[j]+U[j+1];
    }
    I den=I(M)*M*P;
    assert(S-E==8215993768LL && S+E==8249090796LL && den==58982400000LL);
    assert(100000*(S-E)>13929*den && 100000*(S+E)<13986*den);
    cout<<"A*: ["<<S-E<<", "<<S+E<<"] / "<<den<<" "<<double(S-E)/den<<" "<<double(S+E)/den<<endl;
}

int main(){
    build_distances();
    Bounds B;
    for(int j=0;j<M;j++){
        int u=j;
        while(u<M && 25*(j*j+u*u)<36*M*M) ++u;
        B[j]={max(j,M-j-1),max(j+1,u),u==j};
    }
    for(int it=0;it<12;it++) {
        B=refine(B);
        classify(B);
        I up=weightCount;
        for(auto s:maybe) up+=s.mult;
        cout<<it<<" "<<weightCount<<" "<<up<<" "<<maybe.size()<<" "<<double(weightCount)/(M*M)<<" "<<double(up)/(M*M)<<endl;
    }
    assert(weightCount==80858 && maybe.size()==1593);
    contract(B);
    tighten(B);
}
