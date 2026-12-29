// Integer certificate for a 10 by 12 packing avoiding one open rectangle.
// The 25 rows of polynomial coefficients below are part of this certificate.
// The bound is checked without an optimizer. See J120-two-rows-zh.md.
// Compile with g++ -O3 -std=c++17 -fopenmp and run with OMP_NUM_THREADS=3.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
#ifdef NDEBUG
#error Keep assertions enabled
#endif
using namespace std;
using Int=int64_t;
using Big=__int128_t;
constexpr Int unit=1000000, L=9643434, C=993500, D=803700;
constexpr Int W=L-9*C, H=L-11*D;
constexpr int scale=100000;
constexpr int m=832, n=2048;
static_assert(0<W && W<C && 0<H && H<D && 16<=m && m<=2048 && 16<=n && n<=4096);
static_assert(sizeof(int)==4);
using Poly=array<Int,9>;
const Poly dataG[5][5] = {
    {
        {405421, 687177, -49305, -140079, -598510, -172506, 188119, -499858, 45906},
        {-53158, -475033, 129042, -225171, 36709, -155771, 67878, -31516, 832407},
        {6017, -375514, -34050, -144599, 162292, -34752, 1826, -52482, 799585},
        {-40364, -241278, -55092, 8609, -197397, -8334, -76995, 147779, 339603},
        {20047, -129848, 54037, -60509, -235840, -15724, 84064, 17615, 38833},
    },
    {
        {180327, 921423, 37142, 40976, -260881, 14420, 188094, -378248, 249547},
        {-109604, 115317, -111237, -57424, -167229, 21302, -209952, 83625, 444732},
        {-59272, 84713, -69806, 61905, -6316, 16751, -119030, 157015, 503173},
        {48753, 148287, 40954, 22207, -103842, 12994, 38000, 113943, 101935},
        {57538, 130959, 4196, -18994, 54189, -41, 29952, -2012, 106858},
    },
    {
        {202670, 1203797, -34977, 137464, -132063, -60303, 65534, -202253, 194897},
        {-137366, 303577, -45588, -162633, -268336, 26768, -133643, 36303, 123756},
        {-71226, 96315, 56949, 7551, -126958, 32456, 51507, 107621, 215302},
        {81474, 122530, 23099, -27599, -55066, 1967, 23963, 20146, 52036},
        {27097, 80016, -24701, -7674, -26524, 5286, -4894, 6873, 37949},
    },
    {
        {265943, 1188416, 112029, 273782, -105364, -91713, 176638, -136331, 88876},
        {-67903, 495138, -49881, -115837, -206560, 18065, -133313, -13625, -33568},
        {-144557, 35506, 60556, -89320, -146673, 58181, 68838, 48249, 86618},
        {33583, 79411, -8907, -14180, -35440, 1148, -19880, -4199, 1180},
        {-408, 19252, -1589, -25236, -35121, 4134, 8312, 1067, 22131},
    },
    {
        {168019, 1169619, 43861, 324568, -33254, -104628, 197457, -48806, 31412},
        {-11313, 502449, 17252, -95410, -90123, 27021, -39059, -22885, -83061},
        {-51647, 98423, -9494, -153296, -38827, 12447, 54474, 39595, -1596},
        {-44591, 24330, 6738, -15314, -13679, 10538, -8106, 2499, 579},
        {17999, 15356, -6667, -1136, -11545, -370, -535, -916, -1680},
    },
};

Int up(Big a,Big b){
    assert(b>0 && -b*50000000<a && a<b*50000000);
    return a>=0 ? Int((a+b-1)/b) : Int(a/b);
}

// Coordinates in physical units. Floor of 10^8 times their square.
constexpr Int R=100000000;
Int square(int i,int a,int div,Int pitch,Int span){
    Int x=(2*i*pitch-L)*div+2*a*span, d=2*div*unit;
    return Int(Big(x)*x*R/(Big(d)*d));
}
// f upper bound in units of 1/scale. x,y are squared coordinates.
Int fUpper(Int x,Int y,int den){
    Big q=Big(1038388100)*(x+y+2)*R
          -1192616*(Big(x+y)*(x+y)+Big(4)*x*y);
    return up(q*scale,Big(den)*1000000000*R*R);
}
// G in the same units, at normalized coordinates x/m and y/n.
Int gUpper(const Poly& t, Int x, Int y,int sign){
    constexpr Int d=Int(m)*n;
    x*=n;y*=m;
    Big q=Big(x*t[0]+y*t[1])*d*d
          +(Big(x*x)*t[2]+Big(x*y)*t[3]+Big(y*y)*t[4])*d
          +Big(x*x)*(x*t[5]+y*t[6])+Big(y*y)*(x*t[7]+y*t[8]);
    return up(q*sign,Big(d)*d*d);
}
// Upper bound on the possible loss of an interior maximum when using
// corners. Only G can have negative pure second derivatives.
Int errorG(const Poly& t){
    return up(abs(t[2])+3*abs(t[5])+abs(t[6]),m*m)
          +up(abs(t[4])+3*abs(t[8])+abs(t[7]),n*n);
}
void build(int j,int top,int i,int *dst){
    int k=j+top;
    Poly t={};
    if(k)t=dataG[min(k,11-k)-1][min(i,9-i)];
    for(Int b:t)assert(abs(b)<=16*scale);
    int sign=(top && k<6)?-1:1;
    Int err=errorG(t);
    vector<Int> y(n+1),prev(n+1);
    for(int u=0;u<=n;u++)y[u]=square(k,u,n,D,H);
    for(int a=0;a<=m;a++){
        Int x=square(i,a,m,C,W);
        Int old=0,left=0;
        for(int u=0;u<=n;u++){
            Int z=fUpper(x,y[u],k?2:1)
                 +gUpper(t,(i<5?1:-1)*(2*a-m),(k<6?1:-1)*(2*u-n),sign);
            if(a && u){
                Int q=max({z,prev[u],old,left})+err;
                assert(abs(q)<200*scale);
                dst[(a-1)*n+u-1]=int(q);
            }
            old=prev[u];prev[u]=z;left=z;
        }
    }
}

// X/m is the largest possible horizontal distance in units of 10^-6.
// The variable h is a necessary lower bound on a vertical bin difference.
int gap(Int X){
    int h=0;
    while(h<n){
        Int Y=D*n+(h+1)*H;
        if(Big(X)*X*n*n+Big(Y)*Y*m*m>=Big(unit)*unit*m*m*n*n)break;
        h++;
    }
    return h;
}
int strip(int j){
    array<int,m> vert,diag;
    for(int d=0;d<m;d++){
        vert[d]=gap(W*(d+1));
        diag[d]=d?gap(C*m-W*(d-1)):0;
    }
    constexpr int miss=-1000000000,step=10*n;
    vector<int> fee(20*m*n);
    for(int i=0;i<10;i++)for(int t=0;t<2;t++)build(j,t,i,fee.data()+(2*i+t)*m*n);
    vector<int> plus(m*step,miss),minus(m*step,miss),base(m*10,miss),
          right(step),lower(step),cur(n);
    // Lexicographic order permits discarding all but the current frontier.
    for(int a=0;a<m;a++)for(int b=0;b<m;b++){
        int h=vert[abs(a-b)],g=diag[abs(a-b)];
        bool inc=b>=a;
        int* block=base.data()+max(a,b)*10;
        int* back=inc?lower.data():minus.data()+b*step;
        int* feed=inc?plus.data()+b*step:right.data();
        for(int i=0;i<10;i++){
            const int* cost=fee.data()+2*i*m*n;
            const int* p=inc?cost+a*n:cost+(b+m)*n;
            const int* q=inc?cost+(b+m)*n:cost+a*n;
            int* x=back+i*n;
            if(a==b){
                if(a)block[i]=max(block[i],block[i-10]);
                fill_n(x,n,i?block[i-1]:0);
            }else if(i){
                const int* last=feed+(i-1)*n+g;
                for(int u=0;u<n-g;u++)x[u]=max(x[u],last[u]);
            }
            int best=miss;
            fill_n(cur.data(),h,miss);
            if(inc){
                for(int z=h;z<n;z++){
                    best=max(best,x[z-h]+p[z-h]);
                    cur[z]=best+q[z];
                }
            }else{
                for(int z=h;z<n;z++){
                    best=max(best,x[z-h]+p[n-1-(z-h)]);
                    cur[z]=best+q[n-1-z];
                }
            }
            best=miss;
            int* y=feed+i*n;
            if(inc||b){
                for(int z=n-1;z>=0;z--){best=max(best,cur[z]);y[z]=max(y[z],best);}
            }else{
                for(int z=n-1;z>=0;z--){best=max(best,cur[z]);y[z]=best;}
            }
            block[i]=max(block[i],best);
        }
        if(a==b)copy_n(lower.data(),step,minus.data()+b*step);
    }
    return base.back();
}
int main(){
    array<int,6> bound;
    #pragma omp parallel for schedule(dynamic)
    for(int j=0;j<6;j++)bound[j]=strip(j);
    Int total=Int(120)*4979330-406020380;
    for(int j=0;j<6;j++){
        printf("strip %d   %d\n",j,bound[j]);
        total+=Int(bound[j])*(j==5?1:2);
    }
    printf("S <= %lld / %d\n",(long long)total,scale);
    assert(total==405835923);
}
