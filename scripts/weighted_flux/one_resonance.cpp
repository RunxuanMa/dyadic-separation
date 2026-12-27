// Finite checks for the cuts on successively larger reached sets.
// All coordinates, interval comparisons and amplitude tests are integral.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Assertions are part of these checks
#endif

using Level = std::array<int, 3>;
struct Record { int p, q; };
constexpr Record records[] = {
    {1,0}, {1,1}, {2,3}, {3,5}, {7,12}, {11,19}, {26,45}
};

int floor_div(int a, int b) {
    int r = a/b;
    return r - (a%b < 0);
}

struct Index {
    int m, h, p, q;
    // N at a horizontal offset of sign/8 in the column index.
    // The inclined cut has equation 4*(j-h)+w=0 in label units,
    // where w is i-m-j+h reduced to [-m,m].
    int value(int i, int j, int sign) const {
        int sy = floor_div(j, 2*h);
        j -= sy*2*h;
        int w = 8*(i-m-j+h)+sign;
        w -= 16*m*floor_div(w+8*m,16*m);
        int b = p*m-q*h;
        int d = (j < h ? -1 : 0);
        if (std::abs(w) < 8*b)
            d = (32*(j-h)+w > 0 ? 0 : -1);
        int val = -(d+sy)*p;
        for (int l=0; l<q; ++l) {
            int a = 8*(i-j-m-b+h+2*h*(d-l))+sign;
            val += floor_div(a,16*m);
        }
        return val;
    }
};

struct Cell {
    int i, j, birth;
    Level y;
};

void grid(int m, int h, int radius, int parity) {
    assert(0 < 3*h*h-m*m && 3*h*h-m*m < m);
    std::vector<Cell> labels;
    for (int j=0; j<=2*h; ++j) {
        for (int i=(parity+j)%2; i<=2*m; i+=2) {
            int x=i-m, y=j-h;
            bool disk = 16*x*x+48*y*y <= 3*radius*radius;
            labels.push_back({i,j,disk?0:100, {4*y,2*x-2*y,-2*x-2*y}});
        }
    }
    std::cout << "m=" << m << ", k=" << 2*h << ", parity=" << parity
              << ", radius=" << radius << '\n';
    int zero=0, repeats=0, prev=-2;
    long long edges=0;
    for (int r=0; r<=10; ++r) {
        Level low{0,0,0}, high{0,0,0};
        std::array<std::vector<bool>, 3> lines;
        int offset=8*m;
        for (auto& row: lines) row.resize(2*offset+1);
        for (const Cell& c: labels) if (c.birth <= r) {
            for (int t=0; t<3; ++t) {
                low[t] = std::min(low[t],c.y[t]);
                high[t] = std::max(high[t],c.y[t]);
                lines[t][offset+c.y[t]]=true;
            }
        }
        if (high[0] >= 4*h) {
            assert(low[0]==-4*h && r>=3);
            break;
        }
        assert(-low[1]==high[1] && -low[2]==high[2] && high[1]==high[2]);
        int num=0;
        // The finite version compares W with p-q*k/(2m).
        while (num<7 && 2*(records[num].p*m-records[num].q*h)>=high[1]) ++num;
        assert(num<7);
        auto [p,q]=records[num];
        assert(p*m-q*h>0);
        bool repeat = (prev==num);
        if (repeat) {
            assert(num%2==1 && p%2 && q%2);
            ++repeats;
        }
        prev=num;
        if (q==0) ++zero;
        Index N{m,h,p,q};
        // Both horizontal perturbations, including crossings of the
        // period boundary for p=1,q=0.
        using Pair = std::array<int,2>;
        for (int sign: {-1,1}) {
            std::vector<Pair> a(2*m+1), b(2*m+1);
            std::vector<bool> ok(2*m+1), next(2*m+1);
            int last=0, changed=0;
            for (const Cell& c: labels) {
                int i=c.i, j=c.j;
                if (last!=j) {
                    last=j;
                    std::swap(a,b);
                    std::swap(ok,next);
                    std::fill(next.begin(),next.end(),false);
                }
                if (c.birth <= r) {
                    assert(i>0 && i<2*m && j>0 && j<2*h);
                    continue;
                }
                int x=N.value(i,j,sign), y=N.value(i,-j,sign);
                assert(x+N.value(-i,-j,-sign)==2*p-2*q-p*q);
                if (i==0 || i==2*m) {
                    int t=N.value(i,j,-sign)+N.value(i,-j,-sign);
                    assert(x+y+t==2*(2*p-2*q-p*q)+4*q*(i/(2*m)));
                }
                if (j==0 || j==2*h) assert(x-y==-2*p*(j/(2*h)));
                if (i>=2 && next[i-2]) {
                    assert(x>=b[i-2][0] && y>=b[i-2][1]);
                    changed += x>b[i-2][0] || y>b[i-2][1];
                    ++edges;
                }
                if (i>0 && ok[i-1]) {
                    assert(x==a[i-1][0] && 0<=y-a[i-1][1] && y-a[i-1][1]<=1);
                    ++edges;
                }
                if (i<2*m && ok[i+1]) {
                    assert(y==a[i+1][1] && 0<=a[i+1][0]-x && a[i+1][0]-x<=1);
                    ++edges;
                }
                b[i]={x,y};
                next[i]=true;
            }
            assert(changed>0);
        }
        std::cout << "  round " << r << "  B=" << high[1]
                  << "  (p,q)=(" << p << "," << q << ")" << (repeat?" repeated":"") << '\n';
        for (Cell& c: labels) if (c.birth>r) {
            int sum=0;
            for (int t=0; t<3; ++t) sum+=lines[t][offset+c.y[t]];
            if (sum>=2) c.birth=r+1;
        }
    }
    std::cout << "  " << edges << " edges, " << repeats << " repeats, "
              << zero << " zero slopes.\n";
}

int main() {
    for (int e: {0,1}) {
        grid(530,306,138,e);
        grid(627,362,154,e);
        grid(989,571,130,e);
    }
}
