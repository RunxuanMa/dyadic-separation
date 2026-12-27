// Exact box proof of the load inequality in papers/paths/NineLoads.md.
// c++ -std=c++17 -O3 -Wall -Wextra nine_loads.cpp -o /tmp/nine && /tmp/nine
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;

using Int = int64_t;
constexpr int M = 9, W = 65536;
constexpr Int U = Int(W)*W;
using IVec = array<int,M>;
using Vec = array<Int,M>;

struct Rule {
    int K, n, rem;
    IVec cost;
    vector<vector<int>> options;

    void append(int i, int budget, vector<int>& p) {
        if (i == n || budget < cost[n-1]) {
            // The last entry is K minus the charge in the bin.
            p.push_back(budget+1);
            options.push_back(p);
            p.pop_back();
            return;
        }
        for (int l = 0; l <= min(2, budget/cost[i]); ++l) {
            p.insert(p.end(), l, i);
            append(i+1, budget-l*cost[i], p);
            p.resize(p.size()-l);
        }
    }
    Int bound(const Vec& x, Int tail, Int old) const {
        Int m = 0;
        for (const auto& v : options) {
            Int w = (2*v.back()*tail+rem-1)/rem;
            for (size_t i = 1; i < v.size(); ++i) w += x[v[i-1]];
            if (w >= old) return old;
            m = max(m,w);
        }
        return m;
    }
};

vector<Rule> rules[2];
void generate(int j, int i, int budget, Rule& r) {
    if (i) {
        r.n = i;
        r.rem = budget+1;
        vector<int> p;
        r.options.clear();
        r.append(0,r.K-1,p);
        rules[j].push_back(r);
    }
    if (i == M) return;
    for (int l = 1; l <= min(i ? r.cost[i-1] : r.K, budget/2); ++l) {
        r.cost[i] = l;
        generate(j,i+1,budget-2*l,r);
    }
}

// Can count bins reach need using a nonincreasing list of weights?
bool covers(const Int* v, int len, int count, Int need) {
    if (need <= 0) return true;
    if (len < count || accumulate(v,v+len,Int(0)) < count*need) return false;
    if (count == 1) return true;
    if (v[0] >= need) return covers(v+1,len-1,count-1,need);
    Int rest[12];
    for (int pick = 2; pick < (1<<len); pick += 2) {
        Int load = v[0], last = 0;
        int k = 0;
        for (int h = 1; h < len; ++h) {
            if ((pick>>h)&1) {
                load += v[h];
                last = v[h];
            } else rest[k++] = v[h];
        }
        if (load >= need && load-last < need && covers(rest,k,count-1,need))
            return true;
    }
    return false;
}

Int nodes = 0, leaves[3] = {};
int depth = 0;

struct Box {
    IVec lo, hi;
    Vec x;
    array<Int,M+1> tail;

    bool possible() {
        const int sum = accumulate(lo.begin(),lo.end(),0);
        int cap = 3*W - max(0,lo[2]+lo[3]-W);
        if (sum > cap || lo[1]+lo[2]+lo[3]+lo[4] > 2*W) return false;

        // Five primary entries, two ranges for the outer sum.
        if (3*W-sum < lo[4]) {
            const Int A = U/(W+lo[0]);
            const Int B = A+U/(W+lo[1]);
            const Int m = W-lo[3], zmin = max(0,lo[3]+lo[4]-2*(3*W-sum));
            const Int zmax = (U+B-1)/B;
            const Int t = accumulate(lo.begin(),lo.begin()+5,0);
            auto end = [&](Int z) {
                return A*m*(z-m)+B*z*(W-z)+U*(t-3*W);
            };
            const Int other = U*(t-2*W-lo[2]-lo[4])+A*lo[2]*lo[4];
            if (other > 0 && (zmin >= zmax || min(end(zmin),end(zmax)) > 0))
                return false;
        }

        // Two losses from the largest roots.
        const Int m = min(hi[2],W-lo[3]);
        int loss = 0;
        for (int j = 0; j < 2; ++j)
            if (lo[j] > m)
                loss += (lo[j]-m)*max(Int(lo[j]),2*m)/(4*lo[j]);
        cap = min(cap,3*W-loss);
        if (sum > cap) return false;
        for (int i = 0; i < M; ++i) {
            int free = cap-sum;
            for (int j = i; j >= 0; --j) {
                free += lo[j];
                hi[i] = min(hi[i],free/(i-j+1));
            }
        }

        const Int twice = lo[0]+lo[1];
        if (10*twice >= 19*W) return false; // analytic last region
        if (twice*twice > 3*U) {
            // Ceiling of W sigma by exact integer comparisons.
            int l = 0, r = W/2;
            while (l < r) {
                int h = (l+r)/2;
                if (Int(W-2*h)*(W-2*h) <= twice*twice-3*U) r = h;
                else l = h+1;
            }
            hi[3] = min(hi[3],r);
        }
        for (int i = 0; i < M; ++i) {
            if (i) hi[i] = min(hi[i],hi[i-1]);
            if (hi[i] < lo[i]) return false;
            x[i] = Int(hi[i])*hi[i];
        }
        for (int k = 0; k <= M; ++k) {
            int spare = cap-sum;
            Int t = 0;
            for (int j = k; j < M; ++j) {
                int add = min(spare,hi[j]-lo[j]);
                t += Int(lo[j]+add)*(lo[j]+add);
                spare -= add;
            }
            Int u = hi[M-1];
            if (u) t += (spare/u)*u*u+(spare%u)*(spare%u);
            tail[k] = t;
        }
        return true;
    }

    int certify() const {
        Int a = (2*tail[0]+4)/5, b = (2*tail[0]+8)/9;
        if (100*a+123*b < 100*U) return 1;
        // Move useful rules earlier for later boxes. Every rule bounds
        // separately, so neither the order nor the list is part of the data.
        for (size_t i = 0; i < max(rules[0].size(),rules[1].size()); ++i)
            for (int j : {1,0}) {
                if (i >= rules[j].size()) continue;
                auto& r = rules[j][i];
                Int& old = j ? b : a;
                Int z = r.bound(x,tail[r.n],old);
                if (z < old) {
                    old = z;
                    if (100*a+123*b < 100*U) return 1;
                    swap(rules[j][i],rules[j][i/2]);
                }
            }
        Int prefix[12];
        for (int j = 0; j < 12; ++j) prefix[j] = 100*x[j/2];
        if (!covers(prefix,12,5,100*U-123*b-200*tail[6])) return 2;
        return -1;
    }

    void visit(int d) {
        ++nodes;
        depth = max(depth,d);
        if (!possible()) { ++leaves[0]; return; }
        int r = certify();
        if (r >= 0) { ++leaves[r]; return; }

        constexpr IVec weights = {100000,78000,60840,47455,37015,
                                  28872,22520,17566,13701};
        Int best = 0;
        int pos = -1;
        for (int j = 0; j < M; ++j) {
            Int score = Int(hi[j]-lo[j])*(7*W+100*hi[j])*weights[j];
            if (hi[j]-lo[j] >= 2 && score > best) {
                best = score;
                pos = j;
            }
        }
        if (pos < 0) {
            cerr << "Unresolved box\n";
            exit(EXIT_FAILURE);
        }
        int mid = (hi[pos]+lo[pos])/2;
        Box upper = *this;
        for (int j = 0; j <= pos; ++j) upper.lo[j] = max(upper.lo[j],mid);
        for (int j = pos; j < M; ++j) hi[j] = min(hi[j],mid);
        upper.visit(d+1);
        visit(d+1);
    }
};

int main() {
    for (int j : {0,1}) {
        Rule r{};
        for (r.K = 1; r.K <= (j ? 3 : 6); ++r.K)
            generate(j,0,(5+4*j)*r.K-1,r);
    }
    Box root{};
    root.hi.fill(W);
    root.visit(0);
    cout << nodes << " nodes, depth " << depth << ", leaf counts "
         << leaves[0] << ' ' << leaves[1] << ' ' << leaves[2] << '\n';
}
