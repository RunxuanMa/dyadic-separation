// Integer replay for a central face in a rigid core, 120 sites.
// C++17, with 128-bit integer arithmetic. No optimizer or data library.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Assertions are required
#endif
using namespace std;
using I = long long;
using W = __int128_t;
constexpr I U=100000000000LL, H=100000000, Q=10000000, R=100000;
constexpr int INF=90000000;
static W sq(I a){return W(a)*a;}
static I up(I a,I b){assert(a>=0 && b>0);return (a+b-1)/b;}
static I root(W a){
    assert(a>=0);
    I r=I(sqrt((double)a));
    while(sq(r)>a)--r;
    while(sq(r+1)<=a)++r;
    return r;
}
static I ceilroot(W a){I t=root(a);return t+(sq(t)<a);}
using Point=array<I,2>;
struct Disk{I x,y,w;};
struct Frame {
    int l,u,N,M,J;
    I p,target,trial,energy,discSum=0;
    vector<Point> z,images;
    vector<Disk> disks;
    vector<int> cost;
    static constexpr I grid=12000LL*(1<<20),rad=577*grid/1000,wd=154*grid/1000;
    I extent=0,nodes=0;
    // Evaluate on the 1/H mesh. Use three last places per distance
    // for an upper bound (two for coordinates and one for the root).
    I sumRoots(I x,I y) const {
        I total=0;
        for(auto [a,b]:images)total+=root(sq(a-x)+sq(b-y));
        return total;
    }
    I top(I x,I y) const {return up(sumRoots(x,y)+3*960,8*H/Q);}
    void read(istream& in){
        int n;
        assert(in>>l>>u>>p>>n>>N);
        assert(1500<=l && l<u && u<=1600 && n>0 && n<=500 && 20<=N && N<=72 && N%2==0);
        assert(75*Q<p && p<85*Q);
        M=int(2*up(N*u,200)); J=M/2;
        extent=grid*u/100;
        I s=0;
        for(int i=0;i<120;i++){
            I x,y;
            assert(in>>x>>y);
            assert(0<=x && x<=U && 0<=y && y<=U);
            for(auto [a,b]:z){
                W r=sq(a-x)+sq(b-y);
                assert(r*l*l>=sq(100*U));
                s+=root(r);
            }
            z.push_back({x,y});
            for(I a:{x,U-x})for(I b:{y,U-y}){
                I c=a/(U/H),d=b/(U/H);
                images.push_back({c,d}); images.push_back({d,c});
            }
        }
        trial=s/(U/Q);
        I total=0;
        for(auto [x,y]:z)total+=sumRoots(x/(U/H),y/(U/H))-2*960;
        energy=total/(16*H/Q);
        for(int i=0;i<n;i++){
            I x,y,w;
            assert(in>>x>>y>>w);
            assert(0<=x && x<=96 && 0<=y && y<=96 && 0<=w && w<=30*Q);
            x*=grid/12; y*=grid/12;
            disks.push_back({x,y,w}); disks.push_back({y,x,w}); discSum+=2*w;
        }
        target=120*p+4*discSum-energy-trial;
        assert(target>0 && target<250*Q);
    }
    // Lower bound the truncated cones on the box by a fixed concave sum.
    void cover(I x,I y,I w,const vector<Disk>& prior,int dep){
        nodes++;
        auto V=[&](I a,I b){return top(I(W(a)*H/extent),I(W(b)*H/extent));};
        if(V(x,y)<=p)return;
        vector<Disk> next,sub;
        for(auto d:prior){
            if(sq(max({I(0),x-d.x,d.x-x-w}))+sq(max({I(0),y-d.y,d.y-y-w}))>sq(rad))continue;
            next.push_back(d);
            if(sq(2*x+w-2*d.x)+sq(2*y+w-2*d.y)<=sq(2*rad))sub.push_back(d);
        }
        bool ok=true;
        for(I a:{x,x+w})for(I b:{y,y+w}){
            W val=0;
            for(auto d:sub)
                val+=W(d.w)*min(wd,rad-ceilroot(sq(a-d.x)+sq(b-d.y)));
            if(W(V(a,b)-p)*wd>val)ok=false;
        }
        if(ok)return;
        if(dep>=20)cerr<<"cover failure "<<l<<" "<<x<<" "<<y<<" "<<p<<"\n";
        assert(dep<20 && w%2==0);
        for(I a:{x,x+w/2})for(I b:{y,y+w/2})
            cover(a,b,w/2,next,dep+1);
    }
    // All directions in a disk with squared radius d/100, side >= l/100.
    int radial(int d) const {
        I t=ceilroot(W(100)*d*sq(H));
        I v=0;
        constexpr int K=256;
        for(int i=0;i<182;i++){
            I x=up((i+1)*t,K*l);
            I y=up(ceilroot((sq(K)-sq(i))*sq(t)),K*l);
            v=max(v,top(H/2+x,H/2+y));
        }
        return int(max(I(0),p-v)/(Q/R));
    }
    I layers() const {
        I t=radial(32*32);
        for(int k=1;k<=5;k++)
            t+=2*radial((32+10*k)*(32+10*k))+radial(32*32+100*k*k);
        return t;
    }
    // A monotone lower table for the vertex and half of one exterior contact.
    void costs(){
        const int stride=J+1;
        vector<int> val(stride*stride);
        for(int i=0;i<=J;i++)for(int j=0;j<=i;j++){
            I v=top(H*i/M,H*j/M);
            int t=int(max(I(0),p-v)/(Q/R));
            val[i*stride+j]=val[j*stride+i]=t;
        }
        for(int i=J;i>=0;i--)for(int j=J;j>=0;j--){
            int& t=val[i*stride+j];
            if(i<J)t=min(t,val[(i+1)*stride+j]);
            if(j<J)t=min(t,val[i*stride+j+1]);
        }
        constexpr int K=64;
        vector<Point> offsets;
        for(int k=0;k<K;k++){
            I a=up(100*M*(k+1),K*l), b=up(ceilroot((sq(K)-sq(k))*sq(100*M)),K*l);
            offsets.push_back({a,b});
        }
        cost=val;
        for(int i=1;i<=J;i++)for(int j=1;j<=J;j++){
            int t=INF;
            for(auto [a,b]:offsets)
                t=min(t,val[max(0,i-int(a))*stride+max(0,j-int(b))]);
            cost[i*stride+j]+=t/2;
        }
    }
    int toll(int i,int j) const {
        assert(i>=0 && i<=J && j>=0 && j<=J);
        return cost[i*(J+1)+j];
    }

    struct Step{int a,b,y,z,next;};
    // gap=false gives one sector with its minimum above the wall.
    // gap=true gives one increasing arm from a wall gap, excluding its start.
    I dynamic(bool gap) const {
        // Available further shallow vertices, counted from the current site.
        const int K=gap?4:5;
        const int limit=gap?1732:1500;
        const int B=1+int(root(3*N*N)/2);
        vector<Step> steps;
        for(int t=0;t<N;t++){
            const I h=M*100;
            int a=int(root((sq(N)-sq(t+1))*sq(h))/(N*u));
            int b=int(up(ceilroot((sq(N)-sq(t))*sq(h)),N*l));
            int y=int(t*h/(N*u)),z=int(up((t+1)*h,N*l));
            assert(a+y>=1);
            steps.push_back({a,b,y,z,min(t,B-1)});
        }
        vector<int> rise(J), budget(J);
        for(int j=0;j<J;j++){
            // y in [j L/M,(j+1)L/M], R(y) truncated at zero.
            I h=(j+1)*u,d=100*M;
            if(h<d){
                I s=root(3*(sq(d)-sq(h))*sq(N));
                rise[j]=int(max(I(0),s-N*h)/(2*d));
            }
            assert(0<=rise[j] && rise[j]<B);
            budget[j]=((j+1)*10*u<=M*limit)?K:0;
        }
        vector<int> base(J+1);
        for(int j=0;j<J;j++)base[j+1]=base[j]+B*(budget[j]+1);
        int stride=base[J];
        vector<int> tab(size_t(stride)*M,INF);
        auto addr=[&](int i,int j,int k){return &tab[i*stride+base[j]+k*B];};
        for(int i=0;i<M;i++){
            for(int j=min(i,gap?J-1:M-i-1);j>=0;j--){
                for(int k=0;k<=budget[j];k++){
                    int v=INF;
                    int *row=addr(i,j,k);
                    for(int t=N-1;t>=0;t--){
                        Step h=steps[t];
                        // Closed cells contain their endpoints. Include equality on exit.
                        if(i-h.b<=j+h.z+1)v=0;
                        if(v){
                            for(int jj=j+h.y;jj<=min(J-1,j+h.z);jj++){
                                int kk=0;
                                if(budget[jj]){
                                    if(gap || 2*t<N){
                                        if(k==0)continue;
                                        kk=k-1;
                                    }else kk=K;
                                }
                                int bb=max(h.next,rise[jj]);
                                int hi=min(i-h.a,gap?M-1:M-1-jj);
                                for(int ii=i-h.b;ii<=hi;ii++){
                                    int w=toll(min(ii,M-1-ii),jj);
                                    v=min(v,w+addr(ii,jj,kk)[bb]);
                                }
                            }
                        }
                        row[h.next]=v;
                    }
                }
            }
        }
        I best=INF;
        if(gap){
            for(int j=0;j<J;j++){
                int b=j?rise[j]:0;
                best=min<I>(best,addr(M-1,j,budget[j])[b]);
            }
        }else{
            for(int j=0;j<J && j*l*2<=M*(u-440);j++){
                for(int i=j;i<J;i++)for(int k=0;k<=budget[j];k++){
                    int *x=addr(i,j,k),*y=addr(M-1-i,j,budget[j]-k);
                    int c=toll(i,j);
                    best=min<I>(best,c+min(x[0]+y[rise[j]],x[rise[j]]+y[0]));
                }
            }
        }
        return best;
    }

    // A single wall start or two neighboring wall starts. Physical units 1/P.
    array<I,2> wall() const {
        constexpr I P=1000000, D=100, parts=100;
        const I A=P*l/100, U0=P*u/100, rt=ceilroot(2*sq(P));
        int count=int(up(U0*D,P));
        vector<I> values(count,INF);
        auto index=[&](I z){return int(clamp<I>(z*M/U0,0,J));};
        auto Jp=[&](I y){return ceilroot(sq(P)-sq(y));};
        auto meet=[&](I m,I y){return ceilroot(max<W>(0,sq(m*P)-sq(y)));};
        for(int i=0;i<count;i++){
            I x=P*i/D, other=A-x-P/D;
            auto take=[&](I reach,I y){
                I d=max(y,min(x-reach,other));
                return toll(index(d),index(y));
            };
            I initial=take(0,0);
            I h=max(I(0),x-rt);
            I best=(h==0)?initial:INF;
            for(I b=0;b<=parts;b++){
                I f=b*P/(2*parts), hi=min(P/2,f+P/(2*parts));
                I g=max(P/2,(root(3*(sq(P)-sq(hi)))-hi)/2);
                I c=Jp(f),d=Jp(g),sum=initial;
                for(I m=1;m<=12;m++){
                    I y=f+(m-1)*g;
                    if(m==2)y=max(y,I(866025));
                    if(m>=3)y=max(y,m*P/2);
                    I reach=min(c+(m-1)*d,meet(m,y));
                    // If the next edge exits, Jensen bounds total reach at fixed rise.
                    if(sq(h)<=2*sq(m*P)){
                        I z=max(y,(h-ceilroot(2*sq(m*P)-sq(h)))/2);
                        best=min(best,sum+take(min(reach,meet(m,z)),z));
                    }
                    sum+=take(reach,y);
                    if(sum>=best)break;
                }
                best=min(best,sum);
            }
            values[i]=best;
        }
        array<I,2> ans{INF,INF};
        for(int i=0;i<count;i++)for(int q=0;q<2;q++){
            // The two outward distances sum to L-q.
            int lo=max(0,int(D*(l-100*q)/100)-i-2);
            int hi=min(count-1,int(D*(u-100*q)/100)-i);
            for(int j=lo;j<=hi;j++)ans[q]=min(ans[q],values[i]+values[j]);
        }
        return ans;
    }
    void check(){
        cover(0,0,extent/2,disks,0);
        costs();
        I bfs=layers(),gap=dynamic(true),inside=dynamic(false);
        auto w=wall();
        I debit=min({bfs,2*gap,4*inside,4*w[0],4*w[1]});
        assert(debit<INF);
        I bound=trial+target-debit*(Q/R);
        cout<<l<<' '<<u<<" boxes "<<nodes<<" need "<<up(target,4*(Q/R))
            <<" layers "<<bfs<<" gap "<<gap<<" inside "<<inside<<" walls "<<w[0]<<' '<<w[1]
            <<" upper*100 "<<up(bound,Q/100)<<" trial*100 "<<trial/(Q/100)<<endl;
        assert(bound<trial);
    }
};
int main(int argc,char** argv){
    ifstream file(argc>1?argv[1]:"scripts/j120_face.txt");
    int cases;
    assert(file>>cases && cases>0);
    int start=1500;
    for(int i=0;i<cases;i++){
        Frame f;
        f.read(file);
        assert(f.l==start); start=f.u;
        f.check();
    }
    string extra;
    assert(start==1600 && !(file>>extra));
    cout<<"Strict comparison through 1/15\n";
}
