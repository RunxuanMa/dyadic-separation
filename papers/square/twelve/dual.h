#pragma once
#include "bounds.h"
#include <vector>
#include <utility>
#include <limits>
namespace dual {
using namespace cover;
using Vec=std::array<Z,24>;
using Mat=std::array<Vec,24>;
constexpr Z Q=10000000000LL;
using std::abs;
using List=std::vector<int>;
// A pair of labels i<j is coded by 12*i+j, a wall by 144 + its coordinate.
List contacts(int k) {
    List e;
    switch(k){
    case 0:e={10,14,17,34,35,41,53,54,56,68,92,95,119,131};break;
    case 1:e={2,10,14,17,35,41,53,54,56,80,92,95,119,131};break;
    case 2:e={2,10,14,17,34,35,41,53,54,56,92,95,119,131};break;
    case 3:e={2,10,14,17,35,41,53,54,68,80,92,95,119,131};break;
    case 4:e={2,10,14,17,34,41,53,54,56,80,92,95,119,131};break;
    case 9:e={1,14,23,27,28,53,67,79,92,105,106,131};break;
    case 10:e={1,14,23,27,28,53,67,79,92,106,118,131};break;
    case 11:e={1,14,16,23,27,53,67,79,92,106,118,131};break;
    default:require(false);
    }
    for(int w:k<9?List{1,3,6,7,8,13,15,18,19,20}:List{0,1,5,6,7,10,12,13,17,18,19,22})e.push_back(144+w);
    require(e.size()==24);
    return e;
}
// Floating point supplies a trial preconditioner only.
bool inverse(const Mat& A,Mat& B){
    double z[24][48]{};
    for(int i=0;i<24;i++)for(int j=0;j<24;j++){ z[i][j]=double(A[i][j])/D;z[i][24+j]=i==j; }
    for(int i=0;i<24;i++){
        int a=i;
        for(int k=i+1;k<24;k++)if(abs(z[k][i])>abs(z[a][i]))a=k;
        if(!(abs(z[a][i])>1.e-10))return false;
        std::swap(z[a],z[i]);double v=z[i][i];
        for(int h=0;h<48;h++)z[i][h]/=v;
        for(int k=0;k<24;k++)if(k!=i){
            double u=z[k][i];
            for(int h=0;h<48;h++)z[k][h]-=z[i][h]*u;
        }
    }
    for(int i=0;i<24;i++)for(int j=0;j<24;j++){
        if(!(abs(z[i][24+j])<200000))return false;
        B[i][j]=std::llround(Q*z[i][24+j]);require(abs(B[i][j])<=200001*Q);
    }
    return true;
}
Z rnd(Wide x,Z den){require(den>0 && x>=0 && x<Wide(10000000)*Q*den);return Z((x+den-1)/den);}
Wide ab(Wide x){return x<0?-x:x;}
struct Solve{
    Mat B{},E{};
    bool start(Mat A,Mat R){
        if(!inverse(A,B))return false;
        for(int i=0;i<24;i++)for(int j=0;j<24;j++){
            Wide p=0,u=0;
            for(int a=0;a<24;a++){
                p+=Wide(B[i][a])*A[a][j];u+=Wide(abs(B[i][a]))*R[a][j];
            }
            E[i][j]=rnd(ab(p-Wide(i==j)*Q*D)+u,D);
        }
        return true;
    }
    // v=Bb to within s. Return an error bound e with s+E(|v|+e)<e.
    bool enclose(Vec v,Vec s,Vec &e){
        e.fill(0);
        for(int pass=0;pass<28;pass++){
            bool ok=true;
            for(int i=0;i<24;i++){
                Wide a=Wide(Q)*s[i];
                for(int j=0;j<24;j++)a+=Wide(E[i][j])*(abs(v[j])+e[j]);
                if(a>=Wide(Q)*1000000*Q)return false;
                Z next=rnd(a,Q);
                if(next>=e[i]){ok=false;e[i]=next+next/100+1;}
            }
            if(ok)return true;
        }
        return false;
    }
};
struct Test: Solve{
    Vec x{},u{},w{},dx{},g{},ge{};
    Mat A{},R{};
    List es;
    // X lies in boxes. Y is within 'rad' of X in every scalar coordinate.
    void centre(const Boxes& boxes,Z rad,Z slide){
        for(int i=0;i<24;i++){
            auto r=boxes[i/2][i%2];
            x[i]=(r.lo+r.hi)/2;
            u[i]=r.hi-x[i]; w[i]=u[i]+((i==0||i==12)?slide:rad);
            dx[i]=u[i]+w[i];
        }
    }
    void matrix(bool singular){
        for(int j=0;j<24;j++){
            int code=es[j];
            if(code>=144){
                int a=code-144;require(x[a]==0||x[a]==D);
                A[a][j]=x[a]? -D:D;
            }else{
                int a=2*(code/12),b=2*(code%12);
                for(int d=0;d<2;d++){
                    int m=a+d,n=b+d;
                    A[m][j]=2*(x[m]-x[n]);A[n][j]=-A[m][j];
                    R[m][j]=R[n][j]=dx[m]+dx[n];
                }
                if(singular&&(code==10||code==54)){
                    int m=code==10?0:12,n=code==10?20:8;
                    require(x[n]==(m?D:0));
                    // replace the slide by its squared inward displacement.
                    A[m][j]=m?-D:D;R[m][j]=0;
                    R[n][j]=2*w[m]+w[n];
                }
            }
        }
    }
    bool score(){
        for(int i=0;i<24;i+=2)for(int j=0;j<i;j+=2){
            Z a=x[i]-x[j],b=x[i+1]-x[j+1],d=norm(a,b);
            Z delta=norm(w[i]+w[j],w[i+1]+w[j+1])+1;
            if(d-delta<D/8)return false;
            // The chord slope is a weighted average of the two unit directions.
            Z err=rnd(Wide(Q)*delta,d-delta)+1;
            for(int l=0;l<2;l++){
                Z num=x[i+l]-x[j+l];
                Z m=flr(Wide(Q)*num,d);
                Z r=err+rnd(Q,d);
                g[i+l]-=m;g[j+l]+=m;ge[i+l]+=r;ge[j+l]+=r;
            }
        }
        return true;
    }
    bool positive(Vec b,Vec err,int skip=-1){
        Vec v{},s{},e;
        for(int i=0;i<24;i++){
            Wide a=0,z=0;
            for(int j=0;j<24;j++){a+=Wide(B[i][j])*b[j];z+=Wide(abs(B[i][j]))*err[j];}
            require(ab(a)<Wide(Q)*Q*1000000);
            v[i]=flr(a,Q);s[i]=rnd(z,Q)+1;
        }
        if(!enclose(v,s,e))return false;
        for(int i=0;i<24;i++){
            if(skip==0 && (es[i]==10||es[i]==145))continue;
            if(skip==12 && (es[i]==54||es[i]==157))continue;
            if(v[i]<=e[i])return false;
        }
        return true;
    }
    bool run(int k,Boxes boxes,Z rad,Z slide=0,bool onlyRank=false){
        centre(boxes,rad,slide?slide:rad);if(es.empty())es=contacts(k);
        bool singular=k==0;
        matrix(singular);
        if(!start(A,R))return false;
        if(onlyRank){Vec e;return enclose(Vec{},Vec{},e);}
        if(!score())return false;
        if(singular){
            for(int m:{0,12}){
                Z sign=m?-1:1;
                Z low=sign*g[m]-ge[m], h=2*abs(x[m]-(m?D:0))+dx[m];
                if(low<=0||h<=0)return false;
                g[m]=sign*flr(Wide(low)*D,h);ge[m]=0;
                Vec b{};b[m]=sign*Q;
                if(!positive(b,Vec{},12-m))return false;
            }
        }
        return positive(g,ge);
    }
};
}
