#include "dual.h"
#include <string>
using namespace dual;
List ring(int k){
    List e;
    for(int i=0;i<4;i++){
        int a=3*i,b=(a+3)%12,c=a+1,d=a+2;
        if((k>>i)&1)std::swap(c,d);
        for(auto q:{std::pair<int,int>{a,c},{c,d},{d,b}})
            e.push_back(12*min(q.first,q.second)+max(q.first,q.second));
        e.push_back(144+2*a);e.push_back(145+2*a);
        e.push_back(144+2*(a+2)+(1-i%2));
    }
    return e;
}
long long count=0;
bool chk(int k,Z l,Z h,Z r,Z slide=0){
    auto b=k<9?cover::enclose(k,l,h):explicitBox(k,l,h);
    Test obj;
    if(k>=16)obj.es=ring(k);
    if(obj.run(k,b,r,slide)){count++;return true;}
    if(l+1>=h){std::cerr<<"unresolved "<<k<<" "<<l<<" "<<h<<" radius "<<r<<"\n";return false;}
    Z m=(l+h)/2;
    return chk(k,l,m,r,slide)&&chk(k,m,h,r,slide);
}
void slab(int k,Z a,Z b,Z r,Z m=0){
    count=0;
    for(Z l=a;l<b;l+=3000)require(chk(k,l,min(b,l+3000),r,m));
    std::cout<<"local "<<k<<" ["<<a<<","<<b<<"] radius "<<r<<" slide "<<m<<" cells "<<count<<std::endl;
}
// Test the 21 possible omissions at the short sixth branch.
// The first variation is evaluated on the chord joining the two tuples.
void transition(){
    auto b=explicitBox(11,112085708,112085709);
    List e=contacts(11);
    e.push_back(55); // (4,7)
    const Z r=750000;
    for(int a=0;a<12;a++)for(int c=0;c<a;c++){
        int code=12*c+a;
        if(std::find(e.begin(),e.end(),code)!=e.end())continue;
        auto sep=[&](int j){return max(Z(0),max(b[a][j].lo-b[c][j].hi,b[c][j].lo-b[a][j].hi)-2*r);};
        require(sq(sep(0))+sq(sep(1))>sq(112085790));
    }
    for(int i=0;i<24;i++){
        Interval v=b[i/2][i%2];
        if(std::find(e.begin(),e.end(),144+i)==e.end())
            require(v.lo>r&&v.hi<D-r);
        else require((v.lo==0&&v.hi==0)||(v.lo==D&&v.hi==D));
    }
    int steps=0;
    for(int omit:e){
        if(omit==118||omit==151||omit==162||omit==163)continue;
        Test s;
        s.centre(b,r,r);
        for(int j:e)if(j!=omit)s.es.push_back(j);
        s.matrix(false);
        Mat M{},U{};
        for(int i=0;i<24;i++)for(int j=0;j<24;j++){
           M[i][j]=s.A[j][i];U[i][j]=s.R[j][i];
        }
        require(s.start(M,U));
        Vec v{},err{},tol;
        // v solves the chord equations divided by the increase in squared spacing.
        for(int i=0;i<24;i++)for(int j=0;j<24;j++)if(s.es[j]<144)v[i]+=s.B[i][j];
        require(s.enclose(v,err,tol));
        Test q;
        q.centre(b,r,r);q.es=List(24,omit);q.matrix(false);
        Wide upper=0;
        for(int i=0;i<24;i++){
            Z a=q.A[i][0],u=q.R[i][0];
            upper+=Wide(a)*v[i]+Wide(abs(a))*tol[i]+Wide(u)*(abs(v[i])+tol[i]);
        }
        require(upper<Wide(omit<144?D:0)*Q);
        steps++;
    }
    require(steps==21);
    std::cout<<"s5: 21 omissions excluded on the right\n";
}

// The extra contact of the limiting packing is 2--8.
// A positive dependence on every chord row forces equality throughout.
void packing(){
    const Z radius=300000;
    Boxes b=enclose(3,116619037,116619038);
    Test s;s.centre(b,radius,radius);s.es=contacts(3);s.matrix(false);
    require(s.start(s.A,s.R));
    Test u;u.centre(b,radius,radius);u.es=List(24,32);u.matrix(false);
    Vec v{},err{};
    for(int k=0;k<24;k++){
        v[k]=flr(-Wide(u.A[k][0])*Q,D);err[k]=rnd(Wide(u.R[k][0])*Q,D)+1;
    }
    require(s.positive(v,err));
    std::cout<<"Packing: strict positive chord stress\n";
}
void commonBox(int k,Z a,Z b,Z l,Z h,Z margin){
    auto x=explicitBox(k,a,b);auto y=explicitBox(k,l,h);
    for(int i=0;i<12;i++)for(int j=0;j<2;j++){
        auto p=x[i][j],q=y[i][j];
        require(max(p.hi-q.lo,q.hi-p.lo)<=margin);
    }
}

int main(){
    packing();
    commonBox(11,112085708,112085709,112084500,112085709,150000);
    transition();
    slab(11,112084500,112085709,900000);
    for(int k:{16,17,19,21})slab(k,100200000,109807622,300000);
    slab(9,109830000,114620819,300000);
    slab(10,111855000,112022543,300000);
    slab(11,112022542,112085709,300000);
    slab(0,114620818,114651000,450000,9000000);
    slab(0,114620818,115700000,300000);
    slab(1,115650000,115758000,60000);
    slab(2,115752000,116205000,60000);
    slab(2,116205000,116226900,9000);
    slab(4,116205000,116236059,9000);
    slab(3,116236058,116619039,300000);
}
