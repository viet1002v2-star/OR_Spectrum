// Exhaustive small-instance check of Appendix E, with integer data throughout.
// Compile without -DNDEBUG. Both capacity curves agree at theta_L and theta_S.
// We check both the linear interpolation and the stricter rule (S2).
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using I=long long;
struct Token { I s,e,w; int b,a; };
static I choose(int n,int k){
    if(k<0 || k>n) return 0;
    I c=1; for(int i=1;i<=k;i++) c=c*(n-i+1)/i;
    return c;
}
static bool partitionable(const vector<int>& v,int B){
    if(v.empty())return true;
    for(int i=1;i<int(v.size());i++) for(int j=i+1;j<int(v.size());j++){
        if(v[0]+v[i]+v[j]!=B)continue;
        vector<int> rest;
        for(int t=1;t<int(v.size());t++)if(t!=i && t!=j)rest.push_back(v[t]);
        if(partitionable(rest,B))return true;
    }
    return false;
}
static I tested[4]={},cases[4]={},yes[4]={},heavy[4]={};
static void audit(const vector<int>& v, int m, int B){
    vector<int> distinct=v;
    distinct.erase(unique(distinct.begin(),distinct.end()),distinct.end());
    const int q=distinct.size(),k=3*m;
    const I K=10*m*m*(q+1), G=10*m*m*(B+1), M=3*m*q*q+1;
    const I Z=K*(q+2)+4*m*m*m*G+3*m*(m*B+K*q+2*m)+1;
    vector<I>E(m+1); E[1]=Z;
    for(int a=2;a<=m;a++)E[a]=E[a-1]+a*G;
    vector<Token> tokens;
    I target=0,startsum=0;
    for(int b:v){
        int r=lower_bound(distinct.begin(),distinct.end(),b)-distinct.begin()+1;
        I w=M+(q-r)*(q-r);
        target+=w; startsum+=K*r;
        for(int a=1;a<=m;a++) tokens.push_back({K*r+a,E[a]+a*b,w,b,a});
    }
    int n=tokens.size();
    I L=K*q+m+1,S=L+3*m*m,mid=L+3*m*(m-1)/2;
    auto begin_cap=[&](I t){
        I c=0;
        for(auto x:tokens) if(x.a==1)c+=max(I(0),t-x.s);
        return c;
    };
    vector<pair<I,I>> rows;
    for(int r=1;r<=q;r++)rows.push_back({K*r+1,begin_cap(K*r+1)});
    I value=k*S-startsum-3*m*(m+1)/2,prev=S;
    rows.push_back({L,begin_cap(L)}); rows.push_back({S,value});
    // Until L demand is convex between start-capacity knots. All starts
    // precede L. In each end bin demand is affine until p and then
    // nondecreasing on the flat section. Thus these checks suffice.
    for(int a=1;a<=m;a++){
        I p=E[a]+a*B/4,t=E[a]+a*B/2+1;
        I h=k*t-startsum-3*m*(m+1)/2;
        for(int j=1;j<=a;j++)h-=3*(t-E[j])-j*B;
        rows.push_back({p-1,value+3*(m-a+1)*(p-1-prev)});
        rows.push_back({p,h}); rows.push_back({t,h});
        prev=t;value=h;
    }
    auto use=[](const Token& x,I t){return max(I(0),min(t,x.e)-x.s);};
    vector<vector<I>> cost(n);
    for(int i=0;i<n;i++)for(auto [t,c]:rows)cost[i].push_back(use(tokens[i],t));
    vector<I> load(rows.size(),0);
    I count=0,hits=0;
    vector<int> sel;
    auto search=[&](auto&& self,int start,int need,I w)->void{
        if(!need){
            count++;
            if(w<target)return;
            // At the extra knot test S2 for every threshold-reaching witness.
            I used=0; vector<int> observed,sz(m+1),sum(m+1);
            for(int i:sel){
                const auto x=tokens[i];
                used+=use(x,mid);observed.push_back(x.b);
                sz[x.a]++;sum[x.a]+=x.b;
            }
            assert(used<=begin_cap(L)+(3*m-1)*(mid-L));
            assert(need==0 && observed==v);
            for(int a=1;a<=m;a++)assert(sz[a]==3 && sum[a]==B);
            hits++;return;
        }
        for(int i=start;i<=n-need;i++){
            bool ok=true;
            for(size_t t=0;t<rows.size();t++){
                if(load[t]+cost[i][t]>rows[t].second){ok=false;break;}
            }
            if(!ok){count+=choose(n-i-1,need-1);continue;} // monotone violation
            for(size_t t=0;t<rows.size();t++)load[t]+=cost[i][t];
            sel.push_back(i);self(self,i+1,need-1,w+tokens[i].w);sel.pop_back();
            for(size_t t=0;t<rows.size();t++)load[t]-=cost[i][t];
        }
    };
    for(int r=(m==2?0:k);r<=(m==2?n:k);r++)search(search,0,r,0);
    assert(count==(m==2?(1LL<<n):choose(n,k)));
    assert((hits>0)==partitionable(v,B));
    cases[m]++; tested[m]+=count;yes[m]+=hits>0;heavy[m]+=hits;
}
int main(){
#ifdef NDEBUG
    cerr<<"Recompile weighted.cpp with assertions enabled.\n";return 2;
#endif
    for(int m:{2,3}){
        for(int B=4;B<=32;B+=4){
            if(m==3 && (B<16 || B>24))continue;
            vector<int> v;
            auto gen=[&](auto&& self,int left,int lo,int sum)->void{
                if(sum<left*lo || sum>left*(B/2-1))return;
                if(!left){audit(v,m,B);return;}
                for(int j=lo;j<B/2;j++){
                    v.push_back(j);self(self,left-1,j,sum-j);v.pop_back();
                }
            };
            gen(gen,3*m,B/4+1,m*B);
        }
        assert(cases[m]==(m==2?60:27));
        cout<<"m="<<m<<" instances="<<cases[m]<<" solvable="<<yes[m]
            <<" subsets_covered="<<tested[m]<<" heavy_witnesses="<<heavy[m]<<" mismatches=0\n";
    }
}
