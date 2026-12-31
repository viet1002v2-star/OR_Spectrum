// [v0.2] G3 gate: range-affine hull tree fuzz against an explicit array, plus bridge invariants.
// [v0.3] + assert_ordinate_bound after every small op, and phase 3: near-contract magnitudes (|X| up to 2^30,
//        |Y| up to 2^55, |b| up to 2^45) against an explicit __int128 array, including refused updates (audit F5).
// Usage: hull_fuzz [small_ops] [large_ops] [seed] [bigmag_ops]
#include "profile_fast.hpp"
#include <iostream>
#include <chrono>
#include <set>
using namespace cvar;

static std::vector<i64> make_X(std::mt19937_64& rng,int M,int mode){
    std::vector<i64> X(M); i64 cur=(i64)(rng()%21)-10;
    for(int k=0;k<M;++k){ i64 gap = (mode==0)?1:(mode==1? 1+(i64)(rng()%3) : 1+(i64)(rng()%1000)); cur+=gap; X[k]=cur; }
    return X;
}
static std::vector<i64> make_Y(std::mt19937_64& rng,const std::vector<i64>& X,int mode){
    int M=X.size(); std::vector<i64> Y(M);
    i64 a=(i64)(rng()%7)-3, b=(i64)(rng()%11)-5;
    for(int k=0;k<M;++k){
        switch(mode){
            case 0: Y[k]=(i64)(rng()%7)-3; break;                                  // many ties/collinear
            case 1: Y[k]=a*X[k]+b; break;                                          // all collinear
            case 2: Y[k]=a*X[k]+b+(i64)(rng()%3)-1; break;                         // near-collinear
            case 3: Y[k]=-(X[k]-X[M/2])*(X[k]-X[M/2]) + (i64)(rng()%3); break;     // concave (all on hull)
            case 4: Y[k]=(X[k]-X[M/2])*(X[k]-X[M/2]); break;                       // convex (only ends on hull)
            default: Y[k]=(i64)(rng()%2000001)-1000000; break;                     // large random
        }
    }
    return Y;
}

int main(int argc,char**argv){
    long long small_ops = argc>1? atoll(argv[1]) : 2000000;
    long long large_ops = argc>2? atoll(argv[2]) : 200000;
    unsigned long long seed = argc>3? strtoull(argv[3],nullptr,10) : 20260928ULL;
    std::mt19937_64 rng(seed);
    auto t0=std::chrono::steady_clock::now();
    long long ops=0, inv_checks=0, rebuilds=0;
    RangeAffineHullTree::Stats agg;
    // ---- Phase 1: small M, invariant check after EVERY op ------------------------------------
    while(ops<small_ops){
        int M=1+rng()%24; int xm=rng()%3, ym=rng()%6;
        auto X=make_X(rng,M,xm); auto Y=make_Y(rng,X,ym);
        RangeAffineHullTree T(X,Y); ++rebuilds;
        std::string why;
        if(!T.check_invariants(&why)){ std::cerr<<"BUILD invariant fail M="<<M<<" "<<why<<"\n"; return 1; }
        int nops=1+rng()%60;
        for(int t=0;t<nops;++t,++ops){
            int l=rng()%(M+1), r=rng()%(M+1); if(l>r) std::swap(l,r);
            i64 a,b;
            int kind=rng()%4;
            if(kind==0){ a=0; b=(i64)(rng()%9)-4; }                       // constant (prefix part of a ramp)
            else if(kind==1){ a=((rng()&1)?1:-1); b=-a*X[std::min(r,M-1)]; } // slope +-1 ramp through a grid point
            else { a=(i64)(rng()%7)-3; b=(i64)(rng()%21)-10; }
            T.range_add(l,r,a,b);
            for(int k=l;k<r;++k) Y[k]+=a*X[k]+b;
            i64 mx=*std::max_element(Y.begin(),Y.end());
            if(T.max_value()!=mx){ std::cerr<<"MAX mismatch op="<<ops<<" M="<<M<<" tree="<<T.max_value()<<" naive="<<mx<<"\n"; return 1; }
            if(T.values()!=Y){ std::cerr<<"VALUES mismatch op="<<ops<<"\n"; return 1; }
            if(!T.check_invariants(&why)){ std::cerr<<"INVARIANT fail op="<<ops<<" M="<<M<<" xm="<<xm<<" ym="<<ym<<": "<<why<<"\n"; return 1; }
            if(!T.assert_ordinate_bound(&why)){ std::cerr<<"ORDINATE BOUND fail op="<<ops<<": "<<why<<"\n"; return 1; }
            ++inv_checks;
        }
        auto s=T.stats(); agg.rule1+=s.rule1; agg.rule2+=s.rule2; agg.rule3+=s.rule3; agg.rule4+=s.rule4; agg.leafA+=s.leafA; agg.leafB+=s.leafB;
    }
    // ---- Phase 2: large M, max + sampled point values vs array -------------------------------
    long long lops=0; long long maxsteps_per_recompute=0;
    while(lops<large_ops){
        int M=1000+rng()%99000; auto X=make_X(rng,M,rng()%3); auto Y=make_Y(rng,X,5);
        RangeAffineHullTree T(X,Y);
        for(int t=0;t<2000 && lops<large_ops;++t,++lops){
            int l=rng()%(M+1), r=rng()%(M+1); if(l>r) std::swap(l,r);
            i64 a=(i64)(rng()%5)-2, b=(i64)(rng()%2001)-1000;
            auto before=T.stats();
            T.range_add(l,r,a,b);
            auto after=T.stats();
            long long rc=after.recomputes-before.recomputes, bs=after.bridge_steps-before.bridge_steps;
            if(rc>0) maxsteps_per_recompute=std::max(maxsteps_per_recompute,(bs+rc-1)/rc);
            for(int k=l;k<r;++k) Y[k]+=a*X[k]+b;
            if(T.max_value()!=*std::max_element(Y.begin(),Y.end())){ std::cerr<<"LARGE max mismatch M="<<M<<"\n"; return 1; }
            int k=rng()%M; if(T.value_at(k)!=Y[k]){ std::cerr<<"LARGE value mismatch\n"; return 1; }
        }
        if(T.values()!=Y){ std::cerr<<"LARGE values mismatch at end\n"; return 1; }
    }
    // ---- Phase 3 [v0.3]: near-contract magnitudes, exact i128 reference, refused updates leave the tree unchanged
    long long bops=0, refused=0, bigtrees=0;
    const long long big_ops = argc>4? atoll(argv[4]) : 20000;
    while(bops<big_ops){
        int M=2+rng()%300; ++bigtrees;
        std::vector<i64> X(M); { std::set<i64> xs; while((int)xs.size()<M) xs.insert((i64)(rng()%((1ULL<<31)-1)) - ((1LL<<30)-1)); X.assign(xs.begin(),xs.end()); }
        const int ybits = (rng()%3==0)? 61 : 56;
        std::vector<i64> Y(M); for(auto& y:Y) y=(i64)(rng()%(1ULL<<ybits)) - (1LL<<(ybits-1));
        RangeAffineHullTree T(X,Y); std::vector<i128> Z(Y.begin(),Y.end());
        for(int t=0;t<400 && bops<big_ops;++t,++bops){
            int l=rng()%(M+1), r=rng()%(M+1); if(l>r) std::swap(l,r);
            const int abits = std::vector<int>{3,13,29}[rng()%3], bbits = std::vector<int>{21,46,59}[rng()%3];
            i64 a=(i64)(rng()%(1ULL<<abits)) - (1LL<<(abits-1)), b=(i64)(rng()%(1ULL<<bbits)) - (1LL<<(bbits-1));
            auto before=T.values();
            try{ T.range_add(l,r,a,b); for(int k=l;k<r;++k) Z[k]+=i128(a)*X[k]+b; }
            catch(const std::overflow_error&){ ++refused; if(T.values()!=before){ std::cerr<<"BIGMAG refused update modified the tree\n"; return 1; } break; }
            i128 mx=*std::max_element(Z.begin(),Z.end());
            if(i128(T.max_value())!=mx){ std::cerr<<"BIGMAG max mismatch\n"; return 1; }
            auto vals=T.values(); for(int k=0;k<M;++k) if(i128(vals[k])!=Z[k]){ std::cerr<<"BIGMAG value mismatch\n"; return 1; }
            std::string why; if(M<=40 && !T.check_invariants(&why)){ std::cerr<<"BIGMAG invariant fail: "<<why<<"\n"; return 1; }
            if(!T.assert_ordinate_bound(&why)){ std::cerr<<"BIGMAG ordinate bound fail: "<<why<<"\n"; return 1; }
        }
    }
    double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();
    std::cout<<"HULL FUZZ GREEN: small_ops="<<ops<<" (trees="<<rebuilds<<", invariant checks="<<inv_checks
             <<") large_ops="<<lops<<"  rule firings: r1="<<agg.rule1<<" r2="<<agg.rule2<<" r3="<<agg.rule3
             <<" r4="<<agg.rule4<<" leafA="<<agg.leafA<<" leafB="<<agg.leafB
             <<"  max avg bridge steps/recompute (large)="<<maxsteps_per_recompute<<"  bigmag_ops="<<bops<<" (trees="<<bigtrees<<", refused updates="<<refused<<")  time="<<sec<<"s\n";
    return 0;
}
