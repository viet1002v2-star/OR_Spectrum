#pragma once
// [v0.2] Complete-profile staircase on the range-affine hull tree (paper Theorem "Complete-profile
// acquisition"): O(N log N) initialisation + O(N) staircase moves x O(log^2 N) + O(log N) max query.
// Requires integral (fixed-point) data: ell, u, eps integers with |value| < 2^30.
#include "cvar_core.hpp"
#include "hull_tree.hpp"

namespace cvar {

inline i64 to_i64_exact(Real v, const char* what) {
    if (!is_integral_value(v)) throw std::runtime_error(std::string("profile_fast: non-integral ")+what+" (use fixed-point input)");
    if (fabsl(v) >= Real(i64(1)<<30)) throw std::runtime_error(std::string("profile_fast: |")+what+"| must be < 2^30");
    return static_cast<i64>(v);
}

struct ProfileGrid {
    std::vector<i64> ell, u, X;       // X = sorted unique benchmark values (grid B)
    std::vector<i64> bench;           // benchmark vector y (common tolerance: y = ell + eps*1)
    std::vector<int> P, U;            // ramp ranges: [0,P_i) constant -d_i ; [P_i,U_i) slope +1, offset -u_i
    ProfileGrid(const std::vector<Real>& ellR,const std::vector<Real>& uR,Real epsR){
        load(ellR,uR);
        const i64 eps=to_i64_exact(epsR,"eps"); if(eps<0) throw std::runtime_error("eps<0");
        bench.resize(ell.size()); for(size_t i=0;i<ell.size();++i) bench[i]=ell[i]+eps;
        finish();
    }
    // [v0.2] General concave target r_m = sum_{k<=m} y_(k) (paper Remark "Beyond a common tolerance"):
    // feasibility <=> Tail_m(z) <= r_m for all m <=> H_z <= H_y on the grid {y_k}.  y must satisfy
    // Tail_m(y) >= Tail_m(ell) for all m (so that revealing everything is feasible).
    ProfileGrid(const std::vector<Real>& ellR,const std::vector<Real>& uR,const std::vector<i64>& y){
        load(ellR,uR); if(y.size()!=ell.size()) throw std::runtime_error("bench size"); bench=y; finish();
    }
    void load(const std::vector<Real>& ellR,const std::vector<Real>& uR){
        const int n=ellR.size(); ell.resize(n); u.resize(n);
        // [v0.3] contract (audit F5): |values| < 2^30 and N <= 2^26 give |Phi| <= 4N 2^30 <= 2^58 and a
        // staircase magnitude budget <= |Phi|max + 3N 2^30 < 2^61 (see hull_tree.hpp).
        if (ellR.size()!=uR.size()) throw std::runtime_error("ell/u size mismatch");
        if (n > (1<<26)) throw std::runtime_error("profile_fast: N must be <= 2^26 under the exact arithmetic contract");
        for(int i=0;i<n;++i){ ell[i]=to_i64_exact(ellR[i],"ell"); u[i]=to_i64_exact(uR[i],"u"); if(ell[i]>u[i]) throw std::runtime_error("ell>u"); }
    }
    void finish(){
        const int n=ell.size();
        X=bench; std::sort(X.begin(),X.end()); X.erase(std::unique(X.begin(),X.end()),X.end());
        for(i64 v:X) if(v>=(i64(1)<<30)||v<=-(i64(1)<<30)) throw std::runtime_error("profile grid: |value| >= 2^30");
        P.resize(n); U.resize(n);
        for(int i=0;i<n;++i){
            P[i]=std::upper_bound(X.begin(),X.end(),ell[i])-X.begin();   // grid points with t <= ell_i
            U[i]=std::lower_bound(X.begin(),X.end(),u[i])-X.begin();     // grid points with t <  u_i
        }
    }
    // Phi_z(X_k) = H_z(X_k) - H_{ell+eps}(X_k), exact, O(N log N).
    std::vector<i64> phi(const std::vector<i64>& z) const {
        const int n=z.size();
        auto H=[&](std::vector<i64> v){
            std::sort(v.begin(),v.end()); std::vector<i128> suf(n+1,0);
            for(int k=n-1;k>=0;--k) suf[k]=suf[k+1]+v[k];
            std::vector<i128> h(X.size()); int p=0;
            for(size_t k=0;k<X.size();++k){ while(p<n && v[p]<=X[k]) ++p; h[k]=suf[p]-i128(X[k])*(n-p); }
            return h;
        };
        auto hz=H(z), hb=H(bench); std::vector<i64> out(X.size());
        for(size_t k=0;k<X.size();++k) out[k]=checked_i64(hz[k]-hb[k],"Phi(t)");   // [v0.3] checked (audit F5)
        return out;
    }
};

// Reveal item i (z_i: u_i -> ell_i) adds the capped ramp Delta_i; sign=-1 un-reveals.
inline void apply_ramp(RangeAffineHullTree& T,const ProfileGrid& G,int i,int sign){
    const i64 d=G.u[i]-G.ell[i]; if(d==0) return;
    T.range_add(0,G.P[i],0,-sign*d);                 // t <= ell_i : -d_i
    T.range_add(G.P[i],G.U[i],sign,-sign*G.u[i]);    // ell_i < t < u_i : t - u_i
}

inline Solution staircase_profile_hull_grid(const ProfileGrid& G,
                                       const std::vector<std::vector<int>>& chains,
                                       std::vector<std::pair<int,int>>* trace=nullptr,
                                       RangeAffineHullTree::Stats* stats=nullptr);

inline Solution staircase_profile_hull(const std::vector<Real>& ell,const std::vector<Real>& u,Real eps,
                                       const std::vector<std::vector<int>>& chains,
                                       std::vector<std::pair<int,int>>* trace=nullptr,
                                       RangeAffineHullTree::Stats* stats=nullptr){
    return staircase_profile_hull_grid(ProfileGrid(ell,u,eps),chains,trace,stats);
}

// [v0.2] Relative-width profile: every level m certified to rho * W_m(empty), i.e. benchmark
// y_(k) = floor((1-rho) ell_(k) + rho u_(k)) (ranks taken separately); r_m = Tail_m(y) is concave.
inline std::vector<i64> relative_profile_bench(const std::vector<Real>& ell,const std::vector<Real>& u,int num,int den){
    if(den<=0 || num<0 || num>den) throw std::runtime_error("relative_profile_bench: need 0<=num<=den, den>0");
    auto e=sorted_desc(ell), uu=sorted_desc(u); std::vector<i64> y(e.size());
    for(size_t k=0;k<e.size();++k){
        i128 v = i128(to_i64_exact(e[k],"ell"))*(den-num) + i128(to_i64_exact(uu[k],"u"))*num;   // den*((1-rho)l+rho u)
        i128 q = v/den; if((v%den!=0) && (v<0)) --q;                                              // floor
        y[k]=checked_i64(q,"relative benchmark",kHullAbsXLimit-1);                                // grid contract
    }
    return y;
}
// exact all-m test Tail_m(z) <= Tail_m(y)
inline bool profile_feasible_bench(const std::vector<Real>& ell,const std::vector<Real>& u,const std::vector<i64>& y,const std::vector<int>& Q){
    Instance I{ell,u,{},{}}; auto z=z_of_Q(I,Q); auto zs=sorted_desc(z);
    std::vector<i64> ys=y; std::sort(ys.begin(),ys.end(),std::greater<i64>());
    Real a=0; i128 b=0;
    for(size_t m=0;m<zs.size();++m){ a+=zs[m]; b+=ys[m]; if(a>Real(static_cast<long double>(b))) return false; }
    return true;
}

inline Solution staircase_profile_hull_grid(const ProfileGrid& G,
                                       const std::vector<std::vector<int>>& chains,
                                       std::vector<std::pair<int,int>>* trace,
                                       RangeAffineHullTree::Stats* stats){
    if(chains.size()!=2) throw std::runtime_error("profile hull staircase needs 2 chains");
    const int n=G.ell.size(), n1=chains[0].size(), n2=chains[1].size();
    std::vector<i64> z=G.u; for(int i:chains[0]) z[i]=G.ell[i];       // state (n1,0)
    RangeAffineHullTree T(G.X,G.phi(z));
    (void)n;
    int x=n1,y=0,bx=-1,by=-1,bestk=std::numeric_limits<int>::max();
    auto test=[&](){ if(trace)trace->push_back({x,y}); bool ok=T.max_value()<=0; if(ok&&x+y<bestk){bx=x;by=y;bestk=x+y;} return ok; };
    bool ok=test();
    while(!ok&&y<n2){ apply_ramp(T,G,chains[1][y],+1); ++y; ok=test(); }
    if(!ok) throw std::runtime_error("all queried should be profile feasible");
    while(x>0){
        --x; apply_ramp(T,G,chains[0][x],-1); ok=test();
        while(!ok&&y<n2){ apply_ramp(T,G,chains[1][y],+1); ++y; ok=test(); }
        if(!ok&&y==n2) break;
    }
    if(stats) *stats=T.stats();
    return {prefix_Q(chains,bx,by),true};
}

} // namespace cvar
