#pragma once
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <functional>
#include <limits>
#include <map>
#include <numeric>
#include <optional>
#include <queue>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace cvar {

using Real = long double;
constexpr Real INF = std::numeric_limits<Real>::infinity();
constexpr Real TOL = 1e-12L;

struct Instance {
    std::vector<Real> ell;
    std::vector<Real> u;
    std::vector<int> m;
    std::vector<Real> eps;

    int n() const { return static_cast<int>(ell.size()); }
    void validate() const {
        if (ell.size() != u.size()) throw std::runtime_error("ell/u size mismatch");
        if (m.size() != eps.size()) throw std::runtime_error("m/eps size mismatch");
        for (int i=0;i<n();++i) if (ell[i] > u[i] + TOL) throw std::runtime_error("invalid interval");
        for (size_t j=0;j<m.size();++j) {
            if (m[j] < 1 || m[j] > n()) throw std::runtime_error("invalid tail size");
            if (eps[j] < -TOL) throw std::runtime_error("negative tolerance");
        }
    }
};

struct Solution {
    std::vector<int> Q;
    bool feasible = false;
};

inline std::vector<int> normalize_Q(std::vector<int> q) {
    std::sort(q.begin(), q.end());
    q.erase(std::unique(q.begin(), q.end()), q.end());
    return q;
}

inline std::vector<char> mask_from_Q(int n, const std::vector<int>& Q) {
    std::vector<char> q(n, false);
    for (int i: Q) {
        if (i<0 || i>=n) throw std::runtime_error("query index out of range");
        q[i] = true;
    }
    return q;
}

inline Real tail_sum(std::vector<Real> x, int m) {
    if (m < 0 || m > static_cast<int>(x.size())) throw std::runtime_error("bad m");
    if (m == 0) return 0;
    if (m == static_cast<int>(x.size())) return std::accumulate(x.begin(), x.end(), Real(0));
    std::nth_element(x.begin(), x.begin()+m, x.end(), std::greater<Real>());
    return std::accumulate(x.begin(), x.begin()+m, Real(0));
}

inline std::vector<Real> sorted_desc(std::vector<Real> x) {
    std::sort(x.begin(), x.end(), std::greater<Real>());
    return x;
}

inline std::vector<Real> z_of_Q(const Instance& I, const std::vector<int>& Q) {
    auto q = mask_from_Q(I.n(), Q);
    std::vector<Real> z(I.n());
    for (int i=0;i<I.n();++i) z[i] = q[i] ? I.ell[i] : I.u[i];
    return z;
}

inline Real W_m(const Instance& I, const std::vector<int>& Q, int m) {
    auto z = z_of_Q(I,Q);
    return (tail_sum(z,m) - tail_sum(I.ell,m))/Real(m);
}

inline bool finite_feasible(const Instance& I, const std::vector<int>& Q) {
    auto z = z_of_Q(I,Q);
    for (size_t j=0;j<I.m.size();++j) {
        Real lhs = tail_sum(z,I.m[j]);
        Real rhs = tail_sum(I.ell,I.m[j]) + Real(I.m[j])*I.eps[j];
        if (lhs > rhs + 1e-10L) return false;
    }
    return true;
}

inline bool profile_feasible(const std::vector<Real>& ell, const std::vector<Real>& u,
                             const std::vector<int>& Q, Real eps) {
    int n = static_cast<int>(ell.size());
    Instance I{ell,u,{}, {}};
    auto z = z_of_Q(I,Q);
    auto zs = sorted_desc(z);
    auto es = sorted_desc(ell);
    Real sz=0, se=0;
    for (int m=1;m<=n;++m) {
        sz += zs[m-1]; se += es[m-1];
        if (sz > se + Real(m)*eps + 1e-10L) return false;
    }
    return true;
}

inline std::vector<Real> top_profile(std::vector<Real> x) {
    x = sorted_desc(std::move(x));
    std::vector<Real> p(x.size());
    Real s=0;
    for (size_t i=0;i<x.size();++i) { s += x[i]; p[i]=s; }
    return p;
}

inline Real hinge_sum(const std::vector<Real>& x, Real t) {
    Real s=0;
    for (Real v:x) if (v>t) s += v-t;
    return s;
}

inline std::vector<Real> profile_grid(const std::vector<Real>& ell, Real eps) {
    std::vector<Real> b;
    b.reserve(ell.size());
    for (Real e:ell) b.push_back(e+eps);
    std::sort(b.begin(),b.end());
    b.erase(std::unique(b.begin(), b.end()), b.end());
    std::vector<Real> out = b;
    return out;
}

inline Real phi_max_grid(const std::vector<Real>& ell, const std::vector<Real>& u,
                         const std::vector<int>& Q, Real eps) {
    Instance I{ell,u,{}, {}};
    auto z = z_of_Q(I,Q);
    std::vector<Real> b(ell.size());
    for (size_t i=0;i<ell.size();++i) b[i]=ell[i]+eps;
    auto grid=profile_grid(ell,eps);
    Real mx=-INF;
    for (Real t:grid) mx=std::max(mx, hinge_sum(z,t)-hinge_sum(b,t));
    return mx;
}

inline Real leverage(Real ell, Real u, Real t) {
    return std::max<Real>(0,u-t)-std::max<Real>(0,ell-t);
}

// [v0.2] Degenerate coordinates (u_i == ell_i) never change any certificate and are
// removed from the acquisition ground set (paper, "Degenerate coordinates").
// Every heuristic must respect this, otherwise it wastes queries (audit finding B1).
inline bool nondegenerate(const Instance& I, int i) { return I.u[i]-I.ell[i] > TOL; }

// [v0.2] Exactness contract: all numeric data are integers in fixed-point units.
// With |values| < 2^53, long double arithmetic on sums/differences/max of such data is exact,
// so every reference routine in this header is exact on integral input.
inline bool is_integral_value(Real v) { return std::isfinite(static_cast<double>(v)) && v == std::floor(v); }
inline bool instance_is_integral(const Instance& I) {
    for (Real v: I.ell) if(!is_integral_value(v)) return false;
    for (Real v: I.u) if(!is_integral_value(v)) return false;
    for (Real e: I.eps) if(!is_integral_value(e)) return false;
    return true;
}

struct DominancePoint { int idx; Real d; Real u; };

inline bool dominates(const DominancePoint& a, const DominancePoint& b) {
    return a.d + TOL >= b.d && a.u + TOL >= b.u;
}

// Minimum chain partition for the 2-D product order: sort d desc, tie u desc,
// then greedily partition the u sequence into the minimum number of nonincreasing subsequences.
inline std::vector<std::vector<int>> minimum_chain_partition(const Instance& I) {
    std::vector<DominancePoint> pts;
    for (int i=0;i<I.n();++i) {
        Real d=I.u[i]-I.ell[i];
        if (d > TOL) pts.push_back({i,d,I.u[i]});
    }
    std::sort(pts.begin(),pts.end(),[](const auto&a,const auto&b){
        if (a.d != b.d) return a.d>b.d;
        if (a.u != b.u) return a.u>b.u;
        return a.idx<b.idx;
    });
    std::multimap<Real,int> endings; // current last u -> chain
    std::vector<std::vector<int>> chains;
    for (const auto& p:pts) {
        auto it=endings.lower_bound(p.u); // smallest last >= p.u
        if (it==endings.end()) {
            int c=static_cast<int>(chains.size());
            chains.push_back({p.idx});
            endings.emplace(p.u,c);
        } else {
            int c=it->second;
            endings.erase(it);
            chains[c].push_back(p.idx);
            endings.emplace(p.u,c);
        }
    }
    return chains;
}

inline bool chain_is_valid(const Instance& I, const std::vector<int>& c) {
    for (size_t k=1;k<c.size();++k) {
        DominancePoint a{c[k-1], I.u[c[k-1]]-I.ell[c[k-1]], I.u[c[k-1]]};
        DominancePoint b{c[k], I.u[c[k]]-I.ell[c[k]], I.u[c[k]]};
        if (!dominates(a,b)) return false;
    }
    return true;
}

// Q = first x items of chain 0 and first y items of chain 1, each appended exactly once.
// [v0.3] (audit F6) There was never a duplicate append here (v0.1 and v0.2 are identical in this function);
// the old normalize_Q() call could, however, silently hide an overlapping chain pair.  The chains must be a
// partition of the nondegenerate items, so an overlap is now an error instead of being deduplicated away.
inline std::vector<int> prefix_Q(const std::vector<std::vector<int>>& chains, int x, int y) {
    if (chains.size()!=2) throw std::runtime_error("prefix_Q requires exactly two chains");
    if (x<0 || y<0 || x>static_cast<int>(chains[0].size()) || y>static_cast<int>(chains[1].size()))
        throw std::runtime_error("prefix_Q: prefix length out of range");
    std::vector<int> Q; Q.reserve(x+y);
    Q.insert(Q.end(), chains[0].begin(), chains[0].begin()+x);
    Q.insert(Q.end(), chains[1].begin(), chains[1].begin()+y);
    std::sort(Q.begin(), Q.end());
    if (std::adjacent_find(Q.begin(), Q.end()) != Q.end()) throw std::runtime_error("prefix_Q: chains overlap (not a partition)");
    return Q;
}

// [v0.3] Tail-size contract (audit F7).  The theory is stated for integer tail sizes m.  A confidence level
// alpha is used only when the tail mass (1-alpha)N is an integer; there is no rounding anywhere.
// tail_permille = 1000(1-alpha): alpha=0.99 -> 10, 0.95 -> 50, 0.90 -> 100 (so N must be a multiple of 100).
inline int tail_size_exact(long long N, int tail_permille) {
    if (tail_permille<=0 || tail_permille>1000) throw std::runtime_error("tail_size_exact: tail_permille must be in (0,1000]");
    if ((N*tail_permille)%1000!=0) throw std::runtime_error("tail_size_exact: (1-alpha)N="+std::to_string(N)+"*"+
                                                            std::to_string(tail_permille)+"/1000 is not an integer; choose N accordingly");
    return static_cast<int>(N*tail_permille/1000);
}

template<class Feas>
inline Solution grid_two_chain(const std::vector<std::vector<int>>& chains, Feas feasible) {
    if (chains.size()!=2) throw std::runtime_error("grid_two_chain requires exactly two chains");
    Solution best;
    int bestk=std::numeric_limits<int>::max();
    for(int x=0;x<=static_cast<int>(chains[0].size());++x) {
        for(int y=0;y<=static_cast<int>(chains[1].size());++y) {
            if (x+y>bestk) continue;
            auto Q=prefix_Q(chains,x,y);
            if (feasible(Q)) {
                if (x+y<bestk || (x+y==bestk && Q<best.Q)) {
                    best={Q,true}; bestk=x+y;
                }
            }
        }
    }
    return best;
}

template<class Feas>
inline Solution staircase_two_chain(const std::vector<std::vector<int>>& chains, Feas feasible,
                                    std::vector<std::pair<int,int>>* trace=nullptr) {
    if (chains.size()!=2) throw std::runtime_error("staircase_two_chain requires exactly two chains");
    int n1=chains[0].size(), n2=chains[1].size();
    int x=n1,y=0;
    // [v0.2] Record only the best prefix pair; the query set is rebuilt once at the end.
    // Tie-break among minimum-cardinality states: the first one met by the scan (largest x).
    int bx=-1, by=-1, bestk=std::numeric_limits<int>::max();
    auto test=[&](int a,int b){
        if(trace) trace->push_back({a,b});
        auto Q=prefix_Q(chains,a,b);
        bool ok=feasible(Q);
        if(ok && a+b<bestk) { bx=a; by=b; bestk=a+b; }
        return ok;
    };
    bool ok=test(x,y);
    while(!ok && y<n2) { ++y; ok=test(x,y); }
    if(!ok) throw std::runtime_error("all queried should be feasible for nonnegative tolerance");
    while(x>0) {
        --x;
        ok=test(x,y);
        while(!ok && y<n2) { ++y; ok=test(x,y); }
        if(!ok && y==n2) break;
    }
    return {prefix_Q(chains,bx,by),true};
}

inline Solution brute_force(const Instance& I) {
    int n=I.n();
    if(n>25) throw std::runtime_error("brute_force capped at N<=25");
    for(int k=0;k<=n;++k) {
        std::vector<int> comb(k);
        std::iota(comb.begin(),comb.end(),0);
        if(k==0) { if(finite_feasible(I,{})) return {{},true}; continue; }
        while(true) {
            if(finite_feasible(I,comb)) return {comb,true};
            int pos=k-1;
            while(pos>=0 && comb[pos]==n-k+pos) --pos;
            if(pos<0) break;
            ++comb[pos];
            for(int j=pos+1;j<k;++j) comb[j]=comb[j-1]+1;
        }
    }
    return {{},false};
}

inline Solution brute_force_profile(const std::vector<Real>& ell,const std::vector<Real>& u,Real eps) {
    int n=ell.size();
    if(n>25) throw std::runtime_error("brute_force_profile capped at N<=25");
    for(int k=0;k<=n;++k) {
        std::vector<int> comb(k); std::iota(comb.begin(),comb.end(),0);
        if(k==0) { if(profile_feasible(ell,u,{},eps)) return {{},true}; continue; }
        while(true) {
            if(profile_feasible(ell,u,comb,eps)) return {comb,true};
            int pos=k-1; while(pos>=0 && comb[pos]==n-k+pos) --pos;
            if(pos<0) break;
            ++comb[pos]; for(int j=pos+1;j<k;++j) comb[j]=comb[j-1]+1;
        }
    }
    return {{},false};
}

// Generic exact one-tail baseline via endpoint threshold enumeration.
// Correctness-first implementation sorts leverages at each threshold (O(N^2 log N)).
// [v0.3] (audit F9) This is a REFERENCE implementation only; its runtime is not the O(N^2) proposition.
// The theorem-tight version is one_tail_exact_select() below.
inline Solution one_tail_exact_threshold_sort(const Instance& I) {
    if(I.m.size()!=1) throw std::runtime_error("one_tail_exact requires q=1");
    int m=I.m[0]; Real B=tail_sum(I.ell,m)+Real(m)*I.eps[0];
    std::vector<Real> thresholds;
    thresholds.reserve(2*I.n());
    thresholds.insert(thresholds.end(),I.ell.begin(),I.ell.end());
    thresholds.insert(thresholds.end(),I.u.begin(),I.u.end());
    std::sort(thresholds.begin(),thresholds.end());
    thresholds.erase(std::unique(thresholds.begin(),thresholds.end()),thresholds.end());
    Solution best; int bestk=std::numeric_limits<int>::max();
    for(Real t:thresholds) {
        Real R=Real(m)*t-B;
        for(Real u:I.u) R += std::max<Real>(0,u-t);
        if(R<=TOL) {
            if(0<bestk) {best={{},true}; bestk=0;}
            continue;
        }
        std::vector<std::pair<Real,int>> lev;
        lev.reserve(I.n());
        for(int i=0;i<I.n();++i) lev.push_back({leverage(I.ell[i],I.u[i],t),i});
        std::sort(lev.begin(),lev.end(),[](auto a,auto b){
            if(fabsl(a.first-b.first)>TOL) return a.first>b.first;
            return a.second<b.second;
        });
        Real s=0; std::vector<int>Q;
        for(auto [v,i]:lev) {
            if(v<=TOL) break;
            s+=v; Q.push_back(i);
            if(s+TOL>=R) break;
        }
        if(s+TOL>=R && static_cast<int>(Q.size())<bestk) {
            Q=normalize_Q(Q);
            if(finite_feasible(I,Q)) {best={Q,true};bestk=Q.size();}
        }
    }
    return best;
}

// [v0.3] Minimum k such that the k largest entries of v sum to >= R (INT_MAX if the total is < R).
// Prune-and-search (paper Prop. "One tail level"): partition around the median, keep only the side that
// can contain the cutoff.  The median is found with std::nth_element (introselect: linear on average,
// O(n log n) worst case in libstdc++); the proposition's deterministic O(n) needs a median-of-medians pivot.
// v is scratch space and is reordered.  Exact on integral data.
inline int min_count_reaching(std::vector<Real>& v, Real R) {
    if (R<=0) return 0;
    std::size_t lo=0, hi=v.size(); int taken=0; Real acc=0;
    while (hi-lo>32) {
        const std::size_t mid=lo+(hi-lo)/2;
        std::nth_element(v.begin()+lo, v.begin()+mid, v.begin()+hi, std::greater<Real>());
        Real s=0; for (std::size_t k=lo;k<=mid;++k) s+=v[k];          // [lo,mid] >= v[mid] >= (mid,hi)
        if (acc+s>=R) hi=mid+1;                                          // cutoff inside [lo,mid]
        else { acc+=s; taken+=static_cast<int>(mid+1-lo); lo=mid+1; }   // take the whole upper half
    }
    std::sort(v.begin()+lo, v.begin()+hi, std::greater<Real>());
    for (std::size_t k=lo;k<hi;++k) { acc+=v[k]; ++taken; if (acc>=R) return taken; }
    return std::numeric_limits<int>::max();
}

// [v0.3] Theorem-tight exact one-tail algorithm (audit F9): <=2N endpoint thresholds x O(N) prune-and-search
// = O(N^2) (average-case selection, see min_count_reaching).  The query set is rebuilt once at the best
// threshold with the same tie-break as one_tail_exact_threshold_sort, so both return the SAME set.
// Requires integral (fixed-point) data for exactness.
inline Solution one_tail_exact_select(const Instance& I) {
    if(I.m.size()!=1) throw std::runtime_error("one_tail_exact requires q=1");
    const int n=I.n(), m=I.m[0];
    const Real B=tail_sum(I.ell,m)+Real(m)*I.eps[0];
    std::vector<Real> thresholds; thresholds.reserve(2*n);
    thresholds.insert(thresholds.end(),I.ell.begin(),I.ell.end());
    thresholds.insert(thresholds.end(),I.u.begin(),I.u.end());
    std::sort(thresholds.begin(),thresholds.end());
    thresholds.erase(std::unique(thresholds.begin(),thresholds.end()),thresholds.end());
    int bestk=std::numeric_limits<int>::max(); Real bestt=0; Real bestR=0;
    std::vector<Real> lev; lev.reserve(n);
    for(Real t:thresholds) {
        Real R=Real(m)*t-B;
        for(Real u:I.u) R += std::max<Real>(0,u-t);
        if(R<=TOL) { if(0<bestk){ bestk=0; bestt=t; bestR=R; } continue; }
        lev.clear();
        for(int i=0;i<n;++i){ Real v=leverage(I.ell[i],I.u[i],t); if(v>TOL) lev.push_back(v); }
        const int k=min_count_reaching(lev,R);
        if(k<bestk){ bestk=k; bestt=t; bestR=R; }
    }
    if(bestk==std::numeric_limits<int>::max()) return {};
    if(bestk==0) return {{},true};
    std::vector<std::pair<Real,int>> L; L.reserve(n);
    for(int i=0;i<n;++i) L.push_back({leverage(I.ell[i],I.u[i],bestt),i});
    std::sort(L.begin(),L.end(),[](auto a,auto b){ if(fabsl(a.first-b.first)>TOL) return a.first>b.first; return a.second<b.second; });
    std::vector<int> Q; Real s=0;
    for(int k=0;k<bestk;++k){ Q.push_back(L[k].second); s+=L[k].first; }
    if(s+TOL<bestR) throw std::logic_error("one_tail_exact_select: reconstruction failed");
    Q=normalize_Q(Q);
    if(!finite_feasible(I,Q)) throw std::logic_error("one_tail_exact_select: certificate failed");
    return {Q,true};
}

// [v0.4] Fenwick tree over 0-based positions storing (count, sum).  prefix(pos) covers [0,pos).
struct FenwickCS {
    int n=0; long long totC=0; Real totS=0;
    std::vector<long long> c; std::vector<Real> s;
    explicit FenwickCS(int n_=0){ init(n_); }
    void init(int n_){ n=n_; totC=0; totS=0; c.assign(n+1,0); s.assign(n+1,0); }
    void add(int pos,long long dc,Real ds){ totC+=dc; totS+=ds; for(int i=pos+1;i<=n;i+=i&(-i)){ c[i]+=dc; s[i]+=ds; } }
    void prefix(int pos,long long& cnt,Real& sum) const { cnt=0; sum=0; for(int i=pos;i>0;i-=i&(-i)){ cnt+=c[i]; sum+=s[i]; } }
    void suffix(int pos,long long& cnt,Real& sum) const { long long pc; Real ps; prefix(pos,pc,ps); cnt=totC-pc; sum=totS-ps; }
};

// [v0.4] Deterministic O(N log^2 N) exact algorithm for ONE tail level and ARBITRARY intervals (paper Proposition
// "One tail level, unit costs, arbitrary intervals"; lemmas threshold reduction / sweep invariant / cutoff search /
// tie block).  No chain structure, no selection routine, no randomness.
//   * thresholds T = all endpoint values (degenerate coordinates included), swept in increasing order;
//   * A_t = {d_i>0, l_i >= t} keyed by d_i (Fenwick over d-ranks), B_t = {l_i < t < u_i} keyed by u_i (Fenwick over
//     u-ranks; leverage u_i - t); event order at t: (a) delete u_i = t from B, (b) evaluate k(t), (c) move l_i = t A->B;
//     (TeX v0.4 writes X_t, X, v_X for B_t, B, v_B: B is the budget Tail_m(l) + m eps there; FB is the X-tree.)
//   * cutoff v* = max(v_A, v_B), each by binary search over the STATIC sorted arrays (inactive candidates harmless);
//   * tie block k(t) = C_> + ceil((R - S_>)/v*), with 1 <= ceil(.) <= multiplicity of v* (checked).
// The query set is rebuilt at the FIRST minimising threshold with the tie-break of one_tail_exact_threshold_sort,
// so the three one-tail implementations return identical sets (gate G6).  Exact on integral data; the TOL guards
// only matter for non-integral test data such as the running instance.
inline Solution one_tail_exact_sweep(const Instance& I, std::vector<long long>* kvec=nullptr) {   // [v0.5] kvec: k(t) per threshold (-1 = infinite), for the G11 gate
    if(I.m.size()!=1) throw std::runtime_error("one_tail_exact requires q=1");
    const int n=I.n(), m=I.m[0];
    const Real B=tail_sum(I.ell,m)+Real(m)*I.eps[0];
    std::vector<int> nd; for(int i=0;i<n;++i) if(I.u[i]-I.ell[i]>TOL) nd.push_back(i);
    const int K=nd.size();
    std::vector<int> byD=nd, byU=nd;
    std::sort(byD.begin(),byD.end(),[&](int a,int b){ Real da=I.u[a]-I.ell[a], db=I.u[b]-I.ell[b]; if(da!=db) return da<db; return a<b; });
    std::sort(byU.begin(),byU.end(),[&](int a,int b){ if(I.u[a]!=I.u[b]) return I.u[a]<I.u[b]; return a<b; });
    std::vector<Real> Dv(K), Uv(K); std::vector<int> rD(n,-1), rU(n,-1);
    for(int r=0;r<K;++r){ Dv[r]=I.u[byD[r]]-I.ell[byD[r]]; rD[byD[r]]=r; Uv[r]=I.u[byU[r]]; rU[byU[r]]=r; }
    // thresholds and R(t) = m t + H_u(t) - B, H_u over ALL coordinates
    std::vector<Real> T; T.reserve(2*n); T.insert(T.end(),I.ell.begin(),I.ell.end()); T.insert(T.end(),I.u.begin(),I.u.end());
    std::sort(T.begin(),T.end()); T.erase(std::unique(T.begin(),T.end()),T.end());
    std::vector<Real> us=I.u; std::sort(us.begin(),us.end()); std::vector<Real> suf(n+1,0);
    for(int k=n-1;k>=0;--k) suf[k]=suf[k+1]+us[k];
    auto Hu=[&](Real t){ const int p=std::upper_bound(us.begin(),us.end(),t)-us.begin(); return suf[p]-t*Real(n-p); };
    const int NT=T.size(); std::vector<std::vector<int>> atL(NT), atU(NT);
    for(int i:nd){ atL[std::lower_bound(T.begin(),T.end(),I.ell[i])-T.begin()].push_back(i);
                   atU[std::lower_bound(T.begin(),T.end(),I.u[i])-T.begin()].push_back(i); }
    FenwickCS FA(K), FB(K);
    for(int i:nd) FA.add(rD[i],1,Dv[rD[i]]);
    // S_t restricted to x >= v (strict=false) or x > v (strict=true); comparisons carry TOL only for non-integral data
    auto posGE=[](const std::vector<Real>& a,Real v){ return int(std::lower_bound(a.begin(),a.end(),v-TOL)-a.begin()); };
    auto posGT=[](const std::vector<Real>& a,Real v){ return int(std::upper_bound(a.begin(),a.end(),v+TOL)-a.begin()); };
    auto S=[&](Real v,Real t,bool strict,long long& cnt)->Real{
        long long ca,cb; Real sa,sb;
        FA.suffix(strict? posGT(Dv,v) : posGE(Dv,v), ca, sa);
        FB.suffix(strict? posGT(Uv,v+t) : posGE(Uv,v+t), cb, sb);
        cnt=ca+cb; return sa+sb-t*Real(cb);
    };
    int bestk=std::numeric_limits<int>::max(); Real bestt=0;
    for(int k=0;k<NT;++k){
        const Real t=T[k];
        for(int i:atU[k]) FB.add(rU[i],-1,-I.u[i]);                                   // (a)
        const Real R=Real(m)*t+Hu(t)-B;                                                // (b)
        int kt;
        if(R<=TOL) kt=0;
        else {
            long long ctot; const Real tot=S(0,t,true,ctot);                           // all positive leverages
            if(tot+TOL<R) kt=std::numeric_limits<int>::max();
            else {
                auto pred=[&](Real v){ long long c; return S(v,t,false,c)+TOL>=R; };   // nonincreasing in v
                Real vstar=-INF;
                { int lo=0,hi=K-1,ans=-1; while(lo<=hi){ int mid=lo+(hi-lo)/2; if(pred(Dv[mid])){ans=mid;lo=mid+1;} else hi=mid-1; }
                  if(ans>=0) vstar=Dv[ans]; }
                { int lo=posGT(Uv,t),hi=K-1,ans=-1; while(lo<=hi){ int mid=lo+(hi-lo)/2; if(pred(Uv[mid]-t)){ans=mid;lo=mid+1;} else hi=mid-1; }
                  if(ans>=0) vstar=std::max(vstar,Uv[ans]-t); }
                if(!(vstar>TOL)) throw std::logic_error("one_tail_exact_sweep: cutoff not found");
                long long cgt,cge; const Real sgt=S(vstar,t,true,cgt); const Real sge=S(vstar,t,false,cge);
                (void)sge;
                if(!(sgt+TOL<R)) throw std::logic_error("one_tail_exact_sweep: S_> >= R contradicts maximality of v*");
                long long j=std::max<long long>(1,(long long)std::ceil((R-sgt)/vstar));
                while(j>1 && sgt+Real(j-1)*vstar+TOL>=R) --j;
                while(sgt+Real(j)*vstar+TOL<R) ++j;
                if(j>cge-cgt) throw std::logic_error("one_tail_exact_sweep: tie block exceeds multiplicity of v*");
                kt=int(cgt+j);
            }
        }
        if(kvec) kvec->push_back(kt==std::numeric_limits<int>::max()? -1 : kt);
        if(kt<bestk){ bestk=kt; bestt=t; }
        for(int i:atL[k]){ FA.add(rD[i],-1,-Dv[rD[i]]); FB.add(rU[i],1,I.u[i]); }    // (c)
    }
    if(bestk==std::numeric_limits<int>::max()) return {};
    if(bestk==0) return {{},true};
    std::vector<std::pair<Real,int>> L; L.reserve(n);
    for(int i=0;i<n;++i) L.push_back({leverage(I.ell[i],I.u[i],bestt),i});
    std::sort(L.begin(),L.end(),[](auto a,auto b){ if(fabsl(a.first-b.first)>TOL) return a.first>b.first; return a.second<b.second; });
    std::vector<int> Q; for(int k=0;k<bestk;++k) Q.push_back(L[k].second);
    Q=normalize_Q(Q);
    if(!finite_feasible(I,Q)) throw std::logic_error("one_tail_exact_sweep: certificate failed");
    return {Q,true};
}

// [v0.5] Deterministic O(N log N) exact algorithm for ONE tail level and ARBITRARY intervals (paper Proposition
// "One tail level on general intervals", Lemma "Cutoff by simultaneous descent").  Thresholds, event order and the
// static rank arrays are exactly those of one_tail_exact_sweep; only the cutoff search changes.  The A-items are
// weights on a count/sum segment tree over the d-ranks, the X-items on one over the u-ranks (inactive positions
// weigh 0).  All positions are totally ordered by (leverage value, side, rank); each tree's positions appear in this
// order.  One simultaneous descent keeps two current subtrees and an accumulated weight with the invariant
//   every position outside the current subtrees is accumulated (strictly above the cutoff position p*) or
//   discarded (strictly below p*), and p* lies in the current subtrees,
// where p* is the largest position whose upper set has weight >= R.  Each step descends one subtree by one level or
// removes a leaf, so k(t) = (accumulated positive-weight count) + 1 costs O(log N) instead of O(log^2 N).
inline Solution one_tail_exact_descent(const Instance& I, std::vector<long long>* kvec=nullptr) {
    if(I.m.size()!=1) throw std::runtime_error("one_tail_exact requires q=1");
    const int n=I.n(), m=I.m[0];
    const Real B=tail_sum(I.ell,m)+Real(m)*I.eps[0];
    std::vector<int> nd; for(int i=0;i<n;++i) if(I.u[i]-I.ell[i]>TOL) nd.push_back(i);
    const int K=nd.size();
    std::vector<int> byD=nd, byU=nd;
    std::sort(byD.begin(),byD.end(),[&](int a,int b){ Real da=I.u[a]-I.ell[a], db=I.u[b]-I.ell[b]; if(da!=db) return da<db; return a<b; });
    std::sort(byU.begin(),byU.end(),[&](int a,int b){ if(I.u[a]!=I.u[b]) return I.u[a]<I.u[b]; return a<b; });
    std::vector<Real> Dv(K), Uv(K); std::vector<int> rD(n,-1), rU(n,-1);
    for(int r=0;r<K;++r){ Dv[r]=I.u[byD[r]]-I.ell[byD[r]]; rD[byD[r]]=r; Uv[r]=I.u[byU[r]]; rU[byU[r]]=r; }
    std::vector<Real> T; T.reserve(2*n); T.insert(T.end(),I.ell.begin(),I.ell.end()); T.insert(T.end(),I.u.begin(),I.u.end());
    std::sort(T.begin(),T.end()); T.erase(std::unique(T.begin(),T.end()),T.end());
    std::vector<Real> us=I.u; std::sort(us.begin(),us.end()); std::vector<Real> suf(n+1,0);
    for(int k=n-1;k>=0;--k) suf[k]=suf[k+1]+us[k];
    auto Hu=[&](Real t){ const int p=std::upper_bound(us.begin(),us.end(),t)-us.begin(); return suf[p]-t*Real(n-p); };
    const int NT=T.size(); std::vector<std::vector<int>> atL(NT), atU(NT);
    for(int i:nd){ atL[std::lower_bound(T.begin(),T.end(),I.ell[i])-T.begin()].push_back(i);
                   atU[std::lower_bound(T.begin(),T.end(),I.u[i])-T.begin()].push_back(i); }
    // two count/sum segment trees over positions [0,base); positions >= K are padding (weight 0, key +inf)
    int base=1; while(base<std::max(K,1)) base<<=1;
    std::vector<long long> cA(2*base,0), cX(2*base,0); std::vector<Real> sA(2*base,0), sX(2*base,0);
    auto upd=[&](std::vector<long long>& c,std::vector<Real>& s,int pos,long long dc,Real ds){
        int p=base+pos; c[p]+=dc; s[p]+=ds; for(p>>=1;p;p>>=1){ c[p]=c[2*p]+c[2*p+1]; s[p]=s[2*p]+s[2*p+1]; } };
    for(int i:nd){ cA[base+rD[i]]=1; sA[base+rD[i]]=Dv[rD[i]]; }
    for(int p=base-1;p>=1;--p){ cA[p]=cA[2*p]+cA[2*p+1]; sA[p]=sA[2*p]+sA[2*p+1]; }
    struct Cur { int p, lo, len; bool empty; };
    const Cur EMPTY{0,0,0,true};
    auto keyA=[&](int j)->Real{ return j<K? Dv[j] : INF; };
    auto keyX=[&](int j,Real t)->Real{ return j<K? Uv[j]-t : INF; };
    // refined order: value, then side (A=0 < X=1), then rank
    auto above=[&](Real va,int sa,int ja,Real vb,int sb,int jb){ if(va!=vb) return va>vb; if(sa!=sb) return sa>sb; return ja>jb; };
    auto right=[&](const Cur& c){ return c.len==1? c : Cur{2*c.p+1, c.lo+c.len/2, c.len/2, false}; };
    auto left =[&](const Cur& c){ return c.len==1? EMPTY : Cur{2*c.p, c.lo, c.len/2, false}; };
    // k(t) for 0 < R <= total positive leverage, by one simultaneous descent
    auto cutoff=[&](Real t,Real R)->long long{
        Cur a{1,0,base,false}, x{1,0,base,false};
        Real acc=0; long long accC=0;
        auto w=[&](int side,const Cur& c)->Real{ if(c.empty) return 0; return side==0? sA[c.p] : sX[c.p]-t*Real(cX[c.p]); };
        auto cn=[&](int side,const Cur& c)->long long{ if(c.empty) return 0; return side==0? cA[c.p] : cX[c.p]; };
        for(int guard=0;;++guard){
            if(guard>8*64) throw std::logic_error("one_tail_exact_descent: descent does not terminate");
            const bool leafA=!a.empty && a.len==1, leafX=!x.empty && x.len==1;
            if((a.empty && leafX) || (x.empty && leafA)) break;                   // one position left: p*
            if(a.empty && x.empty) throw std::logic_error("one_tail_exact_descent: lost the cutoff position");
            const Cur aR = a.empty? a : right(a), xR = x.empty? x : right(x);
            bool muA;                                                             // A's right part starts higher
            if(a.empty) muA=false; else if(x.empty) muA=true;
            else muA = above(keyA(aR.lo),0,aR.lo, keyX(xR.lo,t),1,xR.lo);
            Cur& mu = muA? a : x; Cur& eta = muA? x : a;
            const int sMu = muA? 0 : 1, sEta = muA? 1 : 0;
            const Cur muR = muA? aR : xR, etaR = muA? xR : aR;
            const Real wMuR = w(sMu,muR); const long long cMuR = cn(sMu,muR);
            if(!eta.empty && eta.len>1){                                          // eta internal
                if(acc + wMuR + w(sEta,etaR) + TOL < R){ acc+=wMuR; accC+=cMuR; mu=left(mu); }   // mu_R above p*
                else eta=right(eta);                                                             // eta_L below p*
            } else {                                                              // eta a leaf or empty
                if(acc + wMuR + TOL >= R){ eta=EMPTY; mu=right(mu); }                            // eta, mu_L below p*
                else { acc+=wMuR; accC+=cMuR; mu=left(mu); }                                     // mu_R above p*
            }
        }
        return accC+1;
    };
    int bestk=std::numeric_limits<int>::max(); Real bestt=0;
    for(int k=0;k<NT;++k){
        const Real t=T[k];
        for(int i:atU[k]) upd(cX,sX,rU[i],-1,-I.u[i]);                                  // (a)
        const Real R=Real(m)*t+Hu(t)-B;                                                   // (b)
        int kt;
        if(R<=TOL) kt=0;
        else {
            const Real tot=sA[1]+sX[1]-t*Real(cX[1]);
            kt = (tot+TOL<R)? std::numeric_limits<int>::max() : (int)cutoff(t,R);
        }
        if(kvec) kvec->push_back(kt==std::numeric_limits<int>::max()? -1 : kt);
        if(kt<bestk){ bestk=kt; bestt=t; }
        for(int i:atL[k]){ upd(cA,sA,rD[i],-1,-Dv[rD[i]]); upd(cX,sX,rU[i],1,I.u[i]); }  // (c)
    }
    if(bestk==std::numeric_limits<int>::max()) return {};
    if(bestk==0) return {{},true};
    std::vector<std::pair<Real,int>> L; L.reserve(n);
    for(int i=0;i<n;++i) L.push_back({leverage(I.ell[i],I.u[i],bestt),i});
    std::sort(L.begin(),L.end(),[](auto a,auto b){ if(fabsl(a.first-b.first)>TOL) return a.first>b.first; return a.second<b.second; });
    std::vector<int> Q; for(int k=0;k<bestk;++k) Q.push_back(L[k].second);
    Q=normalize_Q(Q);
    if(!finite_feasible(I,Q)) throw std::logic_error("one_tail_exact_descent: certificate failed");
    return {Q,true};
}

// [v0.2] Generic "query along a fixed order until certified".  Feasibility is monotone along
// any fixed order (each reveal lowers one coordinate of z), so the shortest certified prefix is
// found by binary search with O(log N) oracle calls instead of a linear scan (v0.1 was O(N) calls).
template<class Feas>
inline std::vector<int> order_until_feasible_bs(const std::vector<int>& order, Feas feasible) {
    std::vector<int> Q;
    if(feasible(Q)) return Q;
    int lo=1, hi=static_cast<int>(order.size());           // answer in [1,hi]; prefix hi assumed feasible
    auto pref=[&](int k){ return std::vector<int>(order.begin(),order.begin()+k); };
    if(!feasible(pref(hi))) return normalize_Q(pref(hi));  // should not happen for eps>=0
    while(lo<hi){ int mid=lo+(hi-lo)/2; if(feasible(pref(mid))) hi=mid; else lo=mid+1; }
    return normalize_Q(pref(lo));
}

inline std::vector<int> order_until_feasible(const Instance& I, std::vector<int> order) {
    return order_until_feasible_bs(order,[&](const std::vector<int>&Q){return finite_feasible(I,Q);});
}

// [v0.2] Orders exclude degenerate items (audit B1: v0.1 TOP-u queried [20,20]-type items first).
inline std::vector<int> order_top_u(const std::vector<Real>& ell,const std::vector<Real>& u) {
    std::vector<int> ord;
    for(int i=0;i<(int)u.size();++i) if(u[i]-ell[i]>TOL) ord.push_back(i);
    std::sort(ord.begin(),ord.end(),[&](int a,int b){
        if(u[a] != u[b]) return u[a]>u[b];
        Real da=u[a]-ell[a], db=u[b]-ell[b];
        if(da != db) return da>db;
        return a<b;
    });
    return ord;
}
inline std::vector<int> order_top_d(const std::vector<Real>& ell,const std::vector<Real>& u) {
    std::vector<int> ord;
    for(int i=0;i<(int)u.size();++i) if(u[i]-ell[i]>TOL) ord.push_back(i);
    std::sort(ord.begin(),ord.end(),[&](int a,int b){
        Real da=u[a]-ell[a], db=u[b]-ell[b];
        if(da != db) return da>db;
        if(u[a] != u[b]) return u[a]>u[b];
        return a<b;
    });
    return ord;
}

// v0.2 versions (binary search + generic finite_feasible, O(qN) per test with vector copies);
// kept as references for the differential gate.  top_u/top_d below use the O(N) merge oracle.
inline std::vector<int> top_u_reference(const Instance& I) { return order_until_feasible(I,order_top_u(I.ell,I.u)); }
inline std::vector<int> top_d_reference(const Instance& I) { return order_until_feasible(I,order_top_d(I.ell,I.u)); }

inline std::vector<int> screen_eps(const Instance& I) {
    std::vector<char> q(I.n(),false);
    auto es=sorted_desc(I.ell);
    for(size_t j=0;j<I.m.size();++j) {
        Real c=es[I.m[j]-1]+I.eps[j];
        for(int i=0;i<I.n();++i) if(nondegenerate(I,i) && I.u[i]>c+TOL) q[i]=true;   // [v0.2] skip degenerate
    }
    std::vector<int> Q; for(int i=0;i<I.n();++i) if(q[i]) Q.push_back(i);
    return Q;
}

// [v0.2] O(N)-per-test complete-profile oracle for prefixes of a FIXED order (fair baseline timing):
// presort ell and u once; a test filters both sorted lists by "revealed?" and merges them
// (complete profile with one chain).  Target r_m = sum_{k<=m} bench_(k).
struct PrefixProfileOracle {
    std::vector<int> byEll, byU;          // item ids sorted by ell desc / u desc
    std::vector<Real> ell, u, rhs;        // rhs[m-1] = r_m
    std::vector<int> pos;                 // position of item in the order (INT_MAX if not in order)
    PrefixProfileOracle(const std::vector<Real>& e,const std::vector<Real>& uu,const std::vector<Real>& bench,const std::vector<int>& order)
        : ell(e), u(uu) {
        const int n=e.size(); byEll.resize(n); byU.resize(n);
        std::iota(byEll.begin(),byEll.end(),0); std::iota(byU.begin(),byU.end(),0);
        std::sort(byEll.begin(),byEll.end(),[&](int a,int b){return e[a]>e[b];});
        std::sort(byU.begin(),byU.end(),[&](int a,int b){return uu[a]>uu[b];});
        auto bs=sorted_desc(bench); rhs.resize(n); Real s=0; for(int k=0;k<n;++k){ s+=bs[k]; rhs[k]=s; }
        pos.assign(n,std::numeric_limits<int>::max()); for(size_t k=0;k<order.size();++k) pos[order[k]]=k;
    }
    bool prefix_feasible(int k) const {     // reveal the first k items of the order
        const int n=ell.size(); int a=0,b=0; Real s=0;
        for(int m=0;m<n;++m){
            while(a<n && pos[byEll[a]]>=k) ++a;          // next revealed item by ell
            while(b<n && pos[byU[b]]<k) ++b;              // next unrevealed item by u
            Real va = a<n? ell[byEll[a]] : -INF, vb = b<n? u[byU[b]] : -INF;
            if(va>=vb){ s+=va; ++a; } else { s+=vb; ++b; }
            if(s>rhs[m]+1e-10L) return false;
        }
        return true;
    }
};
template<class Oracle>
inline std::vector<int> order_until_feasible_prefix(const std::vector<int>& order,const Oracle& O){
    if(O.prefix_feasible(0)) return {};
    int lo=1, hi=order.size();
    while(lo<hi){ int mid=lo+(hi-lo)/2; if(O.prefix_feasible(mid)) hi=mid; else lo=mid+1; }
    return normalize_Q(std::vector<int>(order.begin(),order.begin()+lo));
}

// [v0.3] Fair finite-q prefix oracle (audit step 4): the same presorted merge as PrefixProfileOracle, but the
// running top sum is compared with B_j = Tail_{m_j}(ell)+m_j eps_j only at the q requested ranks, and the
// merge stops at rank max_j m_j.  O(N log N) preprocessing, O(N) per test, independent of q.
struct PrefixFiniteOracle {
    std::vector<int> byEll, byU, pos, ms;          // ms: requested ranks, ascending
    std::vector<Real> ell, u, B;                   // B aligned with ms
    PrefixFiniteOracle(const Instance& I,const std::vector<int>& order) : ell(I.ell), u(I.u) {
        const int n=I.n(); byEll.resize(n); byU.resize(n);
        std::iota(byEll.begin(),byEll.end(),0); std::iota(byU.begin(),byU.end(),0);
        std::sort(byEll.begin(),byEll.end(),[&](int a,int b){return ell[a]>ell[b];});
        std::sort(byU.begin(),byU.end(),[&](int a,int b){return u[a]>u[b];});
        std::vector<Real> es=ell; std::sort(es.begin(),es.end(),std::greater<Real>());
        std::vector<Real> pre(n+1,0); for(int k=0;k<n;++k) pre[k+1]=pre[k]+es[k];
        std::vector<std::pair<int,Real>> lv;
        for(std::size_t j=0;j<I.m.size();++j) lv.push_back({I.m[j], pre[I.m[j]]+Real(I.m[j])*I.eps[j]});
        std::sort(lv.begin(),lv.end());
        for(auto [m,b]:lv){ ms.push_back(m); B.push_back(b); }
        pos.assign(n,std::numeric_limits<int>::max()); for(std::size_t k=0;k<order.size();++k) pos[order[k]]=k;
    }
    bool prefix_feasible(int k) const {             // reveal the first k items of the order
        const int n=ell.size(); int a=0,b=0; std::size_t j=0; Real s=0;
        const int mmax = ms.empty()? 0 : ms.back();
        for(int r=1;r<=mmax;++r){
            while(a<n && pos[byEll[a]]>=k) ++a;          // next revealed item by ell
            while(b<n && pos[byU[b]]<k) ++b;              // next unrevealed item by u
            Real va = a<n? ell[byEll[a]] : -INF, vb = b<n? u[byU[b]] : -INF;
            if(va>=vb){ s+=va; ++a; } else { s+=vb; ++b; }
            while(j<ms.size() && ms[j]==r){ if(s>B[j]+1e-10L) return false; ++j; }
        }
        return true;
    }
};

inline std::vector<int> top_u(const Instance& I) { auto o=order_top_u(I.ell,I.u); return order_until_feasible_prefix(o,PrefixFiniteOracle(I,o)); }
inline std::vector<int> top_d(const Instance& I) { auto o=order_top_d(I.ell,I.u); return order_until_feasible_prefix(o,PrefixFiniteOracle(I,o)); }
inline std::vector<int> best2(const Instance& I) {
    auto a=top_u(I), b=top_d(I); return a.size()<=b.size()? a : b;
}

// [v0.2] Complete-profile versions of the order heuristics (v0.1 had finite-q only).
inline std::vector<int> top_u_profile(const std::vector<Real>&ell,const std::vector<Real>&u,Real eps){
    std::vector<Real> b(ell.size()); for(size_t i=0;i<b.size();++i) b[i]=ell[i]+eps;
    auto ord=order_top_u(ell,u); return order_until_feasible_prefix(ord,PrefixProfileOracle(ell,u,b,ord));
}
inline std::vector<int> top_d_profile(const std::vector<Real>&ell,const std::vector<Real>&u,Real eps){
    std::vector<Real> b(ell.size()); for(size_t i=0;i<b.size();++i) b[i]=ell[i]+eps;
    auto ord=order_top_d(ell,u); return order_until_feasible_prefix(ord,PrefixProfileOracle(ell,u,b,ord));
}
inline std::vector<int> best2_profile(const std::vector<Real>&ell,const std::vector<Real>&u,Real eps){
    auto a=top_u_profile(ell,u,eps), b=top_d_profile(ell,u,eps); return a.size()<=b.size()? a : b;
}
// SCREEN-eps for the complete profile: union over m of {u_i > ell_(m)+eps} = {u_i > min ell + eps}.
inline std::vector<int> screen_profile(const std::vector<Real>&ell,const std::vector<Real>&u,Real eps){
    Real c=*std::min_element(ell.begin(),ell.end())+eps; std::vector<int>Q;
    for(int i=0;i<(int)u.size();++i) if(u[i]-ell[i]>TOL && u[i]>c+TOL) Q.push_back(i);
    return Q;
}

inline Real finite_violation(const Instance& I,const std::vector<int>&Q) {
    auto z=z_of_Q(I,Q); Real v=0;
    for(size_t j=0;j<I.m.size();++j) {
        Real B=tail_sum(I.ell,I.m[j])+Real(I.m[j])*I.eps[j];
        v += std::max<Real>(0, tail_sum(z,I.m[j])-B)/Real(I.m[j]);
    }
    return v;
}

// [v0.2] v0.1 implementation kept verbatim as the reference for differential tests (O(N^3 q)).
inline std::vector<int> greedy_tail_reference(const Instance& I) {
    std::vector<int> Q; std::vector<char> used(I.n(),false);
    while(!finite_feasible(I,Q)) {
        Real cur=finite_violation(I,Q), bestgain=-1; int best=-1;
        for(int i=0;i<I.n();++i) if(!used[i] && I.u[i]-I.ell[i]>TOL) {
            auto QQ=Q; QQ.push_back(i);
            Real gain=cur-finite_violation(I,QQ);
            if(gain>bestgain+TOL || (fabsl(gain-bestgain)<=TOL && (best<0 || I.u[i]>I.u[best]+TOL || (fabsl(I.u[i]-I.u[best])<=TOL && i<best)))) {
                bestgain=gain; best=i;
            }
        }
        if(best<0) throw std::runtime_error("greedy_tail stuck");
        used[best]=true; Q.push_back(best);
    }
    return normalize_Q(Q);
}

// [v0.2] Same objective and tie-break as greedy_tail_reference, but each greedy pass is O(qN):
// replacing one coordinate v=u_i by v'=ell_i<=v changes a top-m sum T (m-th largest a,
// (m+1)-th largest b, b=-inf if m=N) to  T' = T - v + max(v', b)  if v >= a,  else T' = T.
inline std::vector<int> greedy_tail(const Instance& I) {
    const int n=I.n(), q=static_cast<int>(I.m.size());
    std::vector<Real> z=I.u, B(q), T(q), a(q), b(q), zs(n);
    for(int j=0;j<q;++j) B[j]=tail_sum(I.ell,I.m[j])+Real(I.m[j])*I.eps[j];
    std::vector<char> used(n,false); std::vector<int> Q;
    while(true){
        for(int j=0;j<q;++j){
            const int m=I.m[j]; zs=z;
            std::nth_element(zs.begin(),zs.begin()+(m-1),zs.end(),std::greater<Real>());
            a[j]=zs[m-1]; Real s=0; for(int k=0;k<m;++k) s+=zs[k]; T[j]=s;
            b[j]= (m<n)? *std::max_element(zs.begin()+m,zs.end()) : -INF;
        }
        bool feas=true; Real cur=0;
        for(int j=0;j<q;++j){ if(T[j]>B[j]+1e-10L) feas=false; cur+=std::max<Real>(0,T[j]-B[j])/Real(I.m[j]); }
        if(feas) break;
        Real bestgain=-1; int best=-1;
        for(int i=0;i<n;++i) if(!used[i] && nondegenerate(I,i)) {
            Real nv=0;
            for(int j=0;j<q;++j){
                Real Tn = (z[i]>=a[j]) ? T[j]-z[i]+std::max(I.ell[i],b[j]) : T[j];
                nv += std::max<Real>(0,Tn-B[j])/Real(I.m[j]);
            }
            Real gain=cur-nv;
            if(gain>bestgain+TOL || (fabsl(gain-bestgain)<=TOL && (best<0 || I.u[i]>I.u[best]+TOL || (fabsl(I.u[i]-I.u[best])<=TOL && i<best)))) {
                bestgain=gain; best=i;
            }
        }
        if(best<0) throw std::runtime_error("greedy_tail stuck");
        used[best]=true; Q.push_back(best); z[best]=I.ell[best];
    }
    return normalize_Q(Q);
}

// [v0.2] v0.1 eager implementation kept as reference (O(N^2 M)).
inline std::vector<int> greedy_hinge_profile_reference(const std::vector<Real>&ell,const std::vector<Real>&u,Real eps) {
    int n=ell.size(); auto grid=profile_grid(ell,eps);
    std::vector<Real> b(n); for(int i=0;i<n;++i)b[i]=ell[i]+eps;
    std::vector<Real> rem(grid.size());
    for(size_t k=0;k<grid.size();++k) rem[k]=std::max<Real>(0,hinge_sum(u,grid[k])-hinge_sum(b,grid[k]));
    std::vector<int>Q; std::vector<char>used(n,false);
    auto done=[&](){for(Real r:rem)if(r>TOL)return false;return true;};
    while(!done()) {
        Real bestgain=-1; int best=-1;
        for(int i=0;i<n;++i) if(!used[i] && u[i]-ell[i]>TOL) {
            Real gain=0;
            for(size_t k=0;k<grid.size();++k) gain += std::min(rem[k], leverage(ell[i],u[i],grid[k]));
            if(gain>bestgain+TOL || (fabsl(gain-bestgain)<=TOL && (best<0 || u[i]>u[best]+TOL || (fabsl(u[i]-u[best])<=TOL && i<best)))) {
                bestgain=gain;best=i;
            }
        }
        if(best<0 || bestgain<=TOL) throw std::runtime_error("greedy_hinge stuck");
        used[best]=true;Q.push_back(best);
        for(size_t k=0;k<grid.size();++k) rem[k]=std::max<Real>(0,rem[k]-leverage(ell[best],u[best],grid[k]));
    }
    return normalize_Q(Q);
}

// [v0.2] Lazy (Minoux) greedy for the monotone submodular coverage f(Q)=sum_t min(r_t, sum_Q lambda_i(t)).
// Stale gains are upper bounds, keys are (gain desc, u desc, index asc); on integral data this selects
// exactly the same item as greedy_hinge_profile_reference at every step.
// General benchmark vector b (complete profile with target r_m = Tail_m(b)); grid = unique(b).
inline std::vector<int> greedy_hinge_bench(const std::vector<Real>&ell,const std::vector<Real>&u,const std::vector<Real>& b);
inline std::vector<int> greedy_hinge_profile(const std::vector<Real>&ell,const std::vector<Real>&u,Real eps) {
    std::vector<Real> b(ell.size()); for(size_t i=0;i<ell.size();++i) b[i]=ell[i]+eps;
    return greedy_hinge_bench(ell,u,b);
}
inline std::vector<int> greedy_hinge_bench(const std::vector<Real>&ell,const std::vector<Real>&u,const std::vector<Real>& b) {
    const int n=ell.size();
    std::vector<Real> grid=b; std::sort(grid.begin(),grid.end()); grid.erase(std::unique(grid.begin(),grid.end()),grid.end());
    const int M=grid.size();
    // rem_t = (H_u(t)-H_b(t))_+ on the grid, computed by sorting (O(N log N)).
    auto hinge_all=[&](std::vector<Real> x){
        std::sort(x.begin(),x.end()); std::vector<Real> suf(n+1,0);
        for(int k=n-1;k>=0;--k) suf[k]=suf[k+1]+x[k];
        std::vector<Real> h(M);
        for(int k=0;k<M;++k){ int p=std::upper_bound(x.begin(),x.end(),grid[k])-x.begin(); h[k]=suf[p]-grid[k]*Real(n-p); }
        return h;
    };
    auto Hu=hinge_all(u), Hb=hinge_all(b);
    std::vector<Real> rem(M); for(int k=0;k<M;++k) rem[k]=std::max<Real>(0,Hu[k]-Hb[k]);
    auto gain_of=[&](int i){ Real g=0; for(int k=0;k<M;++k){ Real lam=leverage(ell[i],u[i],grid[k]); if(lam<=0) continue; g+=std::min(rem[k],lam);} return g; };
    struct Key{ Real g; Real u; int i; };
    auto less=[](const Key&x,const Key&y){ if(x.g!=y.g) return x.g<y.g; if(x.u!=y.u) return x.u<y.u; return x.i>y.i; };
    std::priority_queue<Key,std::vector<Key>,decltype(less)> pq(less);
    for(int i=0;i<n;++i) if(u[i]-ell[i]>TOL) pq.push({gain_of(i),u[i],i});
    auto done=[&](){ for(Real r:rem) if(r>TOL) return false; return true; };
    std::vector<int> Q;
    while(!done()){
        if(pq.empty()) throw std::runtime_error("greedy_hinge (lazy) stuck");
        Key top=pq.top(); pq.pop();
        Key fresh{gain_of(top.i),top.u,top.i};
        if(pq.empty() || !less(fresh,pq.top())) {
            if(fresh.g<=TOL) throw std::runtime_error("greedy_hinge (lazy) zero gain");
            Q.push_back(fresh.i);
            for(int k=0;k<M;++k) rem[k]=std::max<Real>(0,rem[k]-leverage(ell[fresh.i],u[fresh.i],grid[k]));
        } else pq.push(fresh);
    }
    return normalize_Q(Q);
}

inline Instance running_A() {
    return {{7,6,5.2L,5.5L,7,8.5L},{8,7,6,7,8.5L,10},{2},{0.25L}};
}

inline std::pair<std::vector<Real>,std::vector<Real>> running_intervals() {
    return {{7,6,5.2L,5.5L,7,8.5L},{8,7,6,7,8.5L,10}};
}

// Synthetic h<=2 generator directly in loss space. It creates two valid dominance chains,
// then shuffles item order. Useful for algorithmic differential testing independently of factor construction.
inline Instance random_two_chain_instance(std::mt19937_64& rng,int n,int q=1) {
    std::uniform_real_distribution<double> baseD(0.2,3.0), baseU(5.0,20.0), step(0.01,0.7);
    int n1=n/2,n2=n-n1;
    std::vector<std::pair<Real,Real>> du;
    for(int c=0;c<2;++c) {
        int nc=(c==0?n1:n2);
        Real d=baseD(rng)+Real(nc)*0.5L;
        Real u=baseU(rng)+Real(nc)*0.8L;
        for(int k=0;k<nc;++k) {
            du.push_back({d,u});
            d=std::max<Real>(0.05L,d-Real(step(rng)));
            u=u-Real(step(rng));
        }
    }
    std::shuffle(du.begin(),du.end(),rng);
    Instance I; I.ell.resize(n);I.u.resize(n);
    for(int i=0;i<n;++i){I.u[i]=du[i].second;I.ell[i]=du[i].second-du[i].first;}
    std::uniform_int_distribution<int> md(1,n);
    for(int j=0;j<q;++j){I.m.push_back(md(rng));I.eps.push_back(Real(step(rng)));}
    // dedup/sort tail levels to avoid duplicate constraints in fuzz output
    std::vector<std::pair<int,Real>> me;
    for(int j=0;j<q;++j)me.push_back({I.m[j],I.eps[j]});
    std::sort(me.begin(),me.end()); I.m.clear();I.eps.clear();
    for(auto [m,e]:me){ if(!I.m.empty()&&I.m.back()==m) I.eps.back()=std::min(I.eps.back(),e); else {I.m.push_back(m);I.eps.push_back(e);} }
    return I;
}



class CountSumTree {
    int M=0, base=1;
    std::vector<long long> cnt;
    std::vector<Real> sum;
    std::vector<Real> values;
    std::vector<int> idxL, idxU;       // [v0.5] per-item leaf indices of ell_i and u_i (the v0.4 std::map lookup per update is gone)
    mutable long long visits_=0;       // [v0.3] node visits of the grouped batch query (for the q-scaling panel)

    // [v0.3] Grouped descent (audit F8, paper Lemma "Batched top-tail queries"): the targets reaching a node
    // are the contiguous block ms[a..b) of the SORTED rank array; ranks are kept absolute and `consumed`
    // counts the larger values already taken, so a block is split by one binary search and nothing is copied.
    // Visited nodes: sum_d min(2^d, q); binary-search cost obeys the same bound -> O(q[1+log(1+N/q)]).
    void grouped_rec(int node,int l,int r,int a,int b,long long consumed,Real offset,const int* ms,Real* out) const {
        ++visits_;
        if(l+1==r){
            if(l>=M) throw std::runtime_error("rank reached padding leaf");
            for(int k=a;k<b;++k) out[k]=offset+Real(ms[k]-consumed)*values[l];
            return;
        }
        const int mid=(l+r)/2, rc=node*2+1; const long long cr=cnt[rc];
        const int s=static_cast<int>(std::upper_bound(ms+a,ms+b,consumed+cr)-ms);   // [a,s) go right
        if(s>a) grouped_rec(rc,mid,r,a,s,consumed,offset,ms,out);
        if(b>s) grouped_rec(node*2,l,mid,s,b,consumed+cr,offset+sum[rc],ms,out);
    }
public:
    CountSumTree()=default;
    explicit CountSumTree(const Instance&I,const std::vector<Real>&z){build(I,z);}
    void build(const Instance&I,const std::vector<Real>&z){
        values=I.ell;values.insert(values.end(),I.u.begin(),I.u.end());
        std::sort(values.begin(),values.end());values.erase(std::unique(values.begin(),values.end()),values.end());
        M=values.size();base=1;while(base<M)base<<=1;
        cnt.assign(2*base,0);sum.assign(2*base,0);
        const int n=I.n(); idxL.resize(n); idxU.resize(n);
        for(int i=0;i<n;++i){ idxL[i]=index_of(I.ell[i]); idxU[i]=index_of(I.u[i]); }
        for(Real v:z){ const int p=base+index_of(v); cnt[p]+=1; sum[p]+=v; }               // [v0.5] O(N) bottom-up build
        for(int p=base-1;p>=1;--p){ cnt[p]=cnt[2*p]+cnt[2*p+1]; sum[p]=sum[2*p]+sum[2*p+1]; }
    }
    int index_of(Real v) const {
        auto it=std::lower_bound(values.begin(),values.end(),v);
        if(it==values.end()||*it!=v) throw std::runtime_error("value not compressed");
        return static_cast<int>(it-values.begin());
    }
    void add_at(int idx,int dc){
        int p=base+idx;cnt[p]+=dc;sum[p]+=Real(dc)*values[idx];
        for(p>>=1;p;p>>=1){cnt[p]=cnt[p*2]+cnt[p*2+1];sum[p]=sum[p*2]+sum[p*2+1];}
    }
    void add(Real v,int dc){ add_at(index_of(v),dc); }
    void replace(Real oldv,Real newv){if(oldv==newv)return;add(oldv,-1);add(newv,1);}
    // [v0.5] reveal / unreveal item i (z_i: u_i -> ell_i and back) through its precomputed leaf indices
    void item_to_lower(int i){ if(idxL[i]!=idxU[i]){ add_at(idxU[i],-1); add_at(idxL[i],1); } }
    void item_to_upper(int i){ if(idxL[i]!=idxU[i]){ add_at(idxL[i],-1); add_at(idxU[i],1); } }
    // [v0.3] Theorem-tight batch query.  ms must be sorted ascending with 1 <= ms[k] <= count.
    void batch_top_sums_grouped(const std::vector<int>& ms, std::vector<Real>& out) const {
        out.resize(ms.size());
        if(ms.empty()) return;
        if(ms.front()<1 || ms.back()>cnt[1]) throw std::runtime_error("bad batch rank");
        for(std::size_t k=1;k<ms.size();++k) if(ms[k]<ms[k-1]) throw std::runtime_error("batch ranks must be sorted");
        grouped_rec(1,0,base,0,static_cast<int>(ms.size()),0,0,ms.data(),out.data());
    }
    long long grouped_visits() const { return visits_; }
    void reset_visits() const { visits_=0; }
    // v0.2 per-target descent (every target routed independently, vectors copied per node: O(q log N)
    // node work plus allocation).  Kept as the reference for differential tests and the q-scaling panel.
    std::vector<Real> batch_top_sums(const std::vector<int>& ms) const {
        std::vector<Real> ans(ms.size());
        std::vector<std::pair<int,int>> t; t.reserve(ms.size());
        for(size_t j=0;j<ms.size();++j){if(ms[j]<0||ms[j]>cnt[1])throw std::runtime_error("bad batch rank");t.push_back({ms[j],(int)j});}
        // Tree contains padding leaves; recurse over [0,base), but padded leaves have zero count.
        // values access only occurs at occupied leaves, all of which are < M.
        std::function<void(int,int,int,const std::vector<std::pair<int,int>>&,Real)> rec;
        rec=[&](int node,int l,int r,const auto& targets,Real offset){
            if(targets.empty())return;
            if(l+1==r){
                if(l>=M) throw std::runtime_error("rank reached padding leaf");
                for(auto [rank,idx]:targets)ans[idx]=offset+Real(rank)*values[l];
                return;
            }
            int mid=(l+r)/2,rc=node*2+1;long long cr=cnt[rc];Real sr=sum[rc];
            std::vector<std::pair<int,int>> goR,goL;goR.reserve(targets.size());goL.reserve(targets.size());
            for(auto [rank,idx]:targets){if(rank<=cr)goR.push_back({rank,idx});else goL.push_back({rank-(int)cr,idx});}
            rec(node*2,l,mid,goL,offset+sr);rec(rc,mid,r,goR,offset);
        };
        rec(1,0,base,t,0);
        return ans;
    }
};

// [v0.3] grouped=true (default) uses the theorem-tight grouped batch descent (audit F8); grouped=false keeps
// the v0.2 per-target descent, for the differential gate and the q-scaling panel only.
inline Solution staircase_tree_finite(const Instance&I,const std::vector<std::vector<int>>&chains,
                                      std::vector<std::pair<int,int>>* trace=nullptr, bool grouped=true,
                                      long long* node_visits=nullptr){
    if(chains.size()!=2)throw std::runtime_error("staircase_tree_finite needs 2 chains");
    int n1=chains[0].size(),n2=chains[1].size(),x=n1,y=0;
    auto Q0=prefix_Q(chains,x,y);auto z=z_of_Q(I,Q0);CountSumTree tree(I,z);
    // levels sorted by rank once; B aligned with the sorted ranks
    std::vector<int> ord(I.m.size()); std::iota(ord.begin(),ord.end(),0);
    std::sort(ord.begin(),ord.end(),[&](int a,int b){return I.m[a]<I.m[b];});
    std::vector<int> ms(I.m.size()); std::vector<Real> B(I.m.size());
    { auto es=sorted_desc(I.ell); std::vector<Real> pre(es.size()+1,0); for(size_t k=0;k<es.size();++k) pre[k+1]=pre[k]+es[k];
      for(size_t j=0;j<ord.size();++j){ ms[j]=I.m[ord[j]]; B[j]=pre[ms[j]]+Real(ms[j])*I.eps[ord[j]]; } }
    // [v0.2] v0.1 rebuilt and sorted the prefix set at EVERY feasible test (Theta(N^2 log N) worst case,
    // measured time/N^2 ~ const up to N=8e4).  Now only (x,y) is recorded; Q is rebuilt once.
    int bx=-1,by=-1,bestk=std::numeric_limits<int>::max();
    std::vector<Real> ts;
    tree.reset_visits();
    auto test=[&](){
        if(trace)trace->push_back({x,y});
        if(grouped) tree.batch_top_sums_grouped(ms,ts); else ts=tree.batch_top_sums(ms);
        bool ok=true;for(size_t j=0;j<ts.size();++j)if(ts[j]>B[j]+1e-10L){ok=false;break;}
        if(ok && x+y<bestk){bx=x;by=y;bestk=x+y;}
        return ok;
    };
    bool ok=test();
    while(!ok&&y<n2){int i=chains[1][y];tree.item_to_lower(i);++y;ok=test();}
    if(!ok)throw std::runtime_error("all queried should be feasible");
    while(x>0){--x;int i=chains[0][x];tree.item_to_upper(i);ok=test();while(!ok&&y<n2){int j=chains[1][y];tree.item_to_lower(j);++y;ok=test();}if(!ok&&y==n2)break;}
    if(node_visits) *node_visits=tree.grouped_visits();
    return {prefix_Q(chains,bx,by),true};
}

// [v0.4] Fair "naive" finite-q staircase: the same staircase and (x,y) bookkeeping as staircase_tree_finite, but
// z^Q is kept as a DESCENDING SORTED ARRAY with prefix sums instead of a count/sum tree.  A move replaces one value
// (binary search + erase + insert, O(N)) and refreshes the prefix sums from the first changed position (O(N)); a
// test reads the q prefix sums (O(q)).  Whole staircase: O(N^2 + qN).  This is the finite-q analogue of the
// profile ramp array; the pair (array, tree) isolates the value of the O(log N) data structure.  The v0.2 oracle
// staircase (staircase_two_chain + finite_feasible) rebuilt and sorted Q at every test, O(N^2 log N + qN^2).
inline Solution staircase_array_finite(const Instance& I,const std::vector<std::vector<int>>& chains,
                                       std::vector<std::pair<int,int>>* trace=nullptr){
    if(chains.size()!=2) throw std::runtime_error("staircase_array_finite needs 2 chains");
    const int n=I.n(), n1=chains[0].size(), n2=chains[1].size(); int x=n1, y=0;
    std::vector<Real> arr=I.u; for(int i:chains[0]) arr[i]=I.ell[i];
    std::sort(arr.begin(),arr.end(),std::greater<Real>());
    std::vector<Real> pre(n+1,0); for(int k=0;k<n;++k) pre[k+1]=pre[k]+arr[k];
    std::vector<int> ms(I.m); std::vector<Real> B(I.m.size());
    { auto es=sorted_desc(I.ell); std::vector<Real> pl(n+1,0); for(int k=0;k<n;++k) pl[k+1]=pl[k]+es[k];
      for(size_t j=0;j<ms.size();++j) B[j]=pl[ms[j]]+Real(ms[j])*I.eps[j]; }
    auto replace=[&](Real oldv,Real newv){
        if(oldv==newv) return;
        auto itOld=std::lower_bound(arr.begin(),arr.end(),oldv,std::greater<Real>());   // first element <= oldv
        if(itOld==arr.end() || *itOld!=oldv) throw std::logic_error("staircase_array_finite: value not present");
        size_t p0=itOld-arr.begin(); arr.erase(itOld);
        auto itNew=std::lower_bound(arr.begin(),arr.end(),newv,std::greater<Real>());
        size_t p1=itNew-arr.begin(); arr.insert(itNew,newv);
        for(size_t k=std::min(p0,p1);k<(size_t)n;++k) pre[k+1]=pre[k]+arr[k];
    };
    int bx=-1,by=-1,bestk=std::numeric_limits<int>::max();
    auto test=[&](){
        if(trace) trace->push_back({x,y});
        bool ok=true; for(size_t j=0;j<ms.size();++j) if(pre[ms[j]]>B[j]+1e-10L){ ok=false; break; }
        if(ok && x+y<bestk){ bx=x; by=y; bestk=x+y; }
        return ok;
    };
    bool ok=test();
    while(!ok&&y<n2){ int i=chains[1][y]; replace(I.u[i],I.ell[i]); ++y; ok=test(); }
    if(!ok) throw std::runtime_error("all queried should be feasible");
    while(x>0){ --x; int i=chains[0][x]; replace(I.ell[i],I.u[i]); ok=test();
                while(!ok&&y<n2){ int j=chains[1][y]; replace(I.u[j],I.ell[j]); ++y; ok=test(); }
                if(!ok&&y==n2) break; }
    return {prefix_Q(chains,bx,by),true};
}

inline Solution staircase_profile_ramp_array(const std::vector<Real>&ell,const std::vector<Real>&u,Real eps,
                                             const std::vector<std::vector<int>>&chains,
                                             std::vector<std::pair<int,int>>* trace=nullptr){
    if(chains.size()!=2)throw std::runtime_error("profile ramp staircase needs 2 chains");
    int n=ell.size(),n1=chains[0].size(),n2=chains[1].size(),x=n1,y=0;
    auto grid=profile_grid(ell,eps);std::vector<Real>b(n);for(int i=0;i<n;++i)b[i]=ell[i]+eps;
    Instance tmp{ell,u,{}, {}};auto Q0=prefix_Q(chains,x,y);auto z=z_of_Q(tmp,Q0);
    std::vector<Real>phi(grid.size());for(size_t k=0;k<grid.size();++k)phi[k]=hinge_sum(z,grid[k])-hinge_sum(b,grid[k]);
    auto apply=[&](int i,int sign){for(size_t k=0;k<grid.size();++k)phi[k]+=Real(sign)*((std::max<Real>(0,ell[i]-grid[k])-std::max<Real>(0,u[i]-grid[k])));};
    int bx=-1,by=-1,bestk=std::numeric_limits<int>::max();   // [v0.2] (x,y) bookkeeping only
    auto test=[&](){if(trace)trace->push_back({x,y});bool ok=*std::max_element(phi.begin(),phi.end())<=1e-10L;if(ok&&x+y<bestk){bx=x;by=y;bestk=x+y;}return ok;};
    bool ok=test();while(!ok&&y<n2){int i=chains[1][y];apply(i,+1);++y;ok=test();}
    if(!ok)throw std::runtime_error("all queried should be profile feasible");
    while(x>0){--x;int i=chains[0][x];apply(i,-1);ok=test();while(!ok&&y<n2){int j=chains[1][y];apply(j,+1);++y;ok=test();}if(!ok&&y==n2)break;}
    return {prefix_Q(chains,bx,by),true};
}

inline Real v_loss(Real x, Real vertex, Real left_slope, Real right_slope, Real base=0) {
    return base + std::max(left_slope*(vertex-x), right_slope*(x-vertex));
}

// Equal-width scalar-factor generator for an asymmetric convex V-shaped loss.
// This is a direct factor-level gate for the h<=2 theorem.
inline Instance v_factor_instance(const std::vector<Real>& starts, Real w,
                                  Real vertex, Real left_slope, Real right_slope, Real base=0) {
    Instance I; int n=starts.size(); I.ell.resize(n); I.u.resize(n);
    for(int i=0;i<n;++i) {
        Real L=starts[i], U=starts[i]+w;
        Real pL=v_loss(L,vertex,left_slope,right_slope,base);
        Real pU=v_loss(U,vertex,left_slope,right_slope,base);
        I.u[i]=std::max(pL,pU);
        if(L<=vertex && vertex<=U) I.ell[i]=base;
        else I.ell[i]=std::min(pL,pU);
    }
    return I;
}

} // namespace cvar
