#pragma once
// [v0.4] Exact preprocessing E (paper: "Preprocessing cost E", input models A and B).
//
// Model B (affine cuts):  P(x) = max_r (a_r + b_r x) given by K integer cuts.  build_envelope sorts by slope and
//   keeps the upper envelope with one stack pass, deciding redundancy EXACTLY by an __int128 cross-multiplication:
//   O(K log K) (O(K) if the cuts are already sorted by slope); the result has p <= K pieces.
// Model A (pre-built envelope, random access):  pieces with strictly increasing slopes, every piece attained on a
//   nondegenerate interval.  Breakpoints are rational and never stored: a point is located by comparing ADJACENT
//   lines at x (monotone predicate), O(log p) by binary search; locate_right returns the max-slope maximiser (right
//   derivative), locate_left the min-slope maximiser (left derivative).
// Window [s, s+w] (convex P):  u = max{P(s), P(s+w)};  l = P(s) if P'_+(s) >= 0, l = P(s+w) if P'_-(s+w) <= 0,
//   l = min P otherwise.  P is integral at integer points; min P = num/den with den | beta = b_{r*+1} - b_{r*} can be
//   fractional.  If some window needs a fractional min P, ALL outputs are multiplied by scale = den (reduced), and
//   the caller must multiply eps -- expressed on the same base integer lattice -- by the same scale.
// endpoints_binary_search: any window order, O(N log p).  endpoints_sorted_sweep: windows sorted by start; equal
//   width makes the right ends sorted too, so two monotone pointers give O(N + p).
#include "cvar_core.hpp"
#include "hull_tree.hpp"
#include <numeric>

namespace cvar {

struct Line { i64 a, b; };                  // a + b x

struct Envelope {
    std::vector<i64> a, b;                  // strictly increasing slopes
    int p() const { return static_cast<int>(b.size()); }
    i128 at(int r, i64 x) const { return i128(a[r]) + i128(b[r])*x; }
    // max-slope maximiser at x: first r with line_{r+1}(x) < line_r(x)
    int locate_right(i64 x) const {
        int lo=0, hi=p()-1;                 // answer in [0, p-1]
        while(lo<hi){ int mid=lo+(hi-lo)/2; if(at(mid+1,x)>=at(mid,x)) lo=mid+1; else hi=mid; }
        return lo;
    }
    // min-slope maximiser at x: first r with line_{r+1}(x) <= line_r(x)
    int locate_left(i64 x) const {
        int lo=0, hi=p()-1;
        while(lo<hi){ int mid=lo+(hi-lo)/2; if(at(mid+1,x)>at(mid,x)) lo=mid+1; else hi=mid; }
        return lo;
    }
    i128 value(i64 x) const { return at(locate_right(x),x); }
};

// Upper envelope of integer cuts (Model B).  Requires |a| < 2^62, |b| < 2^31.
inline Envelope build_envelope(std::vector<Line> L) {
    if(L.empty()) throw std::runtime_error("build_envelope: no cuts");
    for(const Line& l: L) if(l.a>=(i64(1)<<62) || l.a<=-(i64(1)<<62) || l.b>=(i64(1)<<31) || l.b<=-(i64(1)<<31))
        throw std::runtime_error("build_envelope: coefficient out of the exact-arithmetic range");
    std::sort(L.begin(),L.end(),[](const Line& u,const Line& v){ return u.b<v.b || (u.b==v.b && u.a>v.a); });
    std::vector<Line> st;
    for(size_t k=0;k<L.size();++k){
        if(k>0 && L[k].b==L[k-1].b) continue;                    // parallel: keep the largest intercept
        const Line l3=L[k];
        while(st.size()>=2){
            const Line& l1=st[st.size()-2]; const Line& l2=st.back();
            // l2 is not strictly above max(l1,l3) anywhere  <=>  (a2-a1)(b3-b1) <= (a3-a1)(b2-b1)
            if(i128(l2.a-l1.a)*(l3.b-l1.b) <= i128(l3.a-l1.a)*(l2.b-l1.b)) st.pop_back(); else break;
        }
        st.push_back(l3);
    }
    Envelope E; for(const Line& l: st){ E.a.push_back(l.a); E.b.push_back(l.b); }
    return E;
}

// min P as a reduced fraction num/den (den > 0).  Returns false if P is strictly monotone (no finite minimiser).
// O(log p): the slopes are strictly increasing, so the first piece with slope >= 0 is found by binary search
// (a linear scan here would add an O(p) term and break the O(N log p) branch of E = O(N log N + min{p, N log p})).
inline bool envelope_min(const Envelope& E, i128& num, i64& den) {
    const int r0=static_cast<int>(std::lower_bound(E.b.begin(),E.b.end(),i64(0))-E.b.begin());   // first slope >= 0
    if(r0==E.p()) return false;                                   // decreasing everywhere
    if(E.b[r0]==0){ num=E.a[r0]; den=1; return true; }            // flat bottom piece
    if(r0==0) return false;                                       // increasing everywhere
    const i64 beta=E.b[r0]-E.b[r0-1];                             // > 0
    i128 nn=i128(E.a[r0-1])*E.b[r0]-i128(E.a[r0])*E.b[r0-1];     // P(x*) * beta
    i128 g=nn<0? -nn : nn; i128 bb=beta; while(bb){ i128 t=g%bb; g=bb; bb=t; }   // gcd(|nn|, beta)
    if(g==0) g=1;
    num=nn/g; den=static_cast<i64>(i128(beta)/g);
    return true;
}

struct Endpoints { std::vector<i64> ell, u; i64 scale=1; };

namespace detail {
// kind: 0 = l at the left end, 1 = l at the right end, 2 = l = min P
inline Endpoints finish_endpoints(const Envelope& E,const std::vector<i128>& Ps,const std::vector<i128>& Pe,
                                  const std::vector<char>& kind) {
    const size_t N=Ps.size(); bool needMin=false; for(char k: kind) if(k==2) needMin=true;
    i128 mnum=0; i64 mden=1;
    if(needMin && !envelope_min(E,mnum,mden)) throw std::logic_error("endpoints: window contains a minimiser but P has none");
    const i64 scale = needMin? mden : 1;
    Endpoints R; R.scale=scale; R.ell.resize(N); R.u.resize(N);
    for(size_t i=0;i<N;++i){
        const i128 u = Ps[i]>Pe[i]? Ps[i] : Pe[i];
        const i128 l = kind[i]==0? Ps[i]*scale : kind[i]==1? Pe[i]*scale : mnum*(scale/mden);
        R.u[i]=checked_i64(u*scale,"u endpoint"); R.ell[i]=checked_i64(l,"ell endpoint");
    }
    return R;
}
}

// Model A, any window order: O(N log p).
inline Endpoints endpoints_binary_search(const Envelope& E,const std::vector<i64>& s,i64 w) {
    if(w<0) throw std::runtime_error("negative width");
    const size_t N=s.size(); std::vector<i128> Ps(N),Pe(N); std::vector<char> kind(N);
    for(size_t i=0;i<N;++i){
        const i64 e=s[i]+w; const int rs=E.locate_right(s[i]), re=E.locate_left(e);
        Ps[i]=E.at(rs,s[i]); Pe[i]=E.at(re,e);
        kind[i] = E.b[rs]>=0 ? 0 : (E.b[re]<=0 ? 1 : 2);
    }
    return detail::finish_endpoints(E,Ps,Pe,kind);
}

// Model A, windows sorted by start: O(N + p) (two monotone pointers; equal width keeps s_i + w sorted).
inline Endpoints endpoints_sorted_sweep(const Envelope& E,const std::vector<i64>& s,i64 w) {
    if(w<0) throw std::runtime_error("negative width");
    for(size_t i=1;i<s.size();++i) if(s[i]<s[i-1]) throw std::runtime_error("endpoints_sorted_sweep: starts must be sorted");
    const size_t N=s.size(); std::vector<i128> Ps(N),Pe(N); std::vector<char> kind(N);
    int rs=0, re=0;
    for(size_t i=0;i<N;++i){
        const i64 x=s[i], e=s[i]+w;
        while(rs<E.p()-1 && E.at(rs+1,x)>=E.at(rs,x)) ++rs;       // locate_right is nondecreasing in x
        while(re<E.p()-1 && E.at(re+1,e)> E.at(re,e)) ++re;       // locate_left is nondecreasing in x
        Ps[i]=E.at(rs,x); Pe[i]=E.at(re,e);
        kind[i] = E.b[rs]>=0 ? 0 : (E.b[re]<=0 ? 1 : 2);
    }
    return detail::finish_endpoints(E,Ps,Pe,kind);
}

// The generator's max-affine loss as a Model-A envelope (its pieces are exactly the envelope lines).
inline Envelope envelope_of(const std::vector<i64>& a,const std::vector<i64>& b) {
    std::vector<Line> L; for(size_t r=0;r<b.size();++r) L.push_back({a[r],b[r]});
    return build_envelope(L);
}

} // namespace cvar
