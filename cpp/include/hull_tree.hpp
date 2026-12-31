#pragma once
// [v0.2] Range-affine bridge-only upper-hull tree (paper Lemma "Range-affine upper-hull tree")
// with the bridge search of Lemma "Bridge search on bridge-only subtrees", implemented rule by rule.
//
// Exact arithmetic contract ([v0.3] enforced, audit F5; v0.2 only documented it):
//   * abscissae X_k are distinct int64 with |X| < 2^30 (checked in build);
//   * a running magnitude budget  mag = max_k |Y_k| + sum over updates (|a| max(1,max|X|) + |b|)  is kept and
//     every range_add is refused (std::overflow_error) if it would push mag above 2^61.  Every quantity the
//     tree ever forms is a partial sum of the initial ordinate and a subset of the updates (along one
//     root-to-leaf path each update sits in at most one tag), hence
//        |true ordinate|, |stored node-frame ordinate| <= mag <= 2^61,   |tA| max(1,max|X|), |tB| <= mag;
//     so int64 storage never overflows, and the predicates stay below 3*2^124 < 2^127 in __int128
//     (|dy| <= 2^62, |dx| <= 2^31, degree <= 3);
//   * all i128 -> i64 narrowings go through checked_i64 (throws instead of wrapping);
//   * assert_ordinate_bound() re-verifies the stored-value bounds in O(M) (used by the fuzz gate).
// No floating point is used anywhere in this file.
//
// [v0.5.3] Frame convention (the invariant of paper lem:hulltree, stated as the code implements it).  For a node v
// let P_v(x) be the sum of the tags eta = (tA,tB) of the STRICT ancestors of v, and let y_k be the current true ordinate
// of leaf k.  The stored data of v describe the points (x_k, y_k - P_v(x_k)), k in sub(v): they include v's own tag
// and every tag below v, but no tag above v.  For an internal v, (p,q) is the innermost upper bridge between the two
// children of this point set and (yp,yq) are its ordinates; for a leaf, yp = yq is its ordinate.  The tag of an
// internal node is pending for its children only.  Hence  y_k = yp[leaf k] + sum of the tags of its strict ancestors.
//   FullCover(v,eta) = apply:  shear v's stored ordinates by the affine eta, add eta to v's tag (internal v);
//   Push(v)          = push:   FullCover(child,eta_v) for both children, then eta_v <- 0;
//   Rebridge(v)      = recompute (requires eta_v = 0): reads a point stored at a descendant u in v's frame as
//                      y + A x + B, where (A,B) = sum of the tags strictly between v and u, carried in Cur.
// check_invariants() verifies exactly this invariant by brute force.
//
// [v0.5.3] Audit build.  With -DCVAR_HULL_AUDIT, extra counters in Stats check the cost accounting of the paper on
// every call (H = ceil(log2 M)); see audit/hull/HULL_AUDIT.md and cpp/src/hull_audit.cpp.  With the macro off this
// header preprocesses to exactly the token stream of v0.3-v0.5.0 (tests/hull_audit_equivalence.sh checks this).
#include <cstdint>
#include <cstdlib>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#include <algorithm>

namespace cvar {

using i64  = long long;
__extension__ typedef __int128 i128;   // GCC/Clang extension; __extension__ keeps -Wpedantic quiet

constexpr i64 kHullAbsXLimit = i64(1)<<30;      // |X| < 2^30
constexpr i64 kHullMagLimit  = i64(1)<<61;      // magnitude budget (see contract above)

// [v0.3] Checked narrowing: throws instead of wrapping (signed overflow would be UB in plain int64 arithmetic).
inline i64 checked_i64(i128 v, const char* what, i64 limit = kHullMagLimit) {
    if (v > i128(limit) || v < -i128(limit))
        throw std::overflow_error(std::string("exact arithmetic contract violated: |")+what+"| exceeds its bound");
    return static_cast<i64>(v);
}
inline i128 abs128(i128 v) { return v<0 ? -v : v; }

class RangeAffineHullTree {
public:
#ifndef CVAR_HULL_AUDIT
    struct Stats { long long bridge_steps=0, rule1=0, rule2=0, rule3=0, rule4=0, leafA=0, leafB=0, recomputes=0; };
#else
    struct Stats { long long bridge_steps=0, rule1=0, rule2=0, rule3=0, rule4=0, leafA=0, leafB=0, recomputes=0;
        // [v0.5.3] audit counters.  "must stay 0" counters count violations of a bound of the paper.
        // Rebridge (one call of recompute; L, R = children, ht = ceil(log2 size), dL, dR = depths of p, q below L, R)
        long long rb_excess=0;          // iterations > ht(L)+ht(R)+1                                    (must stay 0)
        long long rb_identity_fail=0;   // iterations != dL+dR+1-#rule(3) or descents != dL+dR             (must stay 0)
        long long rb_tight=0;           // iterations == ht(L)+ht(R)+1
        long long rb_max_iter=0;
        long long descents=0, point_evals=0, max_evals_iter=0, max_desc_iter=0;   // per iteration: <= 4 and <= 2
        // RangeAffine (one call of range_add that reaches update_rec)
        long long updates=0, visits=0, fullcovers=0, partials=0;
        long long up_excess_rebridges=0;  // rebridges > 2H-1                                              (must stay 0)
        long long up_excess_iter=0;       // bridge iterations > 2H^2-2H+1                                 (must stay 0)
        long long up_visit_fail=0;        // visits != 1 + 2 rebridges, or visits > 4H-1                   (must stay 0)
        long long up_fullcover_fail=0;    // fully covered nodes > max(1, rebridges)                       (must stay 0)
        long long up_partial_fail=0;      // > 1 partial node at depth 0 or > 2 at some depth, or a partial
                                          // node not rebridged exactly once                               (must stay 0)
        long long up_tight=0;             // updates with exactly 2H^2-2H+1 bridge iterations
        long long up_max_rebridges=0, up_max_iter=0, up_max_visits=0, up_max_fullcovers=0;
        // Max
        long long queries=0, q_excess=0, q_max_iter=0;   // q_excess: iterations > H                        (must stay 0)
        // build
        long long build_iter=0, height_fail=0;           // height_fail: a node of height != ceil(log2 size) (must stay 0)
        // coverage of the tie cases of lem:bridge and of Max (how often each boundary case was decided)
        long long on1=0, on2=0;          // alpha_2 exactly on L_b (rule (1) does not fire); beta_1 exactly on L_a (rule (2))
        long long rule4_eq=0;            // rule (4) with x_X = x0 exactly (goes to a_R)
        long long leafA_on=0, leafB_on=0;// leaf point exactly on the other node's line (goes to b_L / a_R)
        long long q_ties=0;              // Max: true bridge slope exactly 0 at a visited node (goes right)
    };
#endif

    RangeAffineHullTree() = default;
    RangeAffineHullTree(const std::vector<i64>& X, const std::vector<i64>& Y) { build(X,Y); }

    void build(const std::vector<i64>& X, const std::vector<i64>& Y) {
        if (X.size()!=Y.size() || X.empty()) throw std::runtime_error("hull tree: bad input sizes");
        if (X.size() > (std::size_t(1)<<28)) throw std::runtime_error("hull tree: M must be <= 2^28");
        i64 xa=1; i128 ya=0;
        for (size_t k=0;k<X.size();++k) {
            if (k && !(X[k-1] < X[k])) throw std::runtime_error("hull tree: abscissae must be strictly increasing");
            if (X[k] >= kHullAbsXLimit || X[k] <= -kHullAbsXLimit) throw std::runtime_error("hull tree: |X| must be < 2^30");
            xa=std::max<i64>(xa, X[k]<0 ? -X[k] : X[k]);
            ya=std::max<i128>(ya, abs128(Y[k]));
        }
        if (ya > i128(kHullMagLimit)) throw std::overflow_error("hull tree: |Y| must be <= 2^61");
        X_=X; M_=static_cast<int>(X.size()); xabs_=xa; mag_=ya;
        const int nodes=2*M_-1;
        lo_.assign(nodes,0); hi_.assign(nodes,0);
        tA_.assign(nodes,0); tB_.assign(nodes,0);
        p_.assign(nodes,0); q_.assign(nodes,0);
        yp_.assign(nodes,0); yq_.assign(nodes,0);
#ifdef CVAR_HULL_AUDIT
        const long long it0=st_.bridge_steps;
#endif
        build_rec(0,0,M_,Y);
#ifdef CVAR_HULL_AUDIT
        st_.build_iter+=st_.bridge_steps-it0; H_=ceil_log2(M_); audit_height(0);
#endif
    }

    int size() const { return M_; }
    const std::vector<i64>& xs() const { return X_; }
    const Stats& stats() const { return st_; }
    i128 magnitude_budget_used() const { return mag_; }

    // Add a*x+b to every ordinate with index in [l,r).  Refused (std::overflow_error, tree unchanged) if the
    // magnitude budget would exceed 2^61.
    void range_add(int l, int r, i64 a, i64 b) {
        if (l<0) l=0;
        if (r>M_) r=M_;
        if (l>=r || (a==0 && b==0)) return;
        const i128 inc = abs128(a)*xabs_ + abs128(b);
        if (mag_ + inc > i128(kHullMagLimit))
            throw std::overflow_error("hull tree: update refused, magnitude budget would exceed 2^61 (exact arithmetic contract)");
        mag_ += inc;
#ifdef CVAR_HULL_AUDIT
        const Stats s0=st_; pd_.assign(H_+1,0); dep_=0;
#endif
        update_rec(0,l,r,a,b);
#ifdef CVAR_HULL_AUDIT
        audit_update(s0);
#endif
    }

    // max_k v_k by descending the root hull at support slope 0 (O(log M)).
    i64 max_value() const {
        int v=0; i128 A=0, B=0;
#ifdef CVAR_HULL_AUDIT
        long long it=0;
#endif
        while (!leaf(v)) {
#ifdef CVAR_HULL_AUDIT
            ++it;
#endif
            const i128 dx = X_[q_[v]] - X_[p_[v]];
            const i128 s  = i128(yq_[v]) - yp_[v] + A*dx;     // sign of the true bridge slope
#ifdef CVAR_HULL_AUDIT
            if (s==0) ++st_.q_ties;
#endif
            A += tA_[v]; B += tB_[v];
            v = (s >= 0) ? right(v) : left(v);
        }
#ifdef CVAR_HULL_AUDIT
        ++st_.queries; if (it>H_) ++st_.q_excess; st_.q_max_iter=std::max(st_.q_max_iter,it);
#endif
        return checked_i64(i128(yp_[v]) + A*X_[lo_[v]] + B, "max ordinate");
    }

    // True ordinate of leaf k (O(log M)); for testing.
    i64 value_at(int k) const {
        int v=0; i128 A=0,B=0;
        while (!leaf(v)) { A+=tA_[v]; B+=tB_[v]; v = (k < lo_[right(v)]) ? left(v) : right(v); }
        return checked_i64(i128(yp_[v]) + A*X_[k] + B, "leaf ordinate");
    }

    // [v0.3] O(M) check of the contract's stored-value bounds (audit F5: v0.2 cited this function but it did
    // not exist).  Returns false (and a reason) if any stored ordinate or tag exceeds the running budget.
    bool assert_ordinate_bound(std::string* why=nullptr) const {
        for (int v=0; v<static_cast<int>(yp_.size()); ++v) {
            if (abs128(yp_[v])>mag_ || abs128(yq_[v])>mag_) { if(why) *why="stored ordinate exceeds budget at node "+std::to_string(v); return false; }
            if (abs128(tA_[v])*xabs_>mag_ || abs128(tB_[v])>mag_) { if(why) *why="tag exceeds budget at node "+std::to_string(v); return false; }
        }
        auto vals=values();
        for (i64 y: vals) if (abs128(y)>mag_) { if(why) *why="true ordinate exceeds budget"; return false; }
        return mag_ <= i128(kHullMagLimit);
    }

    // All true ordinates (O(M)); for testing.
    std::vector<i64> values() const { std::vector<i64> out(M_); collect(0,0,0,out); return out; }

    // Invariant check for tests: every internal node stores the INNERMOST upper bridge of its two
    // children (rightmost touching point on the left, leftmost on the right), with correct ordinates.
    // Brute force O(sum over nodes |L||R|(|L|+|R|)); only for small M.
    bool check_invariants(std::string* why=nullptr) const {
        auto vals=values();
        return check_rec(0,0,0,vals,why);
    }

#ifdef CVAR_HULL_AUDIT
    // [v0.5.3] raw stored data, for an external oracle (cpp/src/hull_audit.cpp) that re-checks the frame invariant
    struct RawNode { int lo, hi, p, q, left, right; bool leaf; i64 yp, yq, tA, tB; };
    int num_nodes() const { return static_cast<int>(lo_.size()); }
    RawNode raw(int v) const { return { lo_[v], hi_[v], p_[v], q_[v], leaf(v)?-1:left(v), leaf(v)?-1:right(v), leaf(v), yp_[v], yq_[v], tA_[v], tB_[v] }; }
    int height() const { return H_; }
    static int ceil_log2(long long n) { return n<=1 ? 0 : 64-__builtin_clzll(static_cast<unsigned long long>(n-1)); }
#endif

private:
    int M_=0;
    i64 xabs_=1;                         // max(1, max_k |X_k|)
    i128 mag_=0;                         // running magnitude budget (contract above)
    std::vector<i64> X_;
    std::vector<int> lo_, hi_;           // node covers leaf indices [lo,hi)
    std::vector<i64> tA_, tB_;           // pending affine tag for the children (internal nodes)
    std::vector<int> p_, q_;             // bridge endpoints (leaf indices); leaf: p=q=lo
    std::vector<i64> yp_, yq_;           // ordinates of p,q in the node frame
    mutable Stats st_;
#ifdef CVAR_HULL_AUDIT
    int H_=0, dep_=0;                    // tree height; depth of the node update_rec is visiting
    std::vector<int> pd_;                // partial nodes per depth in the current update
#endif

    // Euler-tour layout: left child = v+1, right child = v + 2*(mid-lo).
    bool leaf(int v) const { return hi_[v]-lo_[v]==1; }
    int  left(int v) const { return v+1; }
    int  right(int v) const { int mid=(lo_[v]+hi_[v])/2; return v+2*(mid-lo_[v]); }

    void build_rec(int v,int lo,int hi,const std::vector<i64>& Y) {
        lo_[v]=lo; hi_[v]=hi; tA_[v]=0; tB_[v]=0;
        if (hi-lo==1) { p_[v]=q_[v]=lo; yp_[v]=yq_[v]=Y[lo]; return; }
        int mid=(lo+hi)/2;
        build_rec(v+1,lo,mid,Y);
        build_rec(v+2*(mid-lo),mid,hi,Y);
        recompute(v);
    }

    // [v0.3] evaluated in __int128 and narrowed with a check (v0.2 used plain int64 a*X+b: UB on overflow)
    void apply(int v,i64 a,i64 b) {
        yp_[v] = checked_i64(i128(yp_[v]) + i128(a)*X_[p_[v]] + b, "node ordinate");
        yq_[v] = checked_i64(i128(yq_[v]) + i128(a)*X_[q_[v]] + b, "node ordinate");
        if (!leaf(v)) { tA_[v]=checked_i64(i128(tA_[v])+a,"slope tag"); tB_[v]=checked_i64(i128(tB_[v])+b,"offset tag"); }
    }
    void push(int v) {
        if (leaf(v) || (tA_[v]==0 && tB_[v]==0)) return;
        apply(left(v),tA_[v],tB_[v]); apply(right(v),tA_[v],tB_[v]);
        tA_[v]=0; tB_[v]=0;
    }
    void update_rec(int v,int l,int r,i64 a,i64 b) {
#ifdef CVAR_HULL_AUDIT
        audit_visit(v,l,r);
#endif
        if (r<=lo_[v] || hi_[v]<=l) return;
        if (l<=lo_[v] && hi_[v]<=r) { apply(v,a,b); return; }
        push(v);
#ifdef CVAR_HULL_AUDIT
        ++dep_;
#endif
        update_rec(left(v),l,r,a,b);
        update_rec(right(v),l,r,a,b);
#ifdef CVAR_HULL_AUDIT
        --dep_;
#endif
        recompute(v);
    }

    // ---- Bridge search (Lemma bridge-search) --------------------------------------------------
    struct Cur { int v; i128 A, B; };                  // node + accumulated pending tags below the searched node
    struct Pt  { i128 x, y; int idx; };
#ifndef CVAR_HULL_AUDIT
    Pt pt(const Cur& c, int idx, i64 ystored) const { return { X_[idx], i128(ystored) + c.A*X_[idx] + c.B, idx }; }
#else
    Pt pt(const Cur& c, int idx, i64 ystored) const { ++st_.point_evals; return { X_[idx], i128(ystored) + c.A*X_[idx] + c.B, idx }; }
#endif
    Pt endP(const Cur& c) const { return pt(c,p_[c.v],yp_[c.v]); }   // alpha_1 / beta_1 (in left child)
    Pt endQ(const Cur& c) const { return pt(c,q_[c.v],yq_[c.v]); }   // alpha_2 / beta_2 (in right child)
#ifndef CVAR_HULL_AUDIT
    Cur goL(const Cur& c) const { return { left(c.v),  c.A+tA_[c.v], c.B+tB_[c.v] }; }
    Cur goR(const Cur& c) const { return { right(c.v), c.A+tA_[c.v], c.B+tB_[c.v] }; }
#else
    Cur goL(const Cur& c) const { ++st_.descents; return { left(c.v),  c.A+tA_[c.v], c.B+tB_[c.v] }; }
    Cur goR(const Cur& c) const { ++st_.descents; return { right(c.v), c.A+tA_[c.v], c.B+tB_[c.v] }; }
#endif

    // orientation: >0 iff r strictly above the line through p,q (p.x < q.x)
    static int above(const Pt& r,const Pt& p,const Pt& q) {
        i128 v = (q.x-p.x)*(r.y-p.y) - (q.y-p.y)*(r.x-p.x);
        return (v>0) - (v<0);
    }

    // Recompute the innermost upper bridge of node v from its (pushed) children.
    void recompute(int v) {
        ++st_.recomputes;
#ifdef CVAR_HULL_AUDIT
        const long long it0=st_.bridge_steps, r30=st_.rule3, d0=st_.descents;
#endif
        // v's own tag is zero here (pushed before recursion, or fresh at build time) so the
        // children's frames coincide with v's frame.
        Cur a{left(v),0,0}, b{right(v),0,0};
        const i128 x0 = X_[lo_[right(v)]-1];           // separator: max x of left child <= x0 < min x of right child
        while (true) {
            ++st_.bridge_steps;
#ifdef CVAR_HULL_AUDIT
            IterGuard ig{st_,st_.point_evals,st_.descents};
#endif
            const bool la=leaf(a.v), lb=leaf(b.v);
            if (la && lb) {
                p_[v]=lo_[a.v]; yp_[v]=checked_i64(i128(yp_[a.v])+a.A*X_[lo_[a.v]]+a.B, "bridge ordinate");
                q_[v]=lo_[b.v]; yq_[v]=checked_i64(i128(yp_[b.v])+b.A*X_[lo_[b.v]]+b.B, "bridge ordinate");
#ifdef CVAR_HULL_AUDIT
                st_.point_evals+=2;                     // the two inline evaluations above
                audit_rebridge(v,st_.bridge_steps-it0,st_.rule3-r30,st_.descents-d0);
#endif
                return;
            }
            if (la) {            // leaf rule for a = point P: P strictly above L_b -> b_R, else b_L
                ++st_.leafA;
                Pt P=pt(a,lo_[a.v],yp_[a.v]); Pt b1=endP(b), b2=endQ(b);
#ifdef CVAR_HULL_AUDIT
                if (above(P,b1,b2)==0) ++st_.leafA_on;
#endif
                b = (above(P,b1,b2)>0) ? goR(b) : goL(b);
                continue;
            }
            if (lb) {            // symmetric leaf rule for b = point Q: Q strictly above L_a -> a_L, else a_R
                ++st_.leafB;
                Pt Qp=pt(b,lo_[b.v],yp_[b.v]); Pt a1=endP(a), a2=endQ(a);
#ifdef CVAR_HULL_AUDIT
                if (above(Qp,a1,a2)==0) ++st_.leafB_on;
#endif
                a = (above(Qp,a1,a2)>0) ? goL(a) : goR(a);
                continue;
            }
            Pt a1=endP(a), a2=endQ(a), b1=endP(b), b2=endQ(b);
#ifdef CVAR_HULL_AUDIT
            if (above(a2,b1,b2)==0) ++st_.on1;
#endif
            if (above(a2,b1,b2)>0) { ++st_.rule1; b=goR(b); continue; }          // rule (1)
#ifdef CVAR_HULL_AUDIT
            if (above(b1,a1,a2)==0) ++st_.on2;
#endif
            if (above(b1,a1,a2)>0) { ++st_.rule2; a=goL(a); continue; }          // rule (2)
            const i128 dxa=a2.x-a1.x, dya=a2.y-a1.y, dxb=b2.x-b1.x, dyb=b2.y-b1.y;
            const i128 cmp = dya*dxb - dyb*dxa;                                     // sign(sigma_a - sigma_b)
            if (cmp==0) { ++st_.rule3; a=goR(a); b=goL(b); continue; }          // rule (3): L_a = L_b
            if (cmp<0) throw std::logic_error("hull tree: sigma_a < sigma_b after rules (1),(2) -- impossible");
            // rule (4): sigma_a > sigma_b.  x_X <= x0  <=>  (L_a - L_b)(x0) >= 0  (L_a-L_b increasing).
            ++st_.rule4;
            const i128 f = (a1.y-b1.y)*dxa*dxb + dya*(x0-a1.x)*dxb - dyb*(x0-b1.x)*dxa;
#ifdef CVAR_HULL_AUDIT
            if (f==0) ++st_.rule4_eq;
#endif
            if (f>=0) a=goR(a); else b=goL(b);
        }
    }

#ifdef CVAR_HULL_AUDIT
    // ---- [v0.5.3] audit checks (compiled only with -DCVAR_HULL_AUDIT) ---------------------------------------
    struct IterGuard {                   // per-iteration maxima of point evaluations and tag reads (= descents)
        Stats& s; long long e0, d0;
        ~IterGuard() { s.max_evals_iter=std::max(s.max_evals_iter,s.point_evals-e0); s.max_desc_iter=std::max(s.max_desc_iter,s.descents-d0); }
    };
    int depth_below(int u,int k) const { int d=0; while (!leaf(u)) { u = (k < lo_[right(u)]) ? left(u) : right(u); ++d; } return d; }
    // lem:bridge: every iteration but the last moves a current node to a child, nodes never move up, and the search
    // ends at the leaves p, q; so descents = dL + dR <= ht(L) + ht(R) and iterations = descents - #rule(3) + 1.
    void audit_rebridge(int v,long long it,long long r3,long long desc) const {
        const int L=left(v), R=right(v);
        const long long bound = ceil_log2(hi_[L]-lo_[L]) + ceil_log2(hi_[R]-lo_[R]) + 1;
        const long long dL=depth_below(L,p_[v]), dR=depth_below(R,q_[v]);
        if (it>bound) ++st_.rb_excess;
        if (it==bound) ++st_.rb_tight;
        if (it!=dL+dR+1-r3 || desc!=dL+dR) ++st_.rb_identity_fail;
        st_.rb_max_iter=std::max(st_.rb_max_iter,it);
    }
    // classification of v by the same tests as update_rec (disjoint / fully covered / partial)
    void audit_visit(int v,int l,int r) {
        ++st_.visits;
        if (r<=lo_[v] || hi_[v]<=l) return;
        if (l<=lo_[v] && hi_[v]<=r) { ++st_.fullcovers; return; }
        ++st_.partials; ++pd_[dep_];
    }
    // lem:hulltree: a partial node contains l-1 and l, or r-1 and r; at one depth at most one node contains each pair,
    // so <= 1 partial node at depth 0 and <= 2 at depth d >= 1, of height <= H-d; a Rebridge at height h makes
    // <= 2h-1 iterations.  Hence <= 2H-1 rebridges and <= (2H-1) + 2 sum_{h<H} (2h-1) = 2H^2-2H+1 iterations.
    void audit_update(const Stats& s0) {
        ++st_.updates;
        const long long rb=st_.recomputes-s0.recomputes, it=st_.bridge_steps-s0.bridge_steps;
        const long long vis=st_.visits-s0.visits, fc=st_.fullcovers-s0.fullcovers, pa=st_.partials-s0.partials;
        const long long H=H_, rbB = H>=1 ? 2*H-1 : 0, itB = H>=1 ? 2*H*H-2*H+1 : 0, visB = H>=1 ? 4*H-1 : 1;
        if (rb>rbB) ++st_.up_excess_rebridges;
        if (it>itB) ++st_.up_excess_iter;
        if (vis!=1+2*rb || vis>visB) ++st_.up_visit_fail;
        if (fc>std::max<long long>(1,rb)) ++st_.up_fullcover_fail;
        bool pfail = (pa!=rb);                  // every partial node is rebridged exactly once
        for (int d=0; d<=H_; ++d) if (pd_[d] > (d==0 ? 1 : 2)) pfail=true;
        if (pfail) ++st_.up_partial_fail;
        if (H>=1 && it==itB) ++st_.up_tight;
        st_.up_max_rebridges=std::max(st_.up_max_rebridges,rb); st_.up_max_iter=std::max(st_.up_max_iter,it);
        st_.up_max_visits=std::max(st_.up_max_visits,vis);      st_.up_max_fullcovers=std::max(st_.up_max_fullcovers,fc);
    }
    int audit_height(int v) {
        if (leaf(v)) return 0;
        const int h=1+std::max(audit_height(left(v)),audit_height(right(v)));
        if (h!=ceil_log2(hi_[v]-lo_[v])) ++st_.height_fail;
        return h;
    }
#endif

    // ---- testing helpers -----------------------------------------------------------------------
    void collect(int v,i128 A,i128 B,std::vector<i64>& out) const {
        if (leaf(v)) { out[lo_[v]]=checked_i64(i128(yp_[v])+A*X_[lo_[v]]+B, "leaf ordinate"); return; }
        collect(left(v),A+tA_[v],B+tB_[v],out); collect(right(v),A+tA_[v],B+tB_[v],out);
    }
    static int above_raw(i128 rx,i128 ry,i128 px,i128 py,i128 qx,i128 qy) {
        i128 v=(qx-px)*(ry-py)-(qy-py)*(rx-px); return (v>0)-(v<0);
    }
    bool check_rec(int v,i128 A,i128 B,const std::vector<i64>& vals,std::string* why) const {
        if (leaf(v)) {
            if (i128(yp_[v])+A*X_[lo_[v]]+B != vals[lo_[v]]) { if(why)*why="leaf value"; return false; }
            return true;
        }
        const int lo=lo_[v], hi=hi_[v], mid=lo_[right(v)];
        // brute-force innermost bridge between [lo,mid) and [mid,hi)
        int bp=-1,bq=-1;
        for (int i=lo;i<mid;++i) for (int j=mid;j<hi;++j) {
            bool ok=true;
            for (int k=lo;k<hi && ok;++k) if (above_raw(X_[k],vals[k],X_[i],vals[i],X_[j],vals[j])>0) ok=false;
            if (!ok) continue;
            // innermost: prefer largest i, then smallest j
            if (bp<0 || i>bp || (i==bp && j<bq)) { bp=i; bq=j; }
        }
        // innermost convention: among all supporting pairs pick rightmost left point and leftmost right
        // point ON THE SAME support line; the lexicographic choice above yields exactly that pair.
        if (bp!=p_[v] || bq!=q_[v]) {
            if (why) *why="bridge index mismatch at node covering ["+std::to_string(lo)+","+std::to_string(hi)+
                          "): stored ("+std::to_string(p_[v])+","+std::to_string(q_[v])+") brute ("+
                          std::to_string(bp)+","+std::to_string(bq)+")";
            return false;
        }
        if (i128(yp_[v])+A*X_[p_[v]]+B != vals[p_[v]] || i128(yq_[v])+A*X_[q_[v]]+B != vals[q_[v]]) {
            if (why) *why="bridge ordinate mismatch";
            return false;
        }
        return check_rec(left(v),A+tA_[v],B+tB_[v],vals,why) && check_rec(right(v),A+tA_[v],B+tB_[v],vals,why);
    }
};

} // namespace cvar
