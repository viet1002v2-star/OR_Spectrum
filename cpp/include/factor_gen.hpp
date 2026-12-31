#pragma once
// [v0.2] Exact integer factor-level instance generator (families F1 offset windows, F4 binned windows).
//
// Why integers: with a double-precision pipeline (numpy-style P evaluation on real windows) the
// induced points (d_i,u_i) pick up rounding jitter that destroys exact dominance ties, and the minimum
// chain cover returned h = 5..7 on the running loss (audit finding G3) although the theorem gives h<=2.
// Here the factor axis is fixed-point (x = round(S*F)), P is max-affine with INTEGER knots and INTEGER
// slopes, so P(x) is an integer at every integer x and ell_i, u_i are exact integers.
#include "cvar_core.hpp"
#include "hull_tree.hpp"   // i64
#include <cstdio>

namespace cvar {

struct MaxAffine {
    std::vector<i64> knots;   // kappa_1 < ... < kappa_{p-1}: piece r is active on [kappa_r, kappa_{r+1}]
    std::vector<i64> a, b;    // piece r: a_r + b_r x, slopes strictly increasing
    i64 argmin=0;             // an integer minimiser
    i64 operator()(i64 x) const {
        int r = std::upper_bound(knots.begin(),knots.end(),x) - knots.begin();
        return a[r] + b[r]*x;
    }
    int pieces() const { return (int)b.size(); }
};

// Convex U/V-shaped max-affine loss. slopes run from -Lslope to +Rslope over p pieces; knots are spread
// uniformly over [center-spread, center+spread]; optional plateau (slope-0 piece) of given width.
inline MaxAffine make_convex_loss(int p, i64 center, i64 spread, i64 Lslope, i64 Rslope, i64 plateau, i64 base) {
    if (p<2) throw std::runtime_error("need p>=2 pieces");
    MaxAffine P;
    std::vector<i64> sl(p);
    for (int r=0;r<p;++r) sl[r] = (i64)std::llround(-(double)Lslope + (double)(Lslope+Rslope)*r/(p-1));
    for (int r=1;r<p;++r) if (sl[r]<=sl[r-1]) sl[r]=sl[r-1]+1;
    int r0=0; while (r0<p && sl[r0]<0) ++r0;              // pieces [0,r0) decreasing, [r0,p) nondecreasing
    if (r0==0 || r0==p) throw std::runtime_error("make_convex_loss: need slopes of both signs (use Lslope,Rslope>0)");
    if (plateau>0) sl[r0]=0;                               // flat bottom piece -> degenerate windows inside it
    for (int r=r0+1;r<p;++r) if (sl[r]<=sl[r-1]) sl[r]=sl[r-1]+1;
    // knots: the sign-change knot sits exactly at `center` (valley at the median of F)
    std::vector<i64> kn(p-1);
    const int nl=r0-1, nr=p-1-r0;
    for (int r=0;r<nl;++r) kn[r] = center - spread + (i64)std::llround((double)spread*r/nl);
    kn[r0-1] = center;
    for (int k=0;k<nr;++k) kn[r0+k] = center + plateau + (i64)std::llround((double)spread*(k+1)/nr);
    for (int r=1;r<p-1;++r) if (kn[r]<=kn[r-1]) kn[r]=kn[r-1]+1;
    P.knots=kn; P.b=sl; P.a.assign(p,0);
    for (int r=0;r+1<p;++r) P.a[r+1] = P.a[r] + (sl[r]-sl[r+1])*kn[r];   // continuity at kappa_r
    const i64 xm = kn[r0-1];                                             // a minimiser
    const i64 shift = base - P(xm);
    for (auto& v: P.a) v += shift;
    P.argmin = xm;
    return P;
}

// [v0.3] One-sided slope spacing (default for GenParams): nl = floor(p/2) decreasing pieces with slopes
// -L, ..., -L/nl and nr = p-nl increasing pieces with slopes R/nr, ..., R; a zero-slope piece exists ONLY if
// plateau > 0.  (make_convex_loss spaces slopes evenly over [-L, R], which puts an accidental flat bottom of
// width `spread` right of the valley whenever 0 is on that grid, e.g. p=3 with L=R: the valley quantile then no
// longer controls the chain imbalance.  It is kept unchanged for bit-exact reproduction of v0.2.)
// Conditioning of the loss: kappa = max|slope| / min|slope| = max(L,R) / min(L/nl, R/nr).
inline MaxAffine make_convex_loss_v03(int p, i64 center, i64 spread, i64 L, i64 R, i64 plateau, i64 base) {
    if (p<2) throw std::runtime_error("need p>=2 pieces");
    const int nl=p/2, nr=p-nl;
    if (L<nl || R<nr) throw std::runtime_error("make_convex_loss_v03: need L>=floor(p/2) and R>=ceil(p/2) for distinct integer slopes");
    std::vector<i64> sl, kn;
    for (int r=0;r<nl;++r) sl.push_back(-std::max<i64>(1,(i64)std::llround((double)L*(nl-r)/nl)));
    if (plateau>0) sl.push_back(0);
    for (int r=1;r<=nr;++r) sl.push_back(std::max<i64>(1,(i64)std::llround((double)R*r/nr)));
    for (size_t r=1;r<sl.size();++r) if (sl[r]<=sl[r-1]) sl[r]=sl[r-1]+1;
    for (size_t r=0;r<sl.size();++r) if ((r<(size_t)nl && sl[r]>=0) || (r>=(size_t)nl+(plateau>0) && sl[r]<=0)) throw std::logic_error("make_convex_loss_v03: slope sign");
    for (int r=1;r<nl;++r) kn.push_back(center - (i64)std::llround((double)spread*(nl-r)/nl));
    kn.push_back(center); if (plateau>0) kn.push_back(center+plateau);
    for (int r=1;r<nr;++r) kn.push_back(center + plateau + (i64)std::llround((double)spread*r/nr));
    for (size_t r=1;r<kn.size();++r) if (kn[r]<=kn[r-1]) kn[r]=kn[r-1]+1;
    MaxAffine P; P.knots=kn; P.b=sl; P.a.assign(sl.size(),0);
    for (size_t r=0;r+1<sl.size();++r) P.a[r+1] = P.a[r] + (sl[r]-sl[r+1])*kn[r];
    const i64 shift = base - P(center); for (auto& v: P.a) v += shift;
    P.argmin = center;
    return P;
}
inline double loss_kappa(const MaxAffine& P){ i64 mx=0,mn=std::numeric_limits<i64>::max(); for(i64 b:P.b){ i64 a=b<0?-b:b; if(!a) continue; mx=std::max(mx,a); mn=std::min(mn,a);} return mn==std::numeric_limits<i64>::max()?1.0:(double)mx/mn; }

enum class Dist { Normal, T3, Lognormal, Bimodal };
enum class Window { Offset, Binned };

inline const char* dist_name(Dist d){ switch(d){case Dist::Normal:return "normal";case Dist::T3:return "t3";case Dist::Lognormal:return "lognormal";default:return "bimodal";} }
inline const char* window_name(Window w){ return w==Window::Offset? "offset":"binned"; }

// Standardised (mean ~0, sd ~1) factor draw.
inline double draw_factor(std::mt19937_64& rng, Dist d) {
    std::normal_distribution<double> nd(0.0,1.0);
    switch (d) {
        case Dist::Normal: return nd(rng);
        case Dist::T3: { std::student_t_distribution<double> td(3.0); double v=td(rng)/std::sqrt(3.0); return std::clamp(v,-40.0,40.0); }
        case Dist::Lognormal: { const double s=0.5; double m=std::exp(s*s/2), sd=std::sqrt((std::exp(s*s)-1)*std::exp(s*s)); return (std::exp(s*nd(rng))-m)/sd; }
        default: { std::bernoulli_distribution bb(0.5); double c=bb(rng)?1.5:-1.5; return (c+0.5*nd(rng))/std::sqrt(2.5); }
    }
}

struct FactorInstance {
    std::vector<Real> ell, u;          // exact integers
    std::vector<i64> s;                 // window starts (fixed-point)
    i64 w=0;
    MaxAffine P;
    i64 center=0;                       // [v0.3] valley location (sign-change knot / minimiser of P)
    std::vector<std::vector<int>> sign_split;   // teaching decomposition: g(s)<=0 | g(s)>0, strongest first
    int n_left() const { return (int)sign_split[0].size(); }    // [v0.3] realised chain imbalance
    int n_right() const { return (int)sign_split[1].size(); }
};

inline i64 floor_div(i64 a, i64 b){ i64 q=a/b; if ((a%b!=0) && ((a<0)!=(b<0))) --q; return q; }

// [v0.3] Generator parameters (audit F2).  In the equal-width convex factor model the two dominance chains are
// the windows left / right of the valley (sign of g(s)=P(s+w)-P(s)), so the valley quantile IS the chain
// imbalance knob: n_left/(n_left+n_right) ~ valley_q (windows straddling the valley follow the sign of g).
// valley_q < 0 (or > 1) puts the valley strictly left (right) of every window: P is monotone on the support,
// all points are comparable, h = 1 (control family on which every prefix heuristic must be exact).
struct GenParams {
    Dist dist=Dist::Normal; Window win=Window::Offset; double omega=0.1;
    int pieces=3; double asym=3.0; i64 plateau=0; i64 S=1000; i64 slope_unit=10;
    double valley_q=0.5;
    bool legacy_loss=false;     // true: v0.2 make_convex_loss (even spacing over [-L,R]); false: make_convex_loss_v03
};
inline std::string valley_name(double q){
    if(q<0) return "below";
    if(q>1) return "above";
    char b[32]; std::snprintf(b,sizeof b,"%.2f",q); return b;
}

// Stage 1 (sampling, not part of E): factor draws, window starts, loss.  RNG consumption is identical to v0.2
// (N factor draws, then one offset draw per item for offset windows), so valley_q=0.5 reproduces v0.2 exactly.
inline FactorInstance sample_factor_windows(std::mt19937_64& rng, int N, const GenParams& G) {
    if (N<1) throw std::runtime_error("N>=1 required");
    FactorInstance FI; FI.w = std::max<i64>(1,(i64)std::llround(G.omega*G.S));
    std::vector<i64> x(N);
    for (int i=0;i<N;++i) x[i] = (i64)std::llround(draw_factor(rng,G.dist)*G.S);
    if (G.valley_q<0)      FI.center = *std::min_element(x.begin(),x.end()) - FI.w - 1;   // every window has s > center
    else if (G.valley_q>1) FI.center = *std::max_element(x.begin(),x.end()) + FI.w + 1;   // every window has s+w < center
    else {
        const int k = std::min(N-1, (int)std::floor(G.valley_q*N));                        // q=0.5 -> N/2 (v0.2)
        std::vector<i64> xs=x; std::nth_element(xs.begin(),xs.begin()+k,xs.end()); FI.center=xs[k];
    }
    // left slope = asym * right slope (asymmetric U)
    const i64 R = G.slope_unit, L = (i64)std::llround(G.asym*G.slope_unit);
    FI.P = G.legacy_loss ? make_convex_loss(G.pieces, FI.center, 2*G.S, L, R, G.plateau, 1000*G.S/10)
                         : make_convex_loss_v03(G.pieces, FI.center, 2*G.S, L, R, G.plateau, 1000*G.S/10);
    FI.s.resize(N);
    for (int i=0;i<N;++i)
        FI.s[i] = (G.win==Window::Offset) ? x[i] - (i64)(rng()%(uint64_t)(FI.w+1)) : floor_div(x[i],FI.w)*FI.w;
    return FI;
}
// Stage 2 = the paper's E: induced endpoints ell_i = min_{window} P, u_i = max_{window} P (convex P).
inline void compute_endpoints(FactorInstance& FI) {
    const int N=FI.s.size(); FI.ell.resize(N); FI.u.resize(N);
    for (int i=0;i<N;++i) {
        const i64 s=FI.s[i], e=s+FI.w, c=std::clamp(FI.P.argmin,s,e);
        FI.ell[i]=(Real)FI.P(c); FI.u[i]=(Real)std::max(FI.P(s),FI.P(e));
    }
}
// Teaching decomposition (Theorem equal-width two-chain): L = {g<=0} by s increasing (strongest first),
// R = {g>0} by s decreasing; degenerate items excluded.
inline void compute_sign_split(FactorInstance& FI) {
    const int N=FI.s.size();
    std::vector<int> idx(N); std::iota(idx.begin(),idx.end(),0);
    std::sort(idx.begin(),idx.end(),[&](int a,int b){ return FI.s[a]<FI.s[b] || (FI.s[a]==FI.s[b] && a<b); });
    std::vector<int> Lc, Rc;
    for (int i: idx) { if (FI.u[i]-FI.ell[i] <= 0) continue; i64 g=FI.P(FI.s[i]+FI.w)-FI.P(FI.s[i]); (g<=0?Lc:Rc).push_back(i); }
    std::reverse(Rc.begin(),Rc.end());
    FI.sign_split={Lc,Rc};
}
inline FactorInstance make_factor_instance(std::mt19937_64& rng, int N, const GenParams& G) {
    auto FI=sample_factor_windows(rng,N,G); compute_endpoints(FI); compute_sign_split(FI); return FI;
}
// v0.2 signature (valley at the sample median); output bit-identical to v0.2.
// scale S: fixed-point units per unit of factor; omega = w / sd(F).
inline FactorInstance make_factor_instance(std::mt19937_64& rng, int N, Dist dist, Window win, double omega,
                                           int pieces=3, double asym=3.0, i64 plateau=0, i64 S=1000, i64 slope_unit=10) {
    GenParams G; G.dist=dist; G.win=win; G.omega=omega; G.pieces=pieces; G.asym=asym; G.plateau=plateau; G.S=S; G.slope_unit=slope_unit; G.valley_q=0.5;
    G.legacy_loss=true;
    return make_factor_instance(rng,N,G);
}

// Targets ------------------------------------------------------------------------------------
// [v0.3] (audit F7) m_of_alpha (llround((1-alpha)N)) is removed; use tail_size_exact(N, tail_permille) from
// cvar_core.hpp, which refuses non-integral tail masses.
// eps = floor(rho * W_m(empty)) in fixed-point units (integer)
inline Real eps_of_rho(const std::vector<Real>& ell,const std::vector<Real>& u,int m,double rho){
    Real W=(tail_sum(u,m)-tail_sum(ell,m))/Real(m); return std::floor(Real(rho)*W);
}
inline Real profile_eps_of_rho(const std::vector<Real>& ell,const std::vector<Real>& u,double rho){
    Real s=0; for(size_t i=0;i<u.size();++i) s+=u[i]-ell[i]; return std::floor(Real(rho)*s/Real(u.size()));
}

} // namespace cvar
