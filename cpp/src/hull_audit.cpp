// [v0.5.3] Hull-tree audit harness: gates G1-G4 of the external audit plan (audit/hull/HULL_AUDIT.md).
// Built with -DCVAR_HULL_AUDIT (CMake target hull_audit), so the tree carries the audit counters of hull_tree.hpp;
// with the macro off that header is token-identical to v0.3-v0.5.0 (tests/hull_audit_equivalence.sh).
//
//   part 1  G1-G3  Differential test against an independent oracle.  After every update, for EVERY node:
//                  (G1) the stored pair (p,q) must be the innermost upper bridge of the node's current points,
//                       recomputed from scratch on an explicit array by Andrew's monotone chain with collinear points
//                       kept (a different algorithm from the bridge search);
//                  (G2) the stored ordinates must satisfy the frame invariant: stored = true value - P_v, where P_v
//                       is the sum of the tags of the strict ancestors of v, read from the raw node data;
//                  (G3) max_value() and value_at() must match the array.
//                  For M <= 24 the brute-force check_invariants() runs as well.  Data: ties, collinear,
//                  near-collinear, strictly concave (every point on the hull), convex, generic, zigzag, plateau of
//                  tied maxima, concave piecewise linear; abscissae with gaps 1, 1-3, 1-1000 and spread over
//                  (-2^30, 2^30) with ordinates up to 2^55.  Updates: constants, slope +-1 ramps through grid points,
//                  small affine, capped ramps exactly as apply_ramp (both signs), alternating shears about grid
//                  pivots on overlapping ranges, full range, single points, pivots with slopes up to 1000.
//   part 2  G4     Cost accounting on M = 2^H, 2^H +- 1 and random M for H <= maxH, three data families (generic,
//                  strictly concave, collinear) and seven update families, including the range [1, M-1) whose two
//                  boundary paths have full length.  The counters check every call against the bounds of the paper;
//                  the harness reports maxima and whether the bounds are attained.
//   part 3  G4     The same counters on the complete-profile staircase (staircase_profile_hull_grid, unchanged) on the
//                  scaling instances of the paper, regenerated exactly as paper_tables does and checked against
//                  results/paper/scaling.csv (|Q*|, number of Max calls, grid size M, chain sizes).
//
// Usage: hull_audit <out_dir> <scaling.csv> [diff_ops=400000] [maxH=20] [stair_Ns=1000,...,1000000] [stair_inst=3]
//                   [seed=20261018]
// Exit status 0 and "HULL AUDIT GREEN" iff every check passed and every must-stay-0 counter is 0.
#include "profile_fast.hpp"
#include "factor_gen.hpp"
#include "envelope.hpp"
#include <chrono>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#ifndef CVAR_HULL_AUDIT
#error "hull_audit must be built with -DCVAR_HULL_AUDIT"
#endif
using namespace cvar;
using Tree = RangeAffineHullTree;
using clk = std::chrono::steady_clock;

[[noreturn]] static void fail(const std::string& m){ std::cerr<<"HULL AUDIT FAILURE: "<<m<<"\n"; std::exit(3); }
static std::string s128(i128 v){ if(v==0) return "0"; bool neg=v<0; std::string s; while(v!=0){ int d=(int)(v%10); s+=char('0'+(d<0?-d:d)); v/=10; } if(neg) s+='-'; return std::string(s.rbegin(),s.rend()); }
static double secs(clk::time_point a){ return std::chrono::duration<double>(clk::now()-a).count(); }

// "must stay 0" counters of the audit build, summed
static long long violations(const Tree::Stats& s){
    return s.rb_excess+s.rb_identity_fail+s.up_excess_rebridges+s.up_excess_iter+s.up_visit_fail+s.up_fullcover_fail
          +s.up_partial_fail+s.q_excess+s.height_fail;
}
static std::string violation_detail(const Tree::Stats& s){
    std::ostringstream o;
    o<<"rb_excess="<<s.rb_excess<<" rb_identity_fail="<<s.rb_identity_fail<<" up_excess_rebridges="<<s.up_excess_rebridges
     <<" up_excess_iter="<<s.up_excess_iter<<" up_visit_fail="<<s.up_visit_fail<<" up_fullcover_fail="<<s.up_fullcover_fail
     <<" up_partial_fail="<<s.up_partial_fail<<" q_excess="<<s.q_excess<<" height_fail="<<s.height_fail;
    return o.str();
}

// ================================================================================ independent oracle (G1, G2)
// Upper chain of the points k in [lo,hi) (abscissae increasing) by Andrew's monotone chain, popping only points that
// lie strictly below the segment to the new point, so every point on the upper boundary is kept.  The consecutive
// chain points i < mid <= j lie on one supporting line, i is the rightmost touching point of [lo,mid) and j the
// leftmost touching point of [mid,hi): (i,j) is the innermost upper bridge.  tie = the line touches a third point.
static i128 cross(i64 ox,i128 oy,i64 ax,i128 ay,i64 bx,i128 by){ return i128(ax-ox)*(by-oy)-(ay-oy)*i128(bx-ox); }
static std::pair<int,int> chain_bridge(const std::vector<i64>& X,const std::vector<i128>& Y,int lo,int mid,int hi,
                                       std::vector<int>& h,bool& tie){
    h.clear();
    for(int k=lo;k<hi;++k){
        while(h.size()>=2 && cross(X[h[h.size()-2]],Y[h[h.size()-2]],X[h.back()],Y[h.back()],X[k],Y[k])>0) h.pop_back();
        h.push_back(k);
    }
    size_t t=0; while(h[t+1]<mid) ++t;                       // h[0]=lo < mid <= hi-1 = h.back()
    const int i=h[t], j=h[t+1];
    tie = (t>0 && cross(X[h[t-1]],Y[h[t-1]],X[i],Y[i],X[j],Y[j])==0)
       || (t+2<h.size() && cross(X[i],Y[i],X[j],Y[j],X[h[t+2]],Y[h[t+2]])==0);
    return {i,j};
}
struct Cov { long long nodes=0, tie_bridges=0, leaves=0; };
// Walk the raw tree from the root carrying P_v = sum of the tags of the strict ancestors of v.
static void oracle_check(const Tree& T,const std::vector<i64>& X,const std::vector<i128>& Y,Cov& cov,std::vector<int>& buf,
                         const std::string& ctx){
    struct F { int v; i128 A,B; };
    std::vector<F> st{{0,0,0}};
    while(!st.empty()){
        const F f=st.back(); st.pop_back();
        const auto n=T.raw(f.v);
        if(n.leaf){
            ++cov.leaves;
            if(n.p!=n.lo || n.q!=n.lo || n.yp!=n.yq || i128(n.yp)!=Y[n.lo]-(f.A*X[n.lo]+f.B))
                fail(ctx+": leaf "+std::to_string(n.lo)+" violates the frame invariant");
            continue;
        }
        const int mid=n.lo+(n.hi-n.lo)/2;
        const auto L=T.raw(n.left), R=T.raw(n.right);
        if(L.lo!=n.lo || L.hi!=mid || R.lo!=mid || R.hi!=n.hi) fail(ctx+": layout");
        bool tie=false; const auto br=chain_bridge(X,Y,n.lo,mid,n.hi,buf,tie);
        ++cov.nodes; if(tie) ++cov.tie_bridges;
        if(n.p!=br.first || n.q!=br.second)
            fail(ctx+": node ["+std::to_string(n.lo)+","+std::to_string(n.hi)+") stores bridge ("+std::to_string(n.p)+","+
                 std::to_string(n.q)+"), monotone chain gives ("+std::to_string(br.first)+","+std::to_string(br.second)+")");
        if(i128(n.yp)!=Y[n.p]-(f.A*X[n.p]+f.B) || i128(n.yq)!=Y[n.q]-(f.A*X[n.q]+f.B))
            fail(ctx+": node ["+std::to_string(n.lo)+","+std::to_string(n.hi)+") violates the frame invariant");
        st.push_back({n.left,f.A+n.tA,f.B+n.tB}); st.push_back({n.right,f.A+n.tA,f.B+n.tB});
    }
}

// ================================================================================ part 1: G1-G3
static std::vector<i64> gen_X(std::mt19937_64& rng,int M,int mode){
    std::vector<i64> X(M);
    if(mode==3){ std::set<i64> s; while((int)s.size()<M) s.insert((i64)(rng()%((1ULL<<31)-1))-((1LL<<30)-1)); X.assign(s.begin(),s.end()); return X; }
    i64 cur=(i64)(rng()%21)-10;
    for(int k=0;k<M;++k){ cur += mode==0 ? 1 : mode==1 ? 1+(i64)(rng()%3) : 1+(i64)(rng()%1000); X[k]=cur; }
    return X;
}
static const char* kDataName[9]={"ties","collinear","near_collinear","concave_all_on_hull","convex","generic","zigzag","plateau","concave_pl"};
static const char* kUpdName[10]={"const","ramp_pm1","small_affine","apply_ramp","alt_shear","full","single","pivot_slope1000",
                                 "tie_max","level_hull_edge"};
static std::vector<i128> gen_Y(std::mt19937_64& rng,const std::vector<i64>& X,int mode,bool huge){
    const int M=X.size(); std::vector<i128> Y(M);
    const i128 c=X[M/2], a=(i64)(rng()%7)-3, b=(i64)(rng()%11)-5, W=(i128(X[M-1])-X[0])/4;
    for(int k=0;k<M;++k){
        const i128 d=i128(X[k])-c, ad=d<0?-d:d;
        switch(mode){
            case 0: Y[k]=(i64)(rng()%7)-3; break;                                   // many ties
            case 1: Y[k]=a*X[k]+b; break;                                           // all collinear
            case 2: Y[k]=a*X[k]+b+(i64)(rng()%3)-1; break;                          // near-collinear
            case 3: Y[k]=-d*d; break;                                               // strictly concave: all on the hull
            case 4: Y[k]=d*d; break;                                                // convex: only the ends on the hull
            case 5: Y[k]= huge ? (i128)((i64)(rng()%(1ULL<<56))-(1LL<<55)) : (i128)((i64)(rng()%2000001)-1000000); break;
            case 6: Y[k]=(k%2)?0:10; break;                                         // zigzag, collinear tops
            case 7: Y[k]= ad>W ? -(ad-W) : 0; break;                                // plateau of tied maxima
            default: Y[k]=-3*ad; break;                                             // concave PL, two collinear runs
        }
    }
    return Y;
}
struct Upd { int l,r; i64 a,b; };
// upper chain of all points (collinear points kept), for the update family that levels a hull edge
static void upper_chain(const std::vector<i64>& X,const std::vector<i128>& Y,std::vector<int>& h){
    h.clear();
    for(int k=0;k<(int)X.size();++k){
        while(h.size()>=2 && cross(X[h[h.size()-2]],Y[h[h.size()-2]],X[h.back()],Y[h.back()],X[k],Y[k])>0) h.pop_back();
        h.push_back(k);
    }
}
static void gen_updates(std::mt19937_64& rng,const std::vector<i64>& X,const std::vector<i128>& Y,int kind,std::vector<Upd>& out){
    const int M=X.size(); out.clear();
    auto rr=[&](int& l,int& r){ l=rng()%(M+1); r=rng()%(M+1); if(l>r) std::swap(l,r); };
    int l,r; rr(l,r);
    switch(kind){
        case 0: out.push_back({l,r,0,(i64)(rng()%9)-4}); break;
        case 1: { const i64 a=(rng()&1)?1:-1; out.push_back({l,r,a,-a*X[std::min(r,M-1)]}); } break;
        case 2: out.push_back({l,r,(i64)(rng()%7)-3,(i64)(rng()%21)-10}); break;
        case 3: { // capped ramp of one item exactly as apply_ramp in profile_fast.hpp (reveal s=+1, unreveal s=-1)
            const i64 lo=X[0]-2, hi=X[M-1]+2;
            i64 e=lo+(i64)(rng()%(unsigned long long)(hi-lo+1)), u=lo+(i64)(rng()%(unsigned long long)(hi-lo+1));
            if(e>u) std::swap(e,u);
            if(rng()%3==0) e=X[rng()%M];
            if(rng()%3==0 || u<e) u=std::max(e,X[rng()%M]);
            const i64 d=u-e; const i64 s=(rng()&1)?1:-1;
            const int P=std::upper_bound(X.begin(),X.end(),e)-X.begin(), U=std::lower_bound(X.begin(),X.end(),u)-X.begin();
            if(d!=0){ out.push_back({0,P,0,-s*d}); out.push_back({P,U,s,-s*u}); }
        } break;
        case 4: { // alternating shears about grid pivots on overlapping ranges
            const i64 K=1+(i64)(rng()%50); const int p1=rng()%M, p2=rng()%M; int l2,r2; rr(l2,r2);
            out.push_back({l,r,K,-K*X[p1]}); out.push_back({l2,r2,-K,K*X[p2]});
        } break;
        case 5: out.push_back({0,M,(i64)(rng()%7)-3,(i64)(rng()%21)-10}); break;
        case 6: { const int k=rng()%M; out.push_back({k,k+1,(i64)(rng()%7)-3,(i64)(rng()%41)-20}); } break;
        case 7: { const i64 a=(i64)(rng()%2001)-1000; const int p=rng()%M; out.push_back({l,r,a,-a*X[p]}); } break;
        case 9: { // level a random edge of the upper hull of all points: subtract its line (integral slopes only), so
                  // that the maximum is attained at both endpoints (and at every point between them on the line)
            std::vector<int> h; upper_chain(X,Y,h);
            std::vector<std::pair<int,int>> ok;
            for(size_t t=0;t+1<h.size();++t){ const i128 dx=X[h[t+1]]-X[h[t]], dy=Y[h[t+1]]-Y[h[t]]; if(dy%dx==0) ok.push_back({h[t],h[t+1]}); }
            if(!ok.empty()){
                const auto e=ok[rng()%ok.size()]; const i128 sl=(Y[e.second]-Y[e.first])/(X[e.second]-X[e.first]);
                const i128 b=-(Y[e.first]-sl*X[e.first]);
                if(sl>-(i128(1)<<40) && sl<(i128(1)<<40) && b>-(i128(1)<<58) && b<(i128(1)<<58)){ out.push_back({0,M,(i64)-sl,(i64)b}); break; }
            }
        } [[fallthrough]];
        default: { // tie the maximum: lift one point to the current maximum
            const int k=rng()%M; i128 mx=Y[0]; for(int j=1;j<M;++j) mx=std::max(mx,Y[j]);
            out.push_back({k,k+1,0,(i64)(mx-Y[k])});
        } break;
    }
}

static void part1(std::mt19937_64& rng,long long diff_ops,std::ostream& log){
    const auto t0=clk::now();
    long long ops=0, trees=0, refused=0, max_ties=0, brute=0, build_checks=0;
    Cov cov; Tree::Stats agg; std::vector<int> buf;
    std::map<std::string,long long> by_data, by_upd;
    while(ops<diff_ops){
        const int pick=rng()%100;
        int M = pick<70 ? 1+(int)(rng()%64) : pick<95 ? 65+(int)(rng()%536) : 601+(int)(rng()%2400);
        const bool huge = (rng()%10==0); if(huge) M=std::min(M,300);
        const int xm = huge ? 3 : (int)(rng()%3);
        int ym=rng()%9; if(huge && (ym==3 || ym==4)) ym=5;
        const auto X=gen_X(rng,M,xm); auto Y=gen_Y(rng,X,ym,huge);
        std::vector<i64> Y64(M); for(int k=0;k<M;++k) Y64[k]=(i64)Y[k];
        Tree T(X,Y64); ++trees;
        const std::string tctx="tree "+std::to_string(trees)+" (M="+std::to_string(M)+", data="+kDataName[ym]+(huge?", huge":"")+")";
        oracle_check(T,X,Y,cov,buf,tctx+" after build"); ++build_checks;
        const int nops=1+rng()%200; std::vector<Upd> U;
        bool stop=false;
        for(int t=0;t<nops && ops<diff_ops && !stop;++t){
            const int kind=rng()%10; gen_updates(rng,X,Y,kind,U);
            for(const Upd& u: U){
                try{ T.range_add(u.l,u.r,u.a,u.b); }
                catch(const std::overflow_error&){
                    ++refused; auto v=T.values(); for(int k=0;k<M;++k) if(i128(v[k])!=Y[k]) fail(tctx+": refused update modified the tree");
                    stop=true; break;
                }
                for(int k=std::max(u.l,0);k<std::min(u.r,M);++k) Y[k]+=i128(u.a)*X[k]+u.b;
                ++ops; ++by_data[kDataName[ym]]; ++by_upd[kUpdName[kind]];
                const std::string ctx=tctx+" op "+std::to_string(ops)+" ("+kUpdName[kind]+")";
                oracle_check(T,X,Y,cov,buf,ctx);
                i128 mx=Y[0]; for(int k=1;k<M;++k) mx=std::max(mx,Y[k]);
                int nmax=0; for(int k=0;k<M;++k) nmax+=(Y[k]==mx);
                if(nmax>=2) ++max_ties;
                if(i128(T.max_value())!=mx) fail(ctx+": max_value "+s128(T.max_value())+" != "+s128(mx));
                const int k=rng()%M; if(i128(T.value_at(k))!=Y[k]) fail(ctx+": value_at");
                std::string why; if(M<=24){ ++brute; if(!T.check_invariants(&why)) fail(ctx+": brute force: "+why); }
                if(!T.assert_ordinate_bound(&why)) fail(ctx+": ordinate bound: "+why);
            }
        }
        const auto& s=T.stats();
        if(violations(s)) fail(tctx+": audit counters: "+violation_detail(s));
        agg.rule1+=s.rule1; agg.rule2+=s.rule2; agg.rule3+=s.rule3; agg.rule4+=s.rule4; agg.leafA+=s.leafA; agg.leafB+=s.leafB;
        agg.recomputes+=s.recomputes; agg.updates+=s.updates; agg.queries+=s.queries;
        agg.on1+=s.on1; agg.on2+=s.on2; agg.rule4_eq+=s.rule4_eq; agg.leafA_on+=s.leafA_on; agg.leafB_on+=s.leafB_on; agg.q_ties+=s.q_ties;
    }
    std::ostringstream o;
    o<<"G1-G3 GREEN: ops="<<ops<<" trees="<<trees<<" oracle_node_checks="<<cov.nodes<<" (bridges touching >=3 points="<<cov.tie_bridges
     <<") leaf_frame_checks="<<cov.leaves<<" build_checks="<<build_checks<<" brute_force_checks(M<=24)="<<brute
     <<" max_checks="<<ops<<" (tied maxima="<<max_ties<<") refused_updates="<<refused
     <<" rules: r1="<<agg.rule1<<" r2="<<agg.rule2<<" r3="<<agg.rule3<<" r4="<<agg.rule4<<" leafA="<<agg.leafA<<" leafB="<<agg.leafB
     <<" rebridges="<<agg.recomputes<<" time="<<std::fixed<<std::setprecision(1)<<secs(t0)<<"s\n";
    o<<"  boundary cases decided: alpha2_on_Lb="<<agg.on1<<" beta1_on_La="<<agg.on2<<" rule4_xX_eq_x0="<<agg.rule4_eq
     <<" leafA_on_line="<<agg.leafA_on<<" leafB_on_line="<<agg.leafB_on<<" Max_zero_slope_steps="<<agg.q_ties<<"\n";
    o<<"  ops by data family:"; for(auto& kv: by_data) o<<" "<<kv.first<<"="<<kv.second; o<<"\n";
    o<<"  ops by update family:"; for(auto& kv: by_upd) o<<" "<<kv.first<<"="<<kv.second; o<<"\n";
    std::cout<<o.str(); log<<o.str();
}

// ================================================================================ part 2: G4 bounds and tightness
static void part2(std::mt19937_64& rng,int maxH,const std::string& csvpath,std::ostream& log){
    const auto t0=clk::now();
    std::ofstream csv(csvpath);
    csv<<"H,M,data,updates,queries,max_rebridges,bound_rebridges,max_iter,bound_iter,tight_updates,max_visits,bound_visits,"
         "max_fullcovers,max_rb_iter,bound_rb_iter,rb_tight,rebridges,max_q_iter,bound_q,build_iter,build_iter_per_M,rule3,"
         "max_evals_per_iter,max_desc_per_iter,violations\n";
    long long runs=0, upd=0, rb=0, q=0, viol=0, maxev=0, maxde=0; bool tight_all=true; std::ostringstream tightlog;
    double build_ratio_max=0;
    const char* fam[3]={"generic","concave_all_on_hull","collinear"};
    for(int H=0;H<=maxH;++H){
        std::vector<long long> Ms={1LL<<H};
        if(H>=2){ Ms.push_back((1LL<<H)-1); Ms.push_back((1LL<<H)+1); }
        if(H>=3) for(int t=0;t<2;++t) Ms.push_back((1LL<<(H-1))+1+(long long)(rng()%((1ULL<<(H-1))-1)));
        for(long long Ml: Ms) for(int f=0;f<3;++f){
            const int M=(int)Ml;
            std::vector<i64> X(M); i64 cur=-(i64)M; for(int k=0;k<M;++k){ cur+=1+(i64)(rng()%3); X[k]=cur; }
            std::vector<i64> Y(M); const i64 c=X[M/2];
            for(int k=0;k<M;++k){ const i64 d=X[k]-c; Y[k] = f==0 ? (i64)(rng()%2000001)-1000000 : f==1 ? -d*d : 3*X[k]-7; }
            Tree T(X,Y);
            const int Ht=T.height();
            if(Ht!=Tree::ceil_log2(M)) fail("height");
            std::vector<i128> dA(M+1,0), dB(M+1,0);
            auto add=[&](int l,int r,i64 a,i64 b){
                if(l<0) l=0;
                if(r>M) r=M;
                T.range_add(l,r,a,b);
                if(l<r){ dA[l]+=a; dA[r]-=a; dB[l]+=b; dB[r]-=b; }
                (void)T.max_value();
            };
            auto ab=[&](i64& a,i64& b){ do{ a=(i64)(rng()%11)-5; b=(i64)(rng()%2001)-1000; }while(a==0&&b==0); };
            i64 a,b;
            if(M>=3) for(int t=0;t<60;++t){ ab(a,b); add(1,M-1,a,b); }                       // both boundary paths full length
            for(int t=0;t<120;++t){ int l=rng()%(M+1), r=rng()%(M+1); if(l>r) std::swap(l,r); ab(a,b); add(l,r,a,b); }
            for(int t=0;t<20;++t){ ab(a,b); add(0,1+rng()%M,a,b); ab(a,b); add(rng()%M,M,a,b); }
            for(int t=0;t<40;++t){ const i64 K=1+(i64)(rng()%50); int l=rng()%(M+1), r=rng()%(M+1); if(l>r) std::swap(l,r);
                                   add(l,r,K,-K*X[rng()%M]); l=rng()%(M+1); r=rng()%(M+1); if(l>r) std::swap(l,r); add(l,r,-K,K*X[rng()%M]); }
            for(int t=0;t<10;++t){ ab(a,b); add(0,M,a,b); }
            for(int t=0;t<30;++t){ ab(a,b); const int k=rng()%M; add(k,k+1,a,b); }
            // correctness at the end (difference arrays)
            i128 A=0,B=0,mx=0; auto v=T.values();
            for(int k=0;k<M;++k){ A+=dA[k]; B+=dB[k]; const i128 y=i128(Y[k])+A*X[k]+B; if(i128(v[k])!=y) fail("part2 values M="+std::to_string(M)); if(k==0||y>mx) mx=y; }
            if(i128(T.max_value())!=mx) fail("part2 max M="+std::to_string(M));
            const auto& s=T.stats();
            const long long rbB = Ht>=1 ? 2LL*Ht-1 : 0, itB = Ht>=1 ? 2LL*Ht*Ht-2LL*Ht+1 : 0, visB = Ht>=1 ? 4LL*Ht-1 : 1;
            const long long rbIterB = Ht>=1 ? 2LL*Ht-1 : 0;
            const long long V=violations(s); viol+=V;
            if(V) fail("part2 M="+std::to_string(M)+" "+fam[f]+": "+violation_detail(s));
            const double br=(double)s.build_iter/M; build_ratio_max=std::max(build_ratio_max,br);
            csv<<Ht<<","<<M<<","<<fam[f]<<","<<s.updates<<","<<s.queries<<","<<s.up_max_rebridges<<","<<rbB<<","<<s.up_max_iter<<","<<itB<<","
               <<s.up_tight<<","<<s.up_max_visits<<","<<visB<<","<<s.up_max_fullcovers<<","<<s.rb_max_iter<<","<<rbIterB<<","<<s.rb_tight<<","
               <<s.recomputes<<","<<s.q_max_iter<<","<<Ht<<","<<s.build_iter<<","<<std::setprecision(4)<<br<<","<<s.rule3<<","
               <<s.max_evals_iter<<","<<s.max_desc_iter<<","<<V<<"\n";
            ++runs; upd+=s.updates; rb+=s.recomputes; q+=s.queries; maxev=std::max(maxev,s.max_evals_iter); maxde=std::max(maxde,s.max_desc_iter);
            // tightness on M = 2^H, generic data: the bounds must be attained exactly
            if(f==0 && M==(1<<H) && H>=1){
                const bool ok = s.up_max_rebridges==rbB && s.up_max_iter==itB && s.rb_max_iter==rbIterB && s.q_max_iter==Ht && s.up_max_visits==visB;
                if(!ok) tight_all=false;
                tightlog<<"  H="<<H<<" M="<<M<<": rebridges "<<s.up_max_rebridges<<"/"<<rbB<<", iterations "<<s.up_max_iter<<"/"<<itB
                        <<" (attained by "<<s.up_tight<<" of "<<s.updates<<" updates), visits "<<s.up_max_visits<<"/"<<visB
                        <<", one rebridge "<<s.rb_max_iter<<"/"<<rbIterB<<", Max "<<s.q_max_iter<<"/"<<Ht<<(ok?"":"  NOT ATTAINED")<<"\n";
            }
        }
    }
    std::ostringstream o;
    o<<"G4 BOUNDS GREEN: runs="<<runs<<" (M up to "<<((1LL<<maxH)+1)<<") audited updates="<<upd<<" rebridges="<<rb<<" Max queries="<<q
     <<" violations="<<viol<<" max point evaluations per iteration="<<maxev<<" max tag reads per iteration="<<maxde
     <<" max build iterations per leaf="<<std::setprecision(3)<<build_ratio_max<<" bounds attained on M=2^H (generic data): "<<(tight_all?"all":"NOT ALL")
     <<" time="<<std::fixed<<std::setprecision(1)<<secs(t0)<<"s\n"<<tightlog.str();
    std::cout<<o.str(); log<<o.str();
}

// ================================================================================ part 3: the paper's staircase
struct Ref { long long M,n1,n2,k,calls; };
static std::map<std::pair<long long,int>,Ref> read_scaling(const std::string& path){
    std::ifstream f(path); if(!f) fail("cannot read "+path);
    std::string line; std::getline(f,line);
    std::vector<std::string> head; { std::stringstream ss(line); std::string c; while(std::getline(ss,c,',')) head.push_back(c); }
    auto col=[&](const std::string& n){ for(size_t i=0;i<head.size();++i) if(head[i]==n) return (int)i; fail("scaling.csv: no column "+n); };
    const int cN=col("N"), cI=col("inst"), cM=col("M"), c1=col("n1"), c2=col("n2"), cK=col("prof_k"), cC=col("prof_calls");
    std::map<std::pair<long long,int>,Ref> out;
    while(std::getline(f,line)){
        std::vector<std::string> v; std::stringstream ss(line); std::string c; while(std::getline(ss,c,',')) v.push_back(c);
        if((int)v.size()<(int)head.size()) continue;
        out[{atoll(v[cN].c_str()),atoi(v[cI].c_str())}]=Ref{atoll(v[cM].c_str()),atoll(v[c1].c_str()),atoll(v[c2].c_str()),atoll(v[cK].c_str()),atoll(v[cC].c_str())};
    }
    return out;
}
static void part3(const std::vector<long long>& Ns,int ninst,const std::string& scaling,const std::string& csvpath,std::ostream& log){
    const auto ref=read_scaling(scaling);
    std::ofstream csv(csvpath);
    csv<<"N,inst,M,H,n1,n2,Qstar,max_calls,updates,queries,max_rebridges,bound_rebridges,max_iter,bound_iter,mean_iter,"
         "max_rb_iter,bound_rb_iter,max_q_iter,bound_q,build_iter_per_M,violations,matches_paper,seconds\n";
    std::ostringstream o; long long checked=0;
    for(long long N: Ns) for(int k=0;k<ninst;++k){
        const auto t0=clk::now();
        // instance exactly as paper_tables scale (default PIECES=4, ASYM=1, VALLEYQ=0.5)
        GenParams G; G.dist=Dist::Normal; G.win=Window::Offset; G.omega=0.1; G.plateau=0; G.S=1000000; G.slope_unit=10;
        G.pieces=4; G.asym=1.0; G.valley_q=0.5;
        std::mt19937_64 rng(0xC0FFEEULL*1000003ULL + 7919ULL*(unsigned long long)N + 104729ULL*(unsigned long long)k);
        FactorInstance FI=sample_factor_windows(rng,(int)N,G);
        const Envelope Ep=envelope_of(FI.P.a,FI.P.b);
        const Endpoints E=endpoints_binary_search(Ep,FI.s,FI.w);
        if(E.scale!=1) fail("unexpected fractional minimum");
        FI.ell.assign(E.ell.begin(),E.ell.end()); FI.u.assign(E.u.begin(),E.u.end());
        compute_sign_split(FI);
        const auto chains=FI.sign_split;
        const Real pe=profile_eps_of_rho(FI.ell,FI.u,0.25);
        const ProfileGrid PG(FI.ell,FI.u,pe);
        std::vector<std::pair<int,int>> trace; Tree::Stats s;
        const Solution sp=staircase_profile_hull_grid(PG,chains,&trace,&s);
        const int M=PG.X.size(), H=Tree::ceil_log2(M);
        const long long rbB=2LL*H-1, itB=2LL*H*H-2LL*H+1;
        const auto it=ref.find({N,k});
        if(it==ref.end()) fail("scaling.csv has no row N="+std::to_string(N)+" inst="+std::to_string(k));
        const Ref& R=it->second;
        const bool match = R.M==M && R.n1==(long long)chains[0].size() && R.n2==(long long)chains[1].size()
                        && R.k==(long long)sp.Q.size() && R.calls==(long long)trace.size();
        if(!match) fail("part3 N="+std::to_string(N)+" inst="+std::to_string(k)+": audit run differs from results/paper/scaling.csv");
        if(!profile_feasible(FI.ell,FI.u,sp.Q,pe)) fail("part3: staircase output uncertified");
        const long long V=violations(s);
        if(V) fail("part3 N="+std::to_string(N)+": "+violation_detail(s));
        const double stair_iter=(double)(s.bridge_steps-s.build_iter), mean=s.updates? stair_iter/s.updates : 0.0;
        const double sec=secs(t0);
        csv<<N<<","<<k<<","<<M<<","<<H<<","<<chains[0].size()<<","<<chains[1].size()<<","<<sp.Q.size()<<","<<trace.size()<<","<<s.updates<<","
           <<s.queries<<","<<s.up_max_rebridges<<","<<rbB<<","<<s.up_max_iter<<","<<itB<<","<<std::setprecision(5)<<mean<<","
           <<s.rb_max_iter<<","<<rbB<<","<<s.q_max_iter<<","<<H<<","<<(double)s.build_iter/M<<","<<V<<","<<match<<","<<std::setprecision(4)<<sec<<"\n";
        o<<"  N="<<N<<" inst="<<k<<" M="<<M<<" H="<<H<<" |Q*|="<<sp.Q.size()<<" Max calls="<<trace.size()<<" (= paper) updates="<<s.updates
         <<": rebridges/update max "<<s.up_max_rebridges<<"/"<<rbB<<", iterations/update max "<<s.up_max_iter<<"/"<<itB<<" mean "
         <<std::setprecision(4)<<mean<<", one rebridge max "<<s.rb_max_iter<<"/"<<rbB<<", Max "<<s.q_max_iter<<"/"<<H
         <<", build "<<std::setprecision(3)<<(double)s.build_iter/M<<" iterations/leaf, violations 0, "<<std::setprecision(1)<<std::fixed<<sec<<"s\n";
        o.unsetf(std::ios::fixed);
        ++checked;
        std::cerr<<"part3 N="<<N<<" inst="<<k<<" done ("<<sec<<"s)\n";
    }
    std::ostringstream h; h<<"G4 STAIRCASE GREEN: "<<checked<<" paper instances, every counter within its bound, |Q*|, Max calls, M, n1, n2 equal to results/paper/scaling.csv\n";
    std::cout<<h.str()<<o.str(); log<<h.str()<<o.str();
}

static std::vector<long long> parse_list(const std::string& s){ std::vector<long long> v; std::stringstream ss(s); std::string t; while(std::getline(ss,t,',')) v.push_back(atoll(t.c_str())); return v; }

int main(int argc,char** argv){
    if(argc<3){ std::cerr<<"usage: hull_audit <out_dir> <scaling.csv> [diff_ops] [maxH] [stair_Ns] [stair_inst] [seed]\n"; return 2; }
    const std::string out=argv[1], scaling=argv[2];
    const long long diff_ops = argc>3 ? atoll(argv[3]) : 400000;
    const int maxH = argc>4 ? atoi(argv[4]) : 20;
    const auto Ns = parse_list(argc>5 ? argv[5] : "1000,10000,100000,300000,1000000");
    const int ninst = argc>6 ? atoi(argv[6]) : 3;
    const unsigned long long seed = argc>7 ? strtoull(argv[7],nullptr,10) : 20261018ULL;
    std::ofstream log(out+"/hull_audit_summary.txt");
    log<<"hull_audit diff_ops="<<diff_ops<<" maxH="<<maxH<<" stair_Ns="<<(argc>5?argv[5]:"1000,10000,100000,300000,1000000")
       <<" stair_inst="<<ninst<<" seed="<<seed<<" compiler="<<__VERSION__<<"\n";
    std::mt19937_64 rng(seed);
    try{
        if(diff_ops>0) part1(rng,diff_ops,log);
        if(maxH>=0) part2(rng,maxH,out+"/g4_bounds.csv",log);
        if(!Ns.empty() && ninst>0) part3(Ns,ninst,scaling,out+"/g4_staircase.csv",log);
    }catch(const std::exception& e){ fail(std::string("exception: ")+e.what()); }
    std::cout<<"HULL AUDIT GREEN\n"; log<<"HULL AUDIT GREEN\n";
    return 0;
}
