// [v0.2] Additional correctness gates. The original v0.1 suite (cvar_tests.cpp) is kept unchanged as a
// regression test; this binary adds the gates the audit found missing.
#include "profile_fast.hpp"
#include "factor_gen.hpp"
#include <iostream>
#include <sstream>
using namespace cvar;

static int fails=0;
static void require(bool x,const std::string&s){ if(!x){ std::cerr<<"GATE FAIL: "<<s<<"\n"; ++fails; if(fails>20) std::exit(1);} }
[[maybe_unused]] static std::string qs(const std::vector<int>&Q){std::ostringstream o;o<<"{";for(size_t k=0;k<Q.size();++k){if(k)o<<",";o<<(Q[k]+1);}o<<"}";return o.str();}
// [v0.3] arbitrary integer test tail size (same values as v0.2 m_of_alpha; no confidence-level semantics)
static int test_tail(int n,double a){ return std::max(1,(int)std::llround((1.0-a)*n)); }
static std::vector<std::vector<int>> two(std::vector<std::vector<int>> c){ while(c.size()<2) c.push_back({}); return c; }

// Integer-valued (fixed-point x2) copy of the running instance so the exact hull path applies.
static void running_x10(std::vector<Real>& ell,std::vector<Real>& u){
    auto [e,uu]=running_intervals(); ell.clear(); u.clear();
    for(size_t i=0;i<e.size();++i){ ell.push_back(e[i]*10); u.push_back(uu[i]*10); }
}

// Tie-heavy integer V+plateau factor instance (same family as the audit probe).
static Instance int_factor(std::mt19937_64& rng,int n){
    std::uniform_int_distribution<int> S(-12,12), W(1,4), SL(1,5), PL(0,4);
    int w=W(rng), a=SL(rng), b=SL(rng), plat=PL(rng), v=S(rng)/2;
    auto P=[&](long long x)->long long{ if(x<v) return 5+(long long)a*(v-x); if(x<=v+plat) return 5; return 5+(long long)b*(x-v-plat); };
    Instance I; I.ell.resize(n); I.u.resize(n);
    for(int i=0;i<n;++i){ long long s=(rng()%3==0)?0:S(rng), e=s+w; long long c=std::min<long long>(std::max<long long>(v,s),e);
        I.ell[i]=(Real)P(c); I.u[i]=(Real)std::max(P(s),P(e)); }
    return I;
}

int main(){
    // ---------------- G0: golden baseline table on the running instance ----------------------
    {
        auto A=running_A();
        require(screen_eps(A).size()==3,"G0 A SCREEN-eps=3");
        Instance A0=A; A0.eps={0}; require(screen_eps(A0).size()==3 && screen_eps(A0)==std::vector<int>({0,4,5}),"G0 A SCREEN0={1,5,6}");
        require(top_u(A).size()==3,"G0 A TOPu=3");
        require(top_d(A).size()==4,"G0 A TOPd=4");
        require(best2(A).size()==3,"G0 A BEST2=3");
        require(greedy_tail(A).size()==3 && greedy_tail(A)==greedy_tail_reference(A),"G0 A GREEDY-TAIL=3 (fast==reference)");
        auto [ell,u]=running_intervals(); Real pe=0.5L;
        require(screen_profile(ell,u,pe).size()==6,"G0 B SCREEN=6");
        require(top_u_profile(ell,u,pe).size()==4,"G0 B TOPu=4");
        require(top_d_profile(ell,u,pe).size()==3,"G0 B TOPd=3");
        require(best2_profile(ell,u,pe).size()==3,"G0 B BEST2=3");
        auto gh=greedy_hinge_profile(ell,u,pe), ghr=greedy_hinge_profile_reference(ell,u,pe);
        require(gh.size()==3 && gh==ghr && profile_feasible(ell,u,gh,pe),"G0 B GREEDY-HINGE=3 (lazy==eager)");
        // hull staircase on x10 fixed-point copy: same optimum {4,5,6} and same trace as ramp-array
        std::vector<Real> e10,u10; running_x10(e10,u10);
        std::vector<std::vector<int>> canonical={{0,1,2},{5,4,3}};
        std::vector<std::pair<int,int>> th,tr;
        auto H=staircase_profile_hull(e10,u10,5,canonical,&th);
        auto Rr=staircase_profile_ramp_array(e10,u10,5,canonical,&tr);
        require(H.Q==std::vector<int>({3,4,5}) && Rr.Q==H.Q && th==tr,"G0 B hull staircase = ramp array = {4,5,6}, identical traces");
        // degenerate regression (audit B1): running A + [20,20]
        Instance D=running_A(); D.ell.push_back(20); D.u.push_back(20);
        auto opt=brute_force(D);
        require(opt.Q==std::vector<int>({5}),"G0 degenerate: OPT={6}");
        require(top_u(D)==opt.Q && screen_eps(D)==opt.Q && top_d(D)==opt.Q && greedy_tail(D)==opt.Q,
                "G0 degenerate: TOPu/SCREEN/TOPd/GREEDY never query the [20,20] item");
    }
    // ---------------- G1: tie-heavy integer differential, every output re-certified ----------
    long long g1=0;
    {
        std::mt19937_64 rng(424242);
        for(int tc=0; tc<30000; ++tc){
            int n=3+rng()%8; Instance I=int_factor(rng,n);
            std::set<int> ms; int q=1+rng()%3;
            for(int j=0;j<q;++j){ int r=rng()%4; ms.insert(r==0?1:(r==1?n:1+(int)(rng()%n))); }
            for(int m:ms){ I.m.push_back(m); I.eps.push_back((Real)(rng()%3==0?0:(rng()%4))); }
            I.validate();
            auto ch=two(minimum_chain_partition(I));
            require(ch.size()==2,"G1 h<=2 on integer V+plateau factor family");
            auto B=brute_force(I);
            auto G=grid_two_chain(ch,[&](const auto&Q){return finite_feasible(I,Q);});
            auto S=staircase_two_chain(ch,[&](const auto&Q){return finite_feasible(I,Q);});
            auto T=staircase_tree_finite(I,ch);
            require(B.Q.size()==G.Q.size() && G.Q.size()==S.Q.size() && S.Q.size()==T.Q.size(),"G1 finite exact methods agree");
            for(auto* Q:{&G.Q,&S.Q,&T.Q}) require(finite_feasible(I,*Q),"G1 finite exact output certified");
            if(I.m.size()==1){ auto O=one_tail_exact_threshold_sort(I); require(O.Q.size()==B.Q.size() && finite_feasible(I,O.Q),"G1 one-tail exact"); }
            for(auto H:{screen_eps(I),top_u(I),top_d(I),best2(I),greedy_tail(I)}){
                require(finite_feasible(I,H),"G1 heuristic certified");
                require(H.size()>=B.Q.size(),"G1 heuristic >= OPT");
                for(int i:H) require(nondegenerate(I,i),"G1 heuristic never queries degenerate items");
            }
            require(greedy_tail(I)==greedy_tail_reference(I),"G1 greedy_tail fast == reference (exact on integers)");
            Real pe=(Real)(rng()%4);
            auto PB=brute_force_profile(I.ell,I.u,pe);
            auto PR=staircase_profile_ramp_array(I.ell,I.u,pe,ch);
            auto PH=staircase_profile_hull(I.ell,I.u,pe,ch);
            require(PB.Q.size()==PR.Q.size() && PR.Q.size()==PH.Q.size(),"G1 profile brute=ramp=hull");
            require(profile_feasible(I.ell,I.u,PH.Q,pe) && profile_feasible(I.ell,I.u,PR.Q,pe),"G1 profile outputs certified");
            for(auto H:{screen_profile(I.ell,I.u,pe),top_u_profile(I.ell,I.u,pe),top_d_profile(I.ell,I.u,pe),greedy_hinge_profile(I.ell,I.u,pe)}){
                require(profile_feasible(I.ell,I.u,H,pe) && H.size()>=PB.Q.size(),"G1 profile heuristic certified and >= OPT");
            }
            require(greedy_hinge_profile(I.ell,I.u,pe)==greedy_hinge_profile_reference(I.ell,I.u,pe),"G1 greedy hinge lazy == eager");
            // relative-width profile (general concave benchmark): brute == naive == hull
            {
                const int den=2+rng()%9, num=rng()%den;          // rho in [0,1)
                auto y=relative_profile_bench(I.ell,I.u,num,den);
                auto feas=[&](const std::vector<int>&Q){ return profile_feasible_bench(I.ell,I.u,y,Q); };
                size_t best=I.n()+1;
                for(int mask=0; mask<(1<<I.n()); ++mask){ int k=__builtin_popcount(mask); if((size_t)k>=best) continue;
                    std::vector<int> Q; for(int i=0;i<I.n();++i) if(mask>>i&1) Q.push_back(i); if(feas(Q)) best=k; }
                auto nv=staircase_two_chain(ch,feas);
                auto hh=staircase_profile_hull_grid(ProfileGrid(I.ell,I.u,y),ch);
                require(nv.Q.size()==best && hh.Q.size()==best && feas(hh.Q),"G1 relative profile brute == naive == hull");
                std::vector<Real> yr(y.begin(),y.end()); auto gh=greedy_hinge_bench(I.ell,I.u,yr);
                require(feas(gh) && gh.size()>=best,"G1 relative profile greedy certified");
            }
            ++g1;
        }
    }
    // ---------------- G2: exact factor generator keeps h<=2; sign split == min cover optimum --
    long long g2=0, g2big=0;
    {
        std::mt19937_64 rng(99);
        const Dist dists[]={Dist::Normal,Dist::T3,Dist::Lognormal,Dist::Bimodal};
        for(int tc=0;tc<4000;++tc){
            Dist d=dists[tc%4]; Window w=(tc/4)%2? Window::Binned:Window::Offset;
            int n=4+rng()%9; double omega=(rng()%2)?0.1:0.5; int p=2+rng()%6; i64 plat=(rng()%3==0)? 300:0;
            auto FI=make_factor_instance(rng,n,d,w,omega,p,1.0+(rng()%4),plat);
            Instance I{FI.ell,FI.u,{test_tail(n,0.7)},{0}}; I.eps[0]=eps_of_rho(I.ell,I.u,I.m[0],0.25);
            I.validate(); require(instance_is_integral(I),"G2 integral");
            auto mc=minimum_chain_partition(I);
            require(mc.size()<=2,"G2 exact factor generator: minimum chain cover h<=2");
            for(auto&c:FI.sign_split) require(chain_is_valid(I,c),"G2 sign-split chains are valid dominance chains");
            auto ss=FI.sign_split;
            auto B=brute_force(I);
            auto S1=staircase_tree_finite(I,two(mc)), S2=staircase_tree_finite(I,ss);
            require(S1.Q.size()==B.Q.size() && S2.Q.size()==B.Q.size(),"G2 min-cover and sign-split staircases both optimal");
            Real pe=profile_eps_of_rho(I.ell,I.u,0.25);
            auto PB=brute_force_profile(I.ell,I.u,pe);
            require(staircase_profile_hull(I.ell,I.u,pe,ss).Q.size()==PB.Q.size(),"G2 profile hull (sign split) optimal");
            ++g2;
        }
        // larger N: h<=2 and hull==ramp on exact generator
        for(int tc=0;tc<120;++tc){
            Dist d=dists[tc%4]; Window w=(tc/4)%2? Window::Binned:Window::Offset;
            int n=200+rng()%1800; double omega=(tc%3==0)?0.05:((tc%3==1)?0.25:0.5);
            auto FI=make_factor_instance(rng,n,d,w,omega,3+(tc%5)*3,3.0,(tc%7==0)?200:0);
            Instance I{FI.ell,FI.u,{test_tail(n,0.95)},{0}}; I.eps[0]=eps_of_rho(I.ell,I.u,I.m[0],0.1);
            auto mc=two(minimum_chain_partition(I));
            require(mc.size()==2,"G2 large: h<=2");
            auto T=staircase_tree_finite(I,mc), Snv=staircase_two_chain(mc,[&](const auto&Q){return finite_feasible(I,Q);});
            require(T.Q.size()==Snv.Q.size() && finite_feasible(I,T.Q),"G2 large: tree == naive staircase, certified");
            Real pe=profile_eps_of_rho(I.ell,I.u,0.25);
            auto PH=staircase_profile_hull(I.ell,I.u,pe,mc), PR=staircase_profile_ramp_array(I.ell,I.u,pe,mc);
            require(PH.Q.size()==PR.Q.size() && profile_feasible(I.ell,I.u,PH.Q,pe),"G2 large: hull == ramp, certified");
            ++g2big;
        }
    }
    if(fails){ std::cerr<<fails<<" gate failures\n"; return 1; }
    std::cout<<"V0.2 GATES GREEN: G0 golden+degenerate, G1 tie-heavy="<<g1<<", G2 exact-factor small="<<g2<<" large="<<g2big<<"\n";
    return 0;
}
