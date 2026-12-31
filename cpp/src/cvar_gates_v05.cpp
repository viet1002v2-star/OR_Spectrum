// [v0.5] Gates for the O(N log N) one-level algorithm and the faster count/sum tree.
//   G11  one_tail_exact_descent == one_tail_exact_sweep at EVERY threshold (identical k(t) vectors), identical sets,
//        and == brute force (size) on tie-heavy instances with degenerate items; also on factor instances and on large
//        arbitrary instances; running instance (non-integral data) -> {1,5,6}.
//   G12  CountSumTree item API (item_to_lower / item_to_upper) == value API (replace) on random walks: identical
//        grouped batch answers after every move.  (staircase_tree_finite, which now uses the item API, is compared with
//        the array staircase set-and-trace by G10 in cvar_gates_v04.)
#include "factor_gen.hpp"
#include <iostream>
using namespace cvar;

static void require(bool c,const std::string& m){ if(!c){ std::cerr<<"GATE FAILURE: "<<m<<"\n"; std::exit(1);} }
static std::vector<std::vector<int>> two(std::vector<std::vector<int>> c){ while(c.size()<2) c.push_back({}); return c; }

int main(){
    std::mt19937_64 rng(20261019ULL);
    long long g11a=0,g11b=0,g11c=0,g11d=0,thresholds=0,g12=0;
    // ---------------- G11a running instance
    { auto A=running_A(); auto s=one_tail_exact_descent(A); require(s.Q==std::vector<int>({0,4,5}),"G11 running instance {1,5,6}"); ++g11a; }
    // ---------------- G11b tie-heavy, degenerate items, all thresholds
    for(int t=0;t<30000;++t){
        const int N=1+(int)(rng()%16); Instance I; I.ell.resize(N); I.u.resize(N);
        const int span=1+(int)(rng()%8), wmax=(int)(rng()%6);
        for(int i=0;i<N;++i){ I.ell[i]=(Real)(rng()%(span+1)); I.u[i]=I.ell[i]+(Real)(rng()%(wmax+1)); }
        const int m=1+(int)(rng()%N); I.m={m};
        const Real W=tail_sum(I.u,m)-tail_sum(I.ell,m);                 // m * W_m(empty)
        I.eps={ std::floor(W*(Real)(rng()%1100)/1000.0L/Real(m)) };
        std::vector<long long> ks,kd;
        auto sw=one_tail_exact_sweep(I,&ks); auto de=one_tail_exact_descent(I,&kd);
        require(ks==kd,"G11 descent k(t) == sweep k(t) at every threshold");
        require(sw.Q==de.Q,"G11 descent set == sweep set");
        auto bf=brute_force(I);
        require(de.feasible && finite_feasible(I,de.Q) && de.Q.size()==bf.Q.size(),"G11 descent == brute force (size), certified");
        thresholds+=ks.size(); ++g11b;
    }
    // ---------------- G11c factor instances (generator), compare with the structured staircase as well
    for(int t=0;t<600;++t){
        GenParams G; G.dist=Dist(rng()%4); G.win=(rng()%2)?Window::Offset:Window::Binned; G.omega=(rng()%2)?0.1:0.5;
        G.pieces=2+(int)(rng()%5); G.asym=(rng()%2)?1.0:3.0; G.S=(rng()%2)?20:100000; G.valley_q=0.1+0.2*(rng()%5);
        const int N=100*(1+(int)(rng()%4));
        auto FI=make_factor_instance(rng,N,G);
        Instance I{FI.ell,FI.u,{tail_size_exact(N,(rng()%2)?50:100)},{}}; I.eps.push_back(eps_of_rho(FI.ell,FI.u,I.m[0],0.05+0.1*(rng()%5)));
        std::vector<long long> ks,kd;
        auto sw=one_tail_exact_sweep(I,&ks); auto de=one_tail_exact_descent(I,&kd);
        require(ks==kd && sw.Q==de.Q,"G11 descent == sweep on factor instances (k-vector and set)");
        auto st=staircase_tree_finite(I,two(minimum_chain_partition(I)));
        require(st.Q.size()==de.Q.size(),"G11 descent == staircase (size) on factor instances");
        thresholds+=ks.size(); ++g11c;
    }
    // ---------------- G11d large arbitrary instances (arbitrary dominance width)
    for(int t=0;t<80;++t){
        const int N=1000+(int)(rng()%20000); Instance I; I.ell.resize(N); I.u.resize(N);
        for(int i=0;i<N;++i){ I.ell[i]=(Real)(rng()%100000); I.u[i]=I.ell[i]+(Real)((rng()%5==0)?0:(rng()%50000)); }
        const int m=1+(int)(rng()%N); I.m={m};
        const Real W=tail_sum(I.u,m)-tail_sum(I.ell,m);
        I.eps={ std::floor(W*(Real)(rng()%1000)/1000.0L/Real(m)) };
        std::vector<long long> ks,kd;
        auto sw=one_tail_exact_sweep(I,&ks); auto de=one_tail_exact_descent(I,&kd);
        require(ks==kd && sw.Q==de.Q && finite_feasible(I,de.Q),"G11 descent == sweep on large arbitrary instances");
        thresholds+=ks.size(); ++g11d;
    }
    // ---------------- G12 CountSumTree item API == value API
    for(int t=0;t<2000;++t){
        const int N=1+(int)(rng()%60); Instance I; I.ell.resize(N); I.u.resize(N);
        for(int i=0;i<N;++i){ I.ell[i]=(Real)(rng()%30); I.u[i]=I.ell[i]+(Real)(rng()%10); }
        std::vector<char> low(N,0); std::vector<Real> z=I.u;
        CountSumTree A(I,z), Bt(I,z);
        std::vector<int> ms; for(int m=1;m<=N;++m) if(rng()%3==0) ms.push_back(m); if(ms.empty()) ms.push_back(1+(int)(rng()%N));
        for(int step=0;step<200;++step){
            const int i=(int)(rng()%N);
            if(low[i]){ A.replace(I.ell[i],I.u[i]); Bt.item_to_upper(i); low[i]=0; }
            else      { A.replace(I.u[i],I.ell[i]); Bt.item_to_lower(i); low[i]=1; }
            std::vector<Real> a,b; A.batch_top_sums_grouped(ms,a); Bt.batch_top_sums_grouped(ms,b);
            require(a==b,"G12 item API == value API");
            ++g12;
        }
    }
    std::cout<<"V0.5 GATES GREEN: G11 one-level descent running="<<g11a<<" tie-heavy="<<g11b<<" factor="<<g11c<<" large="<<g11d
             <<" thresholds_compared="<<thresholds<<"; G12 count/sum tree item API steps="<<g12<<"\n";
    return 0;
}
