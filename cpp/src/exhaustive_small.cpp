// [v0.3] Exhaustive search over a finite domain of small integer instances (audit F1: explicit, reproducible
// counterexamples instead of stochastic-search ratios).
//
// Domain D(n_max,K): every multiset of N<=n_max intervals [l,u] with integers 0<=l<=u<=K, every tail size m,
// every tolerance at which the optimum can change:
//   Q1  : m in 1..N, eps = beta/m, beta = 0..W-1 with W = Tail_m(u)-Tail_m(l)   (so OPT >= 1)
//   PROF: common eps = c/m' for all distinct fractions below max_m W_m(empty)    (so OPT >= 1)
// Data are scaled by L = lcm(1..N) so that every eps is an integer in the fixed-point contract.
// OPT is computed from an all-subsets table; TOP-u / TOP-d / SCREEN / GREEDY are simulated on the same table
// with the library tie-breaks, and cross-checked against the LIBRARY functions on every failure (first
// 20000 per statistic) and on a 1/97 sample of all cases.  Results are exact for the domain: the maximum
// ratio reported is the true maximum over D, and the first failure found is a minimum-N counterexample.
//
// Usage: exhaustive_small <n_max_q1> <n_max_prof> <K> <out_dir>
#include "witness_io.hpp"
#include <filesystem>
#include <iostream>
#include <iomanip>
#include <map>
using namespace cvar;

static long long lcm_upto(int n){ long long L=1; for(int k=2;k<=n;++k) L=L/std::gcd(L,(long long)k)*k; return L; }

struct Stat {
    long long cases=0, fails=0, libchecks=0; double maxratio=1.0;
    bool haveMin=false, haveMax=false; Witness wmin, wmax;
};
static const char* HN[5]={"TOP-u","TOP-d","BEST2","SCREEN","GREEDY"};

int main(int argc,char**argv){
    if(argc<5){ std::cerr<<"usage: exhaustive_small n_max_q1 n_max_prof K out_dir\n"; return 1; }
    const int nq1=atoi(argv[1]), nprof=atoi(argv[2]), K=atoi(argv[3]); const std::string outdir=argv[4];
    std::filesystem::create_directories(outdir);
    std::vector<std::pair<int,int>> iv; for(int l=0;l<=K;++l) for(int u=l;u<=K;++u) iv.push_back({l,u});
    const int Tn=iv.size();
    // stats[target][heuristic][hclass]
    std::map<std::string,Stat> st;
    auto key=[&](const std::string& t,int h,int hc){ return t+"|"+HN[h]+"|h"+std::to_string(hc); };
    long long instances=0, libmismatch=0, optchecks=0, sweepchecks=0, descentchecks=0; unsigned long long caseCounter=0;
    const int nmax=std::max(nq1,nprof);
    for(int N=1;N<=nmax;++N){
        const long long L=lcm_upto(N);
        std::vector<int> idx(N,0);
        while(true){
            // ---- instance
            std::vector<long long> ell(N),u(N); for(int i=0;i<N;++i){ ell[i]=iv[idx[i]].first; u[i]=iv[idx[i]].second; }
            std::vector<int> ND; for(int i=0;i<N;++i) if(u[i]>ell[i]) ND.push_back(i);
            const int nd=ND.size();
            if(nd>0){
                ++instances;
                Instance I0; for(int i=0;i<N;++i){ I0.ell.push_back((Real)(L*ell[i])); I0.u.push_back((Real)(L*u[i])); }
                const int h=minimum_chain_partition(I0).size(); const int hc=std::min(h,3);
                const int S=1<<nd;
                // table T[mask][m] (unscaled), m=1..N
                std::vector<long long> T((size_t)S*(N+1),0); std::vector<long long> z(N);
                for(int mask=0;mask<S;++mask){
                    for(int i=0;i<N;++i) z[i]=u[i];
                    for(int b=0;b<nd;++b) if(mask>>b&1) z[ND[b]]=ell[ND[b]];
                    std::sort(z.begin(),z.end(),std::greater<long long>());
                    long long s=0; for(int m=1;m<=N;++m){ s+=z[m-1]; T[(size_t)mask*(N+1)+m]=s; }
                }
                std::vector<long long> Tl(N+1,0); { auto e=ell; std::sort(e.begin(),e.end(),std::greater<long long>()); long long s=0; for(int m=1;m<=N;++m){ s+=e[m-1]; Tl[m]=s; } }
                auto Tq=[&](int mask,int m){ return T[(size_t)mask*(N+1)+m]; };
                // orders (library tie-breaks), as bit indices
                std::vector<int> ou(nd),od(nd); std::iota(ou.begin(),ou.end(),0); std::iota(od.begin(),od.end(),0);
                std::sort(ou.begin(),ou.end(),[&](int a,int b){ int ia=ND[a],ib=ND[b]; if(u[ia]!=u[ib]) return u[ia]>u[ib]; long long da=u[ia]-ell[ia],db=u[ib]-ell[ib]; if(da!=db) return da>db; return ia<ib; });
                std::sort(od.begin(),od.end(),[&](int a,int b){ int ia=ND[a],ib=ND[b]; long long da=u[ia]-ell[ia],db=u[ib]-ell[ib]; if(da!=db) return da>db; if(u[ia]!=u[ib]) return u[ia]>u[ib]; return ia<ib; });
                std::vector<int> pu(nd+1,0),pd(nd+1,0); for(int k=0;k<nd;++k){ pu[k+1]=pu[k]|(1<<ou[k]); pd[k+1]=pd[k]|(1<<od[k]); }
                auto toSet=[&](int mask){ std::vector<int> Q; for(int b=0;b<nd;++b) if(mask>>b&1) Q.push_back(ND[b]); std::sort(Q.begin(),Q.end()); return Q; };
                auto record=[&](const std::string& tgt,int hh,int hres,int opt,int optmask,int hmask,
                                const std::vector<int>& ms,const std::vector<i64>& eps,i64 peps,const std::string& src,bool libcheck){
                    Stat& s=st[key(tgt,hh,hc)]; ++s.cases;
                    if(hres<opt){ std::cerr<<"heuristic below OPT: impossible ("<<tgt<<" "<<HN[hh]<<")\n"; exit(2); }
                    const bool fail = hres>opt;
                    // library cross-check
                    if(libcheck || (fail && s.libchecks<20000)){
                        ++s.libchecks;
                        std::vector<int> Q;
                        if(tgt=="Q1"){ Instance I=I0; I.m=ms; for(i64 e:eps) I.eps.push_back((Real)e); Q=run_heuristic_finite(HN[hh],I); if(!finite_feasible(I,Q)){ std::cerr<<"library heuristic uncertified\n"; exit(2);} }
                        else { Q=run_heuristic_profile(HN[hh],I0.ell,I0.u,(Real)peps); if(!profile_feasible(I0.ell,I0.u,Q,(Real)peps)){ std::cerr<<"library heuristic uncertified\n"; exit(2);} }
                        if((int)Q.size()!=hres){ ++libmismatch; std::cerr<<"LIBRARY MISMATCH "<<tgt<<" "<<HN[hh]<<" table="<<hres<<" lib="<<Q.size()<<" src="<<src<<"\n"; exit(3); }
                    }
                    if(!fail) return;
                    ++s.fails; const double r=(double)hres/opt;
                    auto mk=[&](){ Witness w; w.target=tgt; w.heuristic=HN[hh]; w.source="exhaustive D(n_max="+std::to_string(tgt=="Q1"?nq1:nprof)+",K="+std::to_string(K)+") "+src;
                        for(int i=0;i<N;++i){ w.ell.push_back(L*ell[i]); w.u.push_back(L*u[i]); } w.m=ms; w.eps=eps; w.peps=peps; w.h=h; w.opt=opt; w.heur=hres;
                        w.opt_set=toSet(optmask); w.heur_set=toSet(hmask); return w; };
                    if(!s.haveMin){ s.haveMin=true; s.wmin=mk(); }
                    if(!s.haveMax || r>s.maxratio+1e-12){ s.haveMax=true; s.maxratio=std::max(s.maxratio,r); s.wmax=mk(); }
                };
                std::ostringstream srcbase; srcbase<<"N="<<N<<" idx=";
                for(int i=0;i<N;++i) srcbase<<(i?",":"")<<idx[i];
                // ================= Q1 =================
                if(N<=nq1) for(int m=1;m<=N;++m){
                    const long long base=Tl[m], W=Tq(0,m)-base;
                    // best mask per cardinality
                    std::vector<long long> bestT(nd+1,std::numeric_limits<long long>::max()); std::vector<int> bestM(nd+1,-1);
                    for(int mask=0;mask<S;++mask){ int k=__builtin_popcount(mask); long long t=Tq(mask,m); if(t<bestT[k]){ bestT[k]=t; bestM[k]=mask; } }
                    // ell_(m) for SCREEN
                    std::vector<long long> es=ell; std::sort(es.begin(),es.end(),std::greater<long long>()); const long long lm=es[m-1];
                    for(long long beta=0;beta<W;++beta){
                        const long long B=base+beta; ++caseCounter;
                        int opt=-1,optmask=0; for(int k=0;k<=nd;++k) if(bestT[k]<=B){ opt=k; optmask=bestM[k]; break; }
                        if(opt<1){ std::cerr<<"Q1 OPT<1 unexpected\n"; return 2; }
                        int ku=0; while(Tq(pu[ku],m)>B) ++ku; int kd=0; while(Tq(pd[kd],m)>B) ++kd;
                        // SCREEN: nondegenerate with u_i > ell_(m) + beta/m  <=>  m u_i > m ell_(m) + beta
                        int sm=0; for(int b=0;b<nd;++b){ int i=ND[b]; if((long long)m*u[i] > (long long)m*lm+beta) sm|=1<<b; }
                        if(Tq(sm,m)>B){ std::cerr<<"SCREEN infeasible?!\n"; return 2; }
                        // GREEDY (q=1): max violation reduction, ties u desc, index asc
                        int g=0; while(Tq(g,m)>B){
                            long long bestgain=-1; int bb=-1; const long long cur=std::max(0LL,Tq(g,m)-B);
                            for(int b=0;b<nd;++b){ if(g>>b&1) continue; const long long gain=cur-std::max(0LL,Tq(g|(1<<b),m)-B);
                                if(gain>bestgain || (gain==bestgain && (u[ND[b]]>u[ND[bb]] || (u[ND[b]]==u[ND[bb]] && ND[b]<ND[bb])))){ bestgain=gain; bb=b; } }
                            g|=1<<bb; }
                        const std::vector<int> ms={m}; const std::vector<i64> eps={(i64)(beta*(L/m))};
                        const bool lib = (caseCounter%97==0);
                        std::string src=srcbase.str()+" m="+std::to_string(m)+" beta="+std::to_string(beta);
                        if(lib){ // exact OPT cross-check with the library brute force and (h<=2) staircase
                            Instance I=I0; I.m=ms; I.eps={(Real)eps[0]}; auto bf=brute_force(I); ++optchecks;
                            if((int)bf.Q.size()!=opt){ std::cerr<<"OPT table mismatch\n"; return 3; }
                            if(h<=2){ auto c=minimum_chain_partition(I); while(c.size()<2) c.push_back({}); if((int)staircase_tree_finite(I,c).Q.size()!=opt){ std::cerr<<"staircase mismatch\n"; return 3; } }
                            if((int)one_tail_exact_sweep(I).Q.size()!=opt){ std::cerr<<"[v0.4] one-tail sweep mismatch\n"; return 3; }   // any h
                            ++sweepchecks;
                            if((int)one_tail_exact_descent(I).Q.size()!=opt){ std::cerr<<"[v0.5] one-tail descent mismatch\n"; return 3; }   // any h
                            ++descentchecks;
                        }
                        record("Q1",0,ku,opt,optmask,pu[ku],ms,eps,0,src,lib);
                        record("Q1",1,kd,opt,optmask,pd[kd],ms,eps,0,src,lib);
                        record("Q1",2,std::min(ku,kd),opt,optmask,(ku<=kd?pu[ku]:pd[kd]),ms,eps,0,src,lib);
                        record("Q1",3,__builtin_popcount(sm),opt,optmask,sm,ms,eps,0,src,lib);
                        record("Q1",4,__builtin_popcount(g),opt,optmask,g,ms,eps,0,src,lib);
                    }
                }
                // ================= PROF (common eps) =================
                if(N<=nprof){
                    // need(mask) = max_m (T-Tl)/m as a fraction; feasible(mask, c/m') <=> m'(T-Tl) <= m c for all m
                    auto feas=[&](int mask,long long c,long long mp){ for(int m=1;m<=N;++m) if(mp*(Tq(mask,m)-Tl[m]) > (long long)m*c) return false; return true; };
                    // candidate eps = c/m' below max_m W_m(empty); dedupe by value
                    std::vector<std::pair<long long,long long>> E;   // (c, m') reduced
                    for(long long mp=1;mp<=N;++mp) for(long long c=0;c<=mp*K;++c){
                        if(feas(0,c,mp)) continue;                        // empty set feasible: trivial
                        long long gg=std::gcd(c,mp); if(gg==0) gg=1; long long cc=c/gg, mm=mp/gg; if(mm!=mp) continue;   // keep reduced only
                        E.push_back({cc,mm});
                    }
                    long long minell=*std::min_element(ell.begin(),ell.end());
                    for(auto [c,mp]: E){
                        ++caseCounter;
                        int opt=-1,optmask=0; for(int k=1;k<=nd && opt<0;++k) for(int mask=0;mask<S;++mask) if(__builtin_popcount(mask)==k && feas(mask,c,mp)){ opt=k; optmask=mask; break; }
                        if(opt<1){ std::cerr<<"PROF OPT<1 unexpected\n"; return 2; }
                        int ku=0; while(!feas(pu[ku],c,mp)) ++ku; int kd=0; while(!feas(pd[kd],c,mp)) ++kd;
                        int sm=0; for(int b=0;b<nd;++b){ int i=ND[b]; if(mp*u[i] > mp*minell + c) sm|=1<<b; }
                        if(!feas(sm,c,mp)){ std::cerr<<"PROF SCREEN infeasible?!\n"; return 2; }
                        // GREEDY-HINGE (eager == lazy): scaled units, bench b_i = L ell_i + c L/m'
                        const long long es_=c*(L/mp);
                        std::vector<long long> bs(N); for(int i=0;i<N;++i) bs[i]=L*ell[i]+es_;
                        std::vector<long long> grid=bs; std::sort(grid.begin(),grid.end()); grid.erase(std::unique(grid.begin(),grid.end()),grid.end());
                        auto H=[&](const std::vector<long long>& x,long long t){ long long s=0; for(long long v:x) if(v>t) s+=v-t; return s; };
                        std::vector<long long> Lu(N),Ll(N); for(int i=0;i<N;++i){ Lu[i]=L*u[i]; Ll[i]=L*ell[i]; }
                        std::vector<long long> rem(grid.size()); for(size_t k=0;k<grid.size();++k) rem[k]=std::max(0LL,H(Lu,grid[k])-H(bs,grid[k]));
                        auto lev=[&](int i,long long t){ return std::max(0LL,Lu[i]-t)-std::max(0LL,Ll[i]-t); };
                        int g=0; auto done=[&]{ for(long long r:rem) if(r>0) return false; return true; };
                        while(!done()){
                            long long bestgain=-1; int bb=-1;
                            for(int b=0;b<nd;++b){ if(g>>b&1) continue; const int i=ND[b]; long long gain=0; for(size_t k=0;k<grid.size();++k){ long long l=lev(i,grid[k]); if(l>0) gain+=std::min(rem[k],l); }
                                if(gain>bestgain || (gain==bestgain && (Lu[i]>Lu[ND[bb]] || (Lu[i]==Lu[ND[bb]] && i<ND[bb])))){ bestgain=gain; bb=b; } }
                            if(bb<0||bestgain<=0){ std::cerr<<"greedy-hinge stuck\n"; return 2; }
                            g|=1<<bb; const int i=ND[bb]; for(size_t k=0;k<grid.size();++k) rem[k]=std::max(0LL,rem[k]-lev(i,grid[k]));
                        }
                        if(!feas(g,c,mp)){ std::cerr<<"greedy-hinge result infeasible?!\n"; return 2; }
                        const bool lib=(caseCounter%97==0);
                        std::string src=srcbase.str()+" eps="+std::to_string(c)+"/"+std::to_string(mp);
                        if(lib){ auto bf=brute_force_profile(I0.ell,I0.u,(Real)es_); ++optchecks; if((int)bf.Q.size()!=opt){ std::cerr<<"PROF OPT table mismatch\n"; return 3; } }
                        record("PROF",0,ku,opt,optmask,pu[ku],{},{},es_,src,lib);
                        record("PROF",1,kd,opt,optmask,pd[kd],{},{},es_,src,lib);
                        record("PROF",2,std::min(ku,kd),opt,optmask,(ku<=kd?pu[ku]:pd[kd]),{},{},es_,src,lib);
                        record("PROF",3,__builtin_popcount(sm),opt,optmask,sm,{},{},es_,src,lib);
                        record("PROF",4,__builtin_popcount(g),opt,optmask,g,{},{},es_,src,lib);
                    }
                }
            }
            // next multiset (nondecreasing idx)
            int p=N-1; while(p>=0 && idx[p]==Tn-1) --p; if(p<0) break;
            ++idx[p]; for(int j=p+1;j<N;++j) idx[j]=idx[p];
        }
        std::cerr<<"N="<<N<<" done, instances so far="<<instances<<"\n";
    }
    // ---- report + witnesses
    std::ofstream rep(outdir+"/exhaustive_summary.csv");
    rep<<"target,heuristic,hclass,cases,failures,fail_rate,max_ratio,min_witness_N,min_witness_ratio,maxratio_witness_N,lib_checks\n";
    for(auto& [k,s]: st){
        std::string t=k.substr(0,k.find('|')); std::string rest=k.substr(k.find('|')+1); std::string hh=rest.substr(0,rest.find('|')); std::string hc=rest.substr(rest.find('|')+1);
        rep<<t<<","<<hh<<","<<hc<<","<<s.cases<<","<<s.fails<<","<<std::setprecision(4)<<(s.cases? (double)s.fails/s.cases:0)<<","<<std::setprecision(6)<<s.maxratio<<","
           <<(s.haveMin? (int)s.wmin.ell.size():0)<<","<<(s.haveMin? (double)s.wmin.heur/s.wmin.opt:0)<<","<<(s.haveMax? (int)s.wmax.ell.size():0)<<","<<s.libchecks<<"\n";
        if(s.haveMin) write_witness(outdir+"/exh_"+t+"_"+hh+"_"+hc+"_minN.wit",s.wmin);
        if(s.haveMax) write_witness(outdir+"/exh_"+t+"_"+hh+"_"+hc+"_maxratio.wit",s.wmax);
    }
    std::cout<<"EXHAUSTIVE DONE: instances="<<instances<<" cases="<<caseCounter<<" opt_crosschecks="<<optchecks<<" one_tail_sweep_crosschecks="<<sweepchecks<<" one_tail_descent_crosschecks="<<descentchecks<<" library_mismatches="<<libmismatch<<"\n";
    return 0;
}
