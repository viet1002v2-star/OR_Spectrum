// [v0.5] Driver for the computational section of the paper (main_math_theory_full.tex).
//
//   paper_tables validate <out.csv> <trials>
//       Table "exactness": every exact algorithm against exhaustive enumeration of all 2^N query sets.
//   paper_tables scale <out.csv> <N,N,...> <instances> <reps> <warmup>
//       Table "scaling": exact pipeline at N up to 10^6 on instances whose two chains are both non-empty.
//   paper_tables general <out.csv> <N,N,...> <instances> <reps> <warmup>
//       Table "one level", panel (b): one level on general intervals (no structure), descent vs binary search.
//
// No algorithm is re-implemented here: every call goes to the library code exercised by the gates.
//   one level, general intervals : one_tail_exact_descent        (Proposition one level, O(N log N));
//                                  one_tail_exact_sweep (O(N log^2 N)) is run as a reference
//   finite q                     : staircase_tree_finite         (Algorithm 1 + count/sum tree, grouped batch
//                                                                  descent of Lemma batched)
//   complete profile             : staircase_profile_hull_grid   (Algorithm 1 + range-affine upper-hull tree,
//                                                                  bridge search of Lemma A.1, rule by rule)
//   chains                       : sign of g(s) = P(s+w) - P(s)  (Theorem two chains)
//   intervals                    : exact envelope pipeline, model A by binary search (Proposition interval cost),
//                                  checked against the generator's closed form
// All data are integers in fixed-point units (|value| < 2^30), so every comparison is exact.
#include "profile_fast.hpp"
#include "factor_gen.hpp"
#include "envelope.hpp"
#include <chrono>
#include <fstream>
#include <iostream>
#include <iomanip>
#include <sstream>
#include <thread>
#include <memory>
using namespace cvar;
using clk = std::chrono::steady_clock;

static double ms_between(clk::time_point a, clk::time_point b){ return std::chrono::duration<double,std::milli>(b-a).count(); }
static std::vector<long long> parse_list(const std::string& s){ std::vector<long long> v; std::stringstream ss(s); std::string t; while(std::getline(ss,t,',')) v.push_back(atoll(t.c_str())); return v; }
static long long env_ll(const char* k,long long d){ const char* v=getenv(k); return v? atoll(v) : d; }
static double env_d(const char* k,double d){ const char* v=getenv(k); return v? atof(v) : d; }
static double median(std::vector<double> v){ std::sort(v.begin(),v.end()); const size_t n=v.size(); return n%2? v[n/2] : 0.5*(v[n/2-1]+v[n/2]); }
[[noreturn]] static void fail(const std::string& msg){ std::cerr<<"PAPER_TABLES FAILURE: "<<msg<<"\n"; std::exit(3); }

// ------------------------------------------------------------------------------------------------ validate
struct VStat { long long inst=0, mism=0, both=0; int nmin=1<<30, nmax=0, hmax=0; long long checks=0; };
static void note(VStat& s,int N){ ++s.inst; s.nmin=std::min(s.nmin,N); s.nmax=std::max(s.nmax,N); }

static int validate(const std::string& out,int trials){
    std::ofstream csv(out);
    csv<<"problem,trial,N,q,h,n1,n2,opt,alg,match\n";
    std::mt19937_64 rng(20261018ULL);
    std::uniform_real_distribution<double> U01(0.0,1.05);
    VStat F, PR, G, LE; long long chainChecks=0, chainFail=0, envChecks=0, envFail=0, sweepMism=0;
    const double omegas[4]={0.1,0.3,0.6,1.0};
    const i64 scales[4]={4,10,30,200};
    const double valleys[7]={0.1,0.25,0.5,0.75,0.9,-1.0,2.0};   // -1 / 2: valley outside the support (h = 1)
    for(int t=0;t<trials;++t){
        // ---------------- factor instance (equal-width windows, exact convex max-affine loss)
        GenParams Gp; Gp.dist=Dist(rng()%4); Gp.win=(rng()%2)? Window::Offset : Window::Binned;
        Gp.omega=omegas[rng()%4]; Gp.pieces=2+(int)(rng()%5); Gp.asym=(rng()%2)? 1.0 : 3.0; Gp.slope_unit=10;
        Gp.plateau=0; Gp.S=scales[rng()%4]; Gp.valley_q=valleys[rng()%7];
        const int N=4+(int)(rng()%13);                                                   // N = 4..16
        FactorInstance FI=make_factor_instance(rng,N,Gp);
        {   // intervals by the envelope pipeline (Proposition interval cost (a)), checked against the closed form
            const Envelope Ep=envelope_of(FI.P.a,FI.P.b); const Endpoints X=endpoints_binary_search(Ep,FI.s,FI.w);
            ++envChecks;
            if(X.scale!=1 || std::vector<Real>(X.ell.begin(),X.ell.end())!=FI.ell || std::vector<Real>(X.u.begin(),X.u.end())!=FI.u) ++envFail;
        }
        const auto& ell=FI.ell; const auto& u=FI.u;
        const auto chains=FI.sign_split;                                                  // read off the sign of g
        const int n1=chains[0].size(), n2=chains[1].size();
        { Instance I0{ell,u,{},{}}; for(const auto& c: chains){ ++chainChecks; if(!chain_is_valid(I0,c)) ++chainFail; } }
        // finite q: q in {1,2,3} distinct tail sizes, independent tolerances eps_j = floor(rho_j W_mj(empty))
        {
            const int q=1+(int)(rng()%3);
            std::vector<int> ms; while((int)ms.size()<q){ int m=1+(int)(rng()%N); if(std::find(ms.begin(),ms.end(),m)==ms.end()) ms.push_back(m); }
            std::sort(ms.begin(),ms.end());
            Instance I{ell,u,ms,{}}; for(int m: ms) I.eps.push_back(eps_of_rho(ell,u,m,U01(rng)));
            const Solution st=staircase_tree_finite(I,chains);
            const Solution bf=brute_force(I);
            const bool ok = st.feasible && finite_feasible(I,st.Q) && st.Q.size()==bf.Q.size();
            note(F,N); if(n1>0&&n2>0) ++F.both; if(!ok) ++F.mism;
            csv<<"finite_q,"<<t<<","<<N<<","<<q<<",,"<<n1<<","<<n2<<","<<bf.Q.size()<<","<<st.Q.size()<<","<<ok<<"\n";
        }
        // complete profile: one common tolerance eps = floor(rho * mean width)
        {
            const Real eps=profile_eps_of_rho(ell,u,U01(rng));
            const Solution sp=staircase_profile_hull(ell,u,eps,chains);
            const Solution bp=brute_force_profile(ell,u,eps);
            const bool ok = sp.feasible && profile_feasible(ell,u,sp.Q,eps) && sp.Q.size()==bp.Q.size();
            note(PR,N); if(n1>0&&n2>0) ++PR.both; if(!ok) ++PR.mism;
            csv<<"profile,"<<t<<","<<N<<",N,,"<<n1<<","<<n2<<","<<bp.Q.size()<<","<<sp.Q.size()<<","<<ok<<"\n";
        }
        // ---------------- general intervals (no structure, arbitrary dominance width): one level
        {
            const int Ng=4+(int)(rng()%13);
            std::vector<Real> l(Ng), uu(Ng);
            for(int i=0;i<Ng;++i){ l[i]=(Real)(rng()%25); const int d=(rng()%6==0)? 0 : 1+(int)(rng()%12); uu[i]=l[i]+d; }
            const int m=1+(int)(rng()%Ng);
            Instance I{l,uu,{m},{eps_of_rho(l,uu,m,U01(rng))}};
            const Solution de=one_tail_exact_descent(I);
            const Solution sw=one_tail_exact_sweep(I);
            const Solution bf=brute_force(I);
            const int h=minimum_chain_partition(I).size();
            const bool ok = de.feasible && finite_feasible(I,de.Q) && de.Q.size()==bf.Q.size();
            if(!(sw.feasible && sw.Q==de.Q)) ++sweepMism;
            note(G,Ng); G.hmax=std::max(G.hmax,h); if(!ok) ++G.mism;
            csv<<"one_level_general,"<<t<<","<<Ng<<",1,"<<h<<",,,"<<bf.Q.size()<<","<<de.Q.size()<<","<<ok<<"\n";
            // Theorem lower-endpoint adversary: realized width never exceeds the lower-endpoint width
            for(int rep=0;rep<5;++rep){
                std::vector<int> Q; for(int i=0;i<Ng;++i) if(rng()%2) Q.push_back(i);
                std::vector<Real> Lc=l, Uc=uu;
                for(int i: Q){ const i64 lo=(i64)l[i], hi=(i64)uu[i]; const Real y=(Real)(lo+(i64)(rng()%(uint64_t)(hi-lo+1))); Lc[i]=y; Uc[i]=y; }
                const auto z=z_of_Q(I,Q);
                for(int mm=1;mm<=Ng;++mm){
                    ++LE.checks;
                    if(tail_sum(Uc,mm)-tail_sum(Lc,mm) > tail_sum(z,mm)-tail_sum(l,mm)) ++LE.mism;
                }
            }
        }
    }
    std::cout<<"VALIDATE finite_q          instances="<<F.inst<<" N="<<F.nmin<<".."<<F.nmax<<" both_chains_nonempty="<<F.both<<" mismatches="<<F.mism<<"\n";
    std::cout<<"VALIDATE complete_profile  instances="<<PR.inst<<" N="<<PR.nmin<<".."<<PR.nmax<<" both_chains_nonempty="<<PR.both<<" mismatches="<<PR.mism<<"\n";
    std::cout<<"VALIDATE one_level_general instances="<<G.inst<<" N="<<G.nmin<<".."<<G.nmax<<" max_dominance_width="<<G.hmax<<" mismatches="<<G.mism<<"\n";
    std::cout<<"VALIDATE lower_endpoint    checks="<<LE.checks<<" violations="<<LE.mism<<"\n";
    std::cout<<"VALIDATE sign_split_chains checks="<<chainChecks<<" invalid="<<chainFail<<"\n";
    std::cout<<"VALIDATE envelope_pipeline checks="<<envChecks<<" mismatches="<<envFail<<"\n";
    std::cout<<"VALIDATE one_level_sweep_reference instances="<<G.inst<<" mismatches="<<sweepMism<<"\n";
    return (F.mism||PR.mism||G.mism||LE.mism||chainFail||envFail||sweepMism)? 3 : 0;
}

// ------------------------------------------------------------------------------------------------ scale
static void write_meta(const std::string& out,int reps,int warmup){   // machine description next to the CSV
    std::ofstream m(out+".meta.txt");
    std::string cpu="unknown"; { std::ifstream f("/proc/cpuinfo"); std::string line; while(std::getline(f,line)) if(line.rfind("model name",0)==0){ cpu=line.substr(line.find(':')+2); break; } }
    m<<"cpu: "<<cpu<<"\ncompiler: "<<__VERSION__<<"\nhardware_threads: "<<std::thread::hardware_concurrency()
     <<"\nsingle-threaded; times are medians over "<<reps<<" repetitions after "<<warmup<<" warm-up run(s), per instance\n";
}
template<class Fn> static double timed_median(int warmup,int reps,Fn f){
    for(int w=0;w<warmup;++w) f();
    std::vector<double> t; for(int r=0;r<reps;++r){ auto a=clk::now(); f(); auto b=clk::now(); t.push_back(ms_between(a,b)); }
    return median(t);
}

static int scale(const std::string& out,const std::vector<long long>& Ns,int inst,int reps,int warmup){
    std::ofstream csv(out);
    csv<<"N,inst,S,pieces,asym,valley_q,M,n1,n2,E_ms,split_ms,q1_m,q1_k,q1_x,q1_y,q1_descent_ms,q1_sweep_ms,q1_stair_ms,q1_calls,q3_k,q3_x,q3_y,q3_calls,q3_ms,prof_k,prof_x,prof_y,prof_calls,prof_grid_ms,prof_ms,q1_thresholds,q1_cutoffs\n";
    write_meta(out,reps,warmup);
    struct Row { long long N; double E, split, de, sw, st1, q3, pg, pr; long long M,n1,n2,k1,c1,k3,c3,kp,cp,x1,y1,x3,y3,xp,yp; };
    std::vector<Row> rows;
    for(long long N: Ns){
        for(int k=0;k<inst;++k){
            GenParams G; G.dist=Dist::Normal; G.win=Window::Offset; G.omega=0.1; G.plateau=0; G.S=1000000; G.slope_unit=10;
            G.pieces=(int)env_ll("PIECES",4); G.asym=env_d("ASYM",1.0); G.valley_q=env_d("VALLEYQ",0.5);   // default: symmetric loss
            std::mt19937_64 rng(0xC0FFEEULL*1000003ULL + 7919ULL*(unsigned long long)N + 104729ULL*(unsigned long long)k);
            FactorInstance FI=sample_factor_windows(rng,(int)N,G);
            // interval construction E: exact envelope pipeline (model A, binary search, O(N log p))
            const Envelope Ep=envelope_of(FI.P.a,FI.P.b);
            Endpoints X;
            const double E=timed_median(warmup,reps,[&]{ X=endpoints_binary_search(Ep,FI.s,FI.w); });
            if(X.scale!=1) fail("unexpected fractional minimum in the generator loss");
            FI.ell.assign(X.ell.begin(),X.ell.end()); FI.u.assign(X.u.begin(),X.u.end());
            { FactorInstance C=FI; compute_endpoints(C); if(C.ell!=FI.ell || C.u!=FI.u) fail("envelope pipeline != generator endpoints"); }
            // chains from the sign of g (sort by start, one pass)
            const double split=timed_median(warmup,reps,[&]{ compute_sign_split(FI); });
            const auto chains=FI.sign_split;
            const auto& ell=FI.ell; const auto& u=FI.u;
            { Instance I0{ell,u,{},{}}; for(const auto& c: chains) if(!chain_is_valid(I0,c)) fail("sign split is not a chain"); }
            // targets: one level m=N/20; three levels m in {N/20, N/10, N/4}; profile with a common tolerance
            Instance I1{ell,u,{tail_size_exact(N,50)},{}}; I1.eps.push_back(eps_of_rho(ell,u,I1.m[0],0.25));
            Instance I3{ell,u,{tail_size_exact(N,50),tail_size_exact(N,100),tail_size_exact(N,250)},{}};
            for(int m: I3.m) I3.eps.push_back(eps_of_rho(ell,u,m,0.25));
            const Real pe=profile_eps_of_rho(ell,u,0.25);
            Solution s1,s1s,s1b,s3,sp; std::vector<std::pair<int,int>> tr1,tr3,trp;
            const double tde=timed_median(warmup,reps,[&]{ s1=one_tail_exact_descent(I1); });
            const double tsw=timed_median(warmup,reps,[&]{ s1s=one_tail_exact_sweep(I1); });
            const double tst=timed_median(warmup,reps,[&]{ tr1.clear(); s1b=staircase_tree_finite(I1,chains,&tr1); });
            const double t3 =timed_median(warmup,reps,[&]{ tr3.clear(); s3=staircase_tree_finite(I3,chains,&tr3); });
            std::unique_ptr<ProfileGrid> PG;
            const double tg =timed_median(warmup,reps,[&]{ PG=std::make_unique<ProfileGrid>(ell,u,pe); });
            const double tp =timed_median(warmup,reps,[&]{ trp.clear(); sp=staircase_profile_hull_grid(*PG,chains,&trp); });
            // certificates (untimed)
            if(!finite_feasible(I1,s1.Q) || !finite_feasible(I1,s1b.Q) || s1.Q.size()!=s1b.Q.size() || s1s.Q!=s1.Q) fail("one level: descent, sweep and staircase disagree or uncertified");
            auto split_xy=[&](const std::vector<int>& Q,long long& xx,long long& yy){
                std::vector<char> in(N,0);
                for(int i: Q) in[i]=1;
                xx=0; yy=0;
                for(int i: chains[0]) xx+=in[i];
                for(int i: chains[1]) yy+=in[i];
                if(xx+yy!=(long long)Q.size()) fail("query set not inside the chains");
            };
            long long x1,y1,x3,y3,xp,yp; split_xy(s1b.Q,x1,y1); split_xy(s3.Q,x3,y3); split_xy(sp.Q,xp,yp);
            if(!finite_feasible(I3,s3.Q)) fail("q=3 staircase output uncertified");
            if(!profile_feasible(ell,u,sp.Q,pe)) fail("profile staircase output uncertified");
            // [v0.5] untimed: number of thresholds and of thresholds at which the cutoff search runs (0 < k(t) < inf)
            std::vector<long long> kv; one_tail_exact_descent(I1,&kv);
            long long cut=0; for(long long kt: kv) if(kt>0) ++cut;
            Row r{N,E,split,tde,tsw,tst,t3,tg,tp,(long long)PG->X.size(),(long long)chains[0].size(),(long long)chains[1].size(),
                  (long long)s1.Q.size(),(long long)tr1.size(),(long long)s3.Q.size(),(long long)tr3.size(),(long long)sp.Q.size(),(long long)trp.size(),
                  x1,y1,x3,y3,xp,yp};
            rows.push_back(r);
            csv<<N<<","<<k<<","<<G.S<<","<<G.pieces<<","<<G.asym<<","<<G.valley_q<<","<<r.M<<","<<r.n1<<","<<r.n2<<","<<std::setprecision(6)<<E<<","<<split<<","<<I1.m[0]<<","
               <<r.k1<<","<<x1<<","<<y1<<","<<tde<<","<<tsw<<","<<tst<<","<<r.c1<<","
               <<r.k3<<","<<x3<<","<<y3<<","<<r.c3<<","<<t3<<","<<r.kp<<","<<xp<<","<<yp<<","<<r.cp<<","<<tg<<","<<tp<<","
               <<kv.size()<<","<<cut<<"\n";
            csv.flush();
            std::cerr<<"scale N="<<N<<" inst="<<k<<" done\n";
        }
    }
    // per-N summary: medians across instances (times in seconds), LaTeX-ready
    std::cout<<"% N & n1 & n2 & q1:|Q|(x,y) & descent(s) & stair(s) & q3:|Q|(x,y) & calls & time(s) & prof:|Q|(x,y) & calls & time(s) & E(s)\n";
    for(long long N: Ns){
        std::vector<Row> R; for(const auto& r: rows) if(r.N==N) R.push_back(r);
        auto med=[&](auto get){ std::vector<double> v; for(const auto& r: R) v.push_back((double)get(r)); return median(v); };
        std::cout<<std::fixed<<std::setprecision(3)
                 <<N<<" & "<<med([](const Row& r){return r.n1;})<<" & "<<med([](const Row& r){return r.n2;})
                 <<" & "<<med([](const Row& r){return r.k1;})<<" ("<<med([](const Row& r){return r.x1;})<<","<<med([](const Row& r){return r.y1;})<<")"
                 <<" & "<<med([](const Row& r){return r.de/1000;})<<" & "<<med([](const Row& r){return r.st1/1000;})
                 <<" & "<<med([](const Row& r){return r.k3;})<<" ("<<med([](const Row& r){return r.x3;})<<","<<med([](const Row& r){return r.y3;})<<")"
                 <<" & "<<med([](const Row& r){return r.c3;})<<" & "<<med([](const Row& r){return r.q3/1000;})
                 <<" & "<<med([](const Row& r){return r.kp;})<<" ("<<med([](const Row& r){return r.xp;})<<","<<med([](const Row& r){return r.yp;})<<")"
                 <<" & "<<med([](const Row& r){return r.cp;})<<" & "<<med([](const Row& r){return (r.pg+r.pr)/1000;})
                 <<" & "<<med([](const Row& r){return (r.E+r.split)/1000;})<<" \\\\\n";
    }
    return 0;
}

// ------------------------------------------------------------------------------------------------ general
// [v0.5] One level on general integer intervals, where no structure is available (the dominance width grows with N):
// lower endpoints uniform in {0,...,2^29-1}; widths 0 with probability 1/10 and otherwise uniform in {1,...,2^28};
// m = N/20 and eps = floor(rho W_m(empty)) with rho = RHO (default 0.25).  Times the descent algorithm and its
// binary-search variant; both outputs must coincide and be certified.  Sums stay below 2^50 for N <= 10^6.
static int general(const std::string& out,const std::vector<long long>& Ns,int inst,int reps,int warmup){
    std::ofstream csv(out);
    csv<<"N,inst,rho,h,nondeg,m,eps,k,thresholds,cutoffs,descent_ms,sweep_ms\n";
    write_meta(out,reps,warmup);
    const double rho=env_d("RHO",0.25);
    for(long long N: Ns){
        for(int k=0;k<inst;++k){
            std::mt19937_64 rng(0xBADC0DEULL*1000003ULL + 7919ULL*(unsigned long long)N + 104729ULL*(unsigned long long)k);
            Instance I; I.ell.resize(N); I.u.resize(N); long long nondeg=0;
            for(long long i=0;i<N;++i){
                const long long l=(long long)(rng()%(1ULL<<29));
                const long long d=(rng()%10==0)? 0 : 1+(long long)(rng()%(1ULL<<28));
                I.ell[i]=(Real)l; I.u[i]=(Real)(l+d); nondeg+=(d>0);
            }
            const int m=tail_size_exact(N,50); I.m={m}; I.eps={eps_of_rho(I.ell,I.u,m,rho)};
            Solution sd, ss;
            const double tde=timed_median(warmup,reps,[&]{ sd=one_tail_exact_descent(I); });
            const double tsw=timed_median(warmup,reps,[&]{ ss=one_tail_exact_sweep(I); });
            if(!sd.feasible || !finite_feasible(I,sd.Q) || ss.Q!=sd.Q) fail("general: descent and binary-search variant disagree or are uncertified");
            std::vector<long long> kv; one_tail_exact_descent(I,&kv);                    // untimed
            long long cut=0; for(long long kt: kv) if(kt>0) ++cut;
            const long long h=(long long)minimum_chain_partition(I).size();
            csv<<N<<","<<k<<","<<rho<<","<<h<<","<<nondeg<<","<<m<<","<<(long long)I.eps[0]<<","<<sd.Q.size()<<","<<kv.size()<<","<<cut<<","
               <<std::setprecision(6)<<tde<<","<<tsw<<"\n";
            csv.flush();
            std::cerr<<"general N="<<N<<" inst="<<k<<" h="<<h<<" |Q|="<<sd.Q.size()<<" cutoffs="<<cut<<"/"<<kv.size()
                     <<" descent="<<tde<<"ms variant="<<tsw<<"ms\n";
        }
    }
    return 0;
}

int main(int argc,char** argv){
    try{
        if(argc>=4 && std::string(argv[1])=="validate") return validate(argv[2],atoi(argv[3]));
        if(argc>=7 && std::string(argv[1])=="scale") return scale(argv[2],parse_list(argv[3]),atoi(argv[4]),atoi(argv[5]),atoi(argv[6]));
        if(argc>=7 && std::string(argv[1])=="general") return general(argv[2],parse_list(argv[3]),atoi(argv[4]),atoi(argv[5]),atoi(argv[6]));
        std::cerr<<"usage: paper_tables validate <out.csv> <trials>\n"
                   "       paper_tables scale <out.csv> <N,N,...> <instances> <reps> <warmup>\n"
                   "       paper_tables general <out.csv> <N,N,...> <instances> <reps> <warmup>\n";
        return 1;
    }catch(const std::exception& e){ std::cerr<<"PAPER_TABLES EXCEPTION: "<<e.what()<<"\n"; return 4; }
}
