#pragma once
// [v0.3] Explicit counterexample witnesses (audit F1): a plain-text format that the searches write and the
// G5 gate re-verifies with the library heuristics and an independent exact solver.
//
//   # cvar-acquisition witness v1
//   target Q1 | QF | PROF          (QF = finite, any number of levels)
//   heuristic TOP-u | TOP-d | BEST2 | GREEDY | SCREEN
//   source <free text: search type, budget, seed, restart, evaluation index>
//   N <n>
//   ell <n integers>
//   u <n integers>
//   levels <q> <m_1> <eps_1> ... <m_q> <eps_q>     (finite targets; integer eps in the same fixed-point units)
//   peps <eps>                                      (PROF)
//   h <minimum chain cover>
//   opt <|Q*|>
//   heur <|Q_H|>
//   opt_set <indices>
//   heur_set <indices>
#include "profile_fast.hpp"
#include <fstream>
#include <sstream>

namespace cvar {

struct Witness {
    std::string target, heuristic, source;
    std::vector<i64> ell, u;
    std::vector<int> m; std::vector<i64> eps;
    i64 peps=0; int h=0; int opt=-1, heur=-1;
    std::vector<int> opt_set, heur_set;
    Instance finite_instance() const {
        Instance I; for(i64 v:ell) I.ell.push_back((Real)v); for(i64 v:u) I.u.push_back((Real)v);
        I.m=m; for(i64 e:eps) I.eps.push_back((Real)e); return I;
    }
    std::vector<Real> ellR() const { return std::vector<Real>(ell.begin(),ell.end()); }
    std::vector<Real> uR() const { return std::vector<Real>(u.begin(),u.end()); }
};

inline void write_witness(const std::string& path,const Witness& w){
    std::ofstream o(path);
    if(!o) throw std::runtime_error("cannot write witness "+path);
    o<<"# cvar-acquisition witness v1\n";
    o<<"target "<<w.target<<"\nheuristic "<<w.heuristic<<"\nsource "<<w.source<<"\nN "<<w.ell.size()<<"\nell";
    for(i64 v:w.ell) o<<" "<<v;
    o<<"\nu";
    for(i64 v:w.u) o<<" "<<v;
    o<<"\n";
    if(w.target=="PROF") o<<"peps "<<w.peps<<"\n";
    else { o<<"levels "<<w.m.size(); for(size_t j=0;j<w.m.size();++j) o<<" "<<w.m[j]<<" "<<w.eps[j]; o<<"\n"; }
    o<<"h "<<w.h<<"\nopt "<<w.opt<<"\nheur "<<w.heur<<"\nopt_set";
    for(int i:w.opt_set) o<<" "<<i;
    o<<"\nheur_set";
    for(int i:w.heur_set) o<<" "<<i;
    o<<"\n";
}

inline Witness read_witness(const std::string& path){
    std::ifstream f(path); if(!f) throw std::runtime_error("cannot read witness "+path);
    Witness w; std::string line; int N=-1;
    while(std::getline(f,line)){
        if(line.empty()||line[0]=='#') continue;
        std::istringstream ss(line); std::string key; ss>>key;
        if(key=="target") ss>>w.target;
        else if(key=="heuristic") ss>>w.heuristic;
        else if(key=="source"){ std::getline(ss,w.source); if(!w.source.empty()&&w.source[0]==' ') w.source.erase(0,1); }
        else if(key=="N") ss>>N;
        else if(key=="ell"){ i64 v; while(ss>>v) w.ell.push_back(v); }
        else if(key=="u"){ i64 v; while(ss>>v) w.u.push_back(v); }
        else if(key=="levels"){ int q; ss>>q; for(int j=0;j<q;++j){ int m; i64 e; ss>>m>>e; w.m.push_back(m); w.eps.push_back(e);} }
        else if(key=="peps") ss>>w.peps;
        else if(key=="h") ss>>w.h;
        else if(key=="opt") ss>>w.opt;
        else if(key=="heur") ss>>w.heur;
        else if(key=="opt_set"){ int i; while(ss>>i) w.opt_set.push_back(i); }
        else if(key=="heur_set"){ int i; while(ss>>i) w.heur_set.push_back(i); }
    }
    if(N<0 || (int)w.ell.size()!=N || (int)w.u.size()!=N) throw std::runtime_error("malformed witness "+path);
    return w;
}

// Library heuristic by name (exactly the functions used in the pilot).
inline std::vector<int> run_heuristic_finite(const std::string& h,const Instance& I){
    if(h=="TOP-u") return top_u(I);
    if(h=="TOP-d") return top_d(I);
    if(h=="BEST2") return best2(I);
    if(h=="GREEDY") return greedy_tail(I);
    if(h=="SCREEN") return screen_eps(I);
    throw std::runtime_error("unknown heuristic "+h);
}
inline std::vector<int> run_heuristic_profile(const std::string& h,const std::vector<Real>& ell,const std::vector<Real>& u,Real eps){
    if(h=="TOP-u") return top_u_profile(ell,u,eps);
    if(h=="TOP-d") return top_d_profile(ell,u,eps);
    if(h=="BEST2") return best2_profile(ell,u,eps);
    if(h=="GREEDY") return greedy_hinge_profile(ell,u,eps);
    if(h=="SCREEN") return screen_profile(ell,u,eps);
    throw std::runtime_error("unknown heuristic "+h);
}

} // namespace cvar
