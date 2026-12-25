// search.cpp: the search of box.py in exact 128-bit integers, with the arithmetic of the Lean checker (Search.lean, Tie.lean): the intervals of revealed
// weights are normalised in ties too, the interval of the sum of squares is halved at its middle, and means are formed in the order of the checker (last weight outside).
// The zones Zi=sign,j,W; the zone test is exact integer arithmetic. PAIR=0 leaves out the pair rule, which the Lean checker does not have.
// usage: search TABLE TREE key=value ...   (called by box.py; TABLE is written by it, TREE is read back by tree.py)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <string>
#include <map>
#include <set>
#include <algorithm>
#include <chrono>
#include <numeric>
using namespace std;
typedef long long ll; typedef __int128 LL; typedef unsigned __int128 UL;
const ll S=1LL<<40, VS=1<<16;
ll P[2],Q[2],T,L1,S1n,S1d,G,I0,NZ,H,TM,jr; vector<ll> h; vector<vector<int>> W;
ll TB=2000,MAXN=1000000,TBR=20000,YB=8,TR=3; int KM=5,GEN=1,KT=8,TLEV=1,REL=0,THREE=0,FIVE=0; ll five=0; double PROG=10000;
chrono::steady_clock::time_point t00;
string out; 
void put(ll x){ out+=to_string(x); out+=' '; }
void pc(char c){ out+=c; out+=' '; }
ll isq(LL n){ if(n<=0) return 0; ll r=(ll)sqrtl((long double)n); while((LL)r*r>n) r--; while((LL)(r+1)*(r+1)<=n) r++; return r; }
int blen(UL v){ int b=0; while(v){b++; v>>=1;} return b; }
struct Rec{ ll m; int e; bool none; };           // the number m*2^e
Rec rec(ll t,bool up){ LL n=(LL)S*S; LL v=up? (n+t-1)/t : n/t; int e=max(0,blen(v)-16); ll m=(ll)(v>>e); if(up&&(((LL)m)<<e)!=v) m++; return {m,e,false}; }
struct Par{ int j; Rec r2,r1; };
ll rval(const Rec&r){ return r.none?0:(ll)((LL)r.m<<r.e); }
string s128(LL v){ if(v==0) return "0"; string s; while(v){ s+=char('0'+(int)(v%10)); v/=10;} reverse(s.begin(),s.end()); return s; }
double CAPR=.25; int FAR=1,PAIR=0;
inline int look(const int*row,const Par&p,LL x){  // x = offset, scale 2^80
  if(x>=0){ int sh=120-p.r2.e; LL i=(x*(p.r2.m*G))>>sh; if(i<=NZ-1-I0) return row[I0+(ll)i];
    // beyond the last column: Cantelli with pq <= 1/4 at z = floor(offset/norm): Pr >= 1-1/(4z^2+1)
    ll z=i/G>4096?4096:(ll)(i/G); ll d=4*z*z+1; int v=(int)(VS-(VS+d-1)/d); return FAR&&v>row[NZ-1]?v:row[NZ-1]; }
  if(p.r1.none) return 0;
  int sh=120-p.r1.e; LL y=(-x)*(p.r1.m*G); LL d=-((-y)>>sh); return d<=I0? row[I0-(ll)d]:0;
}
inline ll mixi(ll u,ll v){ return u<=v? (u*Q[0]+v*P[0])>>40 : (u*Q[1]+v*P[1])>>40; }
Par leafpar(ll T1,ll T2,ll c){
  LL c2=min((LL)c*c,(LL)T2*S); Par p; 
  if(c2==0) p.j=H-1; else { int lo=0,hi=H-1; UL R=(UL)T1*S*S; while(lo<hi){ int m=(lo+hi+1)/2; if((UL)c2*(UL)((LL)S+(LL)h[m]*h[m])<=R) lo=m; else hi=m-1; } p.j=lo; }
  LL a=(LL)T2*S; ll th=isq(a); th+=(LL)th*th<a; ll tl=isq((LL)T1*S);
  p.r2=rec(max(th,1LL),false); if(tl) p.r1=rec(tl,true); else p.r1={0,0,true}; return p;
}
struct Wt{ int s; ll lo,hi; };
// ---- zones (, Section 2, Zone lemma). Family Zi=sign,j,W. J = the first j head weights of that sign, H = sum of their sizes, everything else is rest.
// r_A = least offset/H of pattern A on the box (exact: a ratio, extremal at a corner), th = min over winning patterns, la = -min over a chosen set of losing patterns (a prefix in
// the order of r_A), s = |rest|^2/H^2. The list is in the zone if hand() holds for some prefix.
struct Zone{ int sg,j,W; }; vector<Zone> ZS; int zpre=0,TF=1;   // TF=1: a reveal is written r v v2; TF=2: a zone leaf also as t z i
 ll zl[8]={0},zg[8][33];
// All numbers are integers over E=2^30, rounded against us; every quantity is bounded for ALL p of the box at once: b=p/q >= b1 (at P1) and <= b2, pq <= pq at P2 (p<=1/2), b(1-b) <= b1(1-b1) (b>=1/2),
// th and la both worst at the same end (P2 for sign +, P1 for sign -), w <= sum P2^c Q1^(j-c), w' >= sum P1^c Q2^(j-c). Then (Z): K = m^2/(m^2+s b(1-b)) - C rho u > 0 and K^2 > D^2 rho.
const LL E=(LL)1<<30; LL fd(LL a,LL b){ return a/b; } LL cd(LL a,LL b){ return (a+b-1)/b; }   // a>=0, b>0
bool hand(LL th,LL la,LL s,LL w,LL w1){ if(th<=0||la<=-th) return false; LL p1=P[0]>>10,p2=(P[1]+1023)>>10,q1=E-p1,q2=E-p2; LL b1=fd(p1*E,q1),b2=cd(p2*E,q2); if(2*b1<E||b2>E) { if(b2>E) b2=E; if(2*b1<E&&p1*3<E-3) return false; }
  LL m=fd(b1*th,E)-la; if(m<=0) return false; LL bb=2*b1<E?E/4:cd(b1*(E-b1),E),C=E+cd(bb,2),Dd=cd(b2*(E+b2),2*E),rho=cd(w*E,w1),pq=cd(p2*q2,E); if(2*p2>E) pq=E/4;
  LL ps=cd(pq*s,E),th2=fd(th*th,E); if(ps+th2<=0) return false; LL u=cd(ps*E,ps+th2),V=cd(rho*u,E); if(2*V>E) return false; LL m2=fd(m*m,E),sb=cd(s*bb,E); if(m2<=0) return false;
  LL K=fd(m2*E,m2+sb)-cd(C*V,E); return K>0&&K*K>cd(Dd*Dd,E)*rho; }
int inzone(const vector<Wt>&w,ll T2){ for(size_t z=0;z<ZS.size();z++){ const Zone&Z=ZS[z]; int J[8],nj=0; bool isJ[16]={0}; for(int i=0;i<(int)w.size()&&nj<Z.j;i++) if((w[i].s?1:-1)==Z.sg){ J[nj++]=i; isJ[i]=true; } if(nj<Z.j) continue;
    LL Hl=0,o=(LL)T2*S; for(int i=0;i<(int)w.size();i++){ if(isJ[i]) Hl+=w[i].lo; else o+=(LL)w[i].hi*w[i].hi; } if(o>=Hl*Hl) continue; LL s=cd(o,(Hl*Hl)>>30);   // scale 2^80 / 2^50
    int n=1<<Z.j; LL th=(LL)1<<60; vector<pair<LL,int>> L; LL pw=Z.sg>0?(P[1]+1023)>>10:P[0]>>10;
    for(int A=0;A<n;A++){ LL in=0,ou=0; for(int t=0;t<Z.j;t++){ const Wt&x=w[J[t]]; bool B=A>>t&1; LL v=(B==(Z.sg>0))?x.lo:x.hi; (B?in:ou)+=v; } LL r=Z.sg>0?fd(in*E,in+ou)-pw:pw-cd(in*E,in+ou); int c=__builtin_popcount(A); bool win=Z.sg>0?c>=Z.W:c<=Z.W; if(win) th=min(th,r); else L.push_back({-r,A}); }
    sort(L.begin(),L.end()); LL p1=P[0]>>10,p2=(P[1]+1023)>>10,q1=E-p1,q2=E-p2; auto wt=[&](int c,bool up){ LL x=E; for(int i=0;i<Z.j;i++) x=up?cd(x*(i<c?p2:q1),E):fd(x*(i<c?p1:q2),E); return x; };
    LL W_=0,G_=0; for(int A=0;A<n;A++){ int c=__builtin_popcount(A); if(Z.sg>0?c>=Z.W:c<=Z.W) W_+=wt(c,true); }
    for(size_t i=0;i<L.size();i++){ G_+=wt(__builtin_popcount(L[i].second),false); if(i+1<L.size()&&L[i+1].first==L[i].first) continue; if(hand(th,L[i].first,s,W_,G_)){ zg[z][i+1]++; zpre=i+1; return z+1; } } } return 0; }
struct Res{ ll m; int si; Par p; };   // si=-9: not closed
const int NO=-9;
ll foldo(const ll*f,const vector<int>&ord,int si){ static ll g[1024]; int k=ord.size(),n=1<<k; for(int x=0;x<n;x++){ int m=0; for(int i=0;i<k;i++) if(x>>i&1) m|=1<<ord[i]; g[x]=f[m]; }
  for(int i=0,c=n;i<k;i++){ c/=2; if(ord[i]==si) for(int m=0;m<c;m++) g[m]=g[2*m+1]; else for(int m=0;m<c;m++) g[m]=mixi(g[2*m],g[2*m+1]); } return g[0]; }
// ---- second-order leaf (SM=1). For a row W and a constant C let h be the lower convex envelope of W(z)+C z^2: then W(z+d) >= [h_i+s_i(z-z_i)-C z^2] + (s_i-2Cz) d - C d^2 for all d,
// with s_i a slope of h at the grid point z_i nearest to z. Summed over the outcomes the linear terms nearly cancel (they are pq times differences of conditional means) and the squares give C p q sum d_j^2.
// PROTOTYPE in doubles; the bias is taken at both ends of the box with a margin.
int SM=0,SMK=2; ll smn=0,smlook=0; vector<double> CS={.3,.6,1.2,2.5,5,10,20,40,80}; struct Env{ vector<float> h,s; bool ok=false; }; vector<vector<Env>> EN; const double ZE=8; int NE=0;
void env(int j,int ci){ Env&e=EN[j][ci]; double C=CS[ci]; int M=(int)(ZE*G),n=2*M+1; NE=M; vector<double> f(n); for(int i=0;i<n;i++){ double z=(double)(i-M)/G; int a=i-M-1+(int)I0; double v=a<0?0:a>=NZ?W[j][NZ-1]:W[j][a]; v/=VS; if(z>1.5){ double y=z-1./G; v=max(v,1-1/(4*y*y+1)); } f[i]=v+C*z*z-C/(4.*G*G); }
  vector<int> st; for(int i=0;i<n;i++){ while(st.size()>1){ int a=st[st.size()-2],b=st.back(); if((f[b]-f[a])*(i-a)>=(f[i]-f[a])*(b-a)) st.pop_back(); else break; } st.push_back(i); }
  e.h.resize(n); e.s.resize(n); vector<double> h(n); for(size_t t=0;t+1<st.size();t++) for(int i=st[t];i<=st[t+1];i++) h[i]=f[st[t]]+(f[st[t+1]]-f[st[t]])*(i-st[t])/(st[t+1]-st[t]);
  for(int i=0;i<n;i++){ double l=i?h[i]-h[i-1]:-1e9,r=i+1<n?h[i+1]-h[i]:1e9; double sl=i==0?r:i==n-1?l:(l+r)/2; e.h[i]=h[i]; e.s[i]=sl*G; } e.ok=true; }
double smooth(const vector<Wt>&w,ll T1,ll T2,int row,double need){ int k=w.size(); if(T1<=0||T1<T2/8) return 0; if(EN.empty()) EN.assign(H,vector<Env>(CS.size())); double u1=1/sqrt((double)T2/S),u2=1/sqrt((double)T1/S),uc=(u1+u2)/2,du=(u2-u1)/2; double y[12],d[12],a_[12]; double qs=0; for(int i=0;i<k;i++){ double lo=(double)w[i].lo/S,hi=(double)w[i].hi/S,sg=w[i].s?1:-1; a_[i]=sg*(lo+hi)/2; y[i]=a_[i]*uc; d[i]=(hi-lo)/2*u2; double t=d[i]+fabs(a_[i])*du; qs+=t*t; }
  if(qs>4) return 0; double best=0; int n=1<<k; static double A[1024],D[1024]; int c0=-1; double prev=-1;
  for(int ci=0;ci<(int)CS.size();ci++){ double C=CS[ci]; if(.24*C*qs>.25) break; Env&e=EN[row][ci]; if(!e.ok) env(row,ci); double val=1; for(int en=0;en<2;en++){ double p=(double)P[en]/S,q=1-p; double Y=0; for(int i=0;i<k;i++) Y+=y[i];
      for(int x=0;x<n;x++){ double z=-p*Y; for(int i=0;i<k;i++) if(x>>i&1) z+=y[i]; int i=(int)lrint(z*G)+NE; if(i<0){ A[x]=0; D[x]=0; continue; } if(i>2*NE){ A[x]=1-1/(4*ZE*ZE); D[x]=0; continue; } double zi=(double)(i-NE)/G; A[x]=e.h[i]+e.s[i]*(z-zi)-C*z*z; D[x]=e.s[i]-2*C*z; }
      double pr[1024]; pr[0]=1; double tot=0,lin=0,tau=0; double ej[12]={0}; for(int i=0;i<k;i++) for(int x=0;x<1<<i;x++){ pr[x|1<<i]=pr[x]*p; pr[x]*=q; } for(int x=0;x<n;x++){ tot+=pr[x]*A[x]; double g=pr[x]*D[x]; for(int i=0;i<k;i++) ej[i]+=g*((x>>i&1)-p); }
      for(int i=0;i<k;i++){ lin+=fabs(ej[i])*d[i]; tau+=ej[i]*a_[i]; } lin+=fabs(tau)*du; val=min(val,tot-lin-C*p*q*qs); }
    val-=1e-4; best=max(best,val); if(best>need) break; if(val<prev&&prev>0) break; prev=val; } return best; }
Res good(const vector<Wt>&w,ll T1,ll T2,ll c){
  int k=w.size(); Par p=leafpar(T1,T2,c); const int*row=W[p.j].data(); static ll f[1024],g[1024]; int n=1<<k;
  // bit i of the index belongs to w[i]; the last weight is the outermost mean
  for(int x=0;x<n;x++){ ll A=0,Sg=0; for(int i=0;i<k;i++){ bool b=x>>i&1; ll v=b? (w[i].s?w[i].lo:-w[i].hi):(w[i].s?w[i].hi:-w[i].lo); if(b) A+=v; Sg+=v; }
    ll u=look(row,p,(LL)A*S-(LL)P[0]*Sg); f[x]=min(u,(ll)look(row,p,(LL)A*S-(LL)P[1]*Sg)); }
  auto fo=[&](int si){ memcpy(g,f,n*sizeof(ll)); int c=n; for(int i=0;i<k;i++){ c/=2; if(i==si) for(int m=0;m<c;m++) g[m]=g[2*m+1]; else for(int m=0;m<c;m++) g[m]=mixi(g[2*m],g[2*m+1]); } return g[0]; };
  ll m=fo(-1); if(m>T) return {m,0,p};
  // relative leaf (REL=1): w_F(p) is the mean over the head bits of the indicator that the pattern of J wins, so fold(f - indicator) > 0 gives c > w_F(p) for every p of the box; the slope of the target cancels
  if(REL) for(size_t z=0;z<ZS.size();z++){ const Zone&Z=ZS[z]; int J=0,nj=0; for(int i=0;i<k&&nj<Z.j;i++) if((w[i].s?1:-1)==Z.sg){ J|=1<<i; nj++; } if(nj<Z.j) continue; for(int x=0;x<n;x++){ int c1=__builtin_popcount(x&J); g[x]=f[x]-((Z.sg>0?c1>=Z.W:c1<=Z.W)?VS:0); }
    int c1=n; for(int i=0;i<k;i++){ c1/=2; for(int q=0;q<c1;q++) g[q]=mixi(g[2*q],g[2*q+1]); } if(g[0]>0) return {T+g[0],-10-(int)z,p}; m=max(m,T+g[0]); }
  if(PAIR&&k==2&&w[0].s!=w[1].s){ LL X=0; for(auto&a:w) X+=(LL)(a.s?Q[1]:P[0])*a.lo; if(((LL)(ll)((LL)P[0]*Q[1]>>40)*look(row,p,X)+(LL)P[0]*W[0][I0])>>40>T) return {m,-1,p}; }
  // three rule (THREE=1, p <= 1/3): head a, b, c > 0: the outcomes with one success give together at least 2 p q^2 W(0,0)
  if(THREE&&k==3&&w[0].s&&w[1].s&&w[2].s){ ll p1=P[0],q2=Q[1]; ll ppp=(ll)((((LL)p1*p1)>>40)*p1>>40),ppq=(ll)((((LL)p1*p1)>>40)*q2>>40),pqq=(ll)((((LL)p1*q2)>>40)*q2>>40);
    LL v=(LL)ppp*f[7]+(LL)ppq*(f[3]+f[5]+f[6])+(LL)2*pqq*W[0][I0]; if((ll)(v>>40)>T) return {(ll)(v>>40),-2,p}; }
  // rule of five (FIVE=1): among five positive weights (p <= 2/5), or five negative ones (p >= 2/5), at least three pairs have offset >= 0, whatever the rest is
  if(FIVE&&k>=5) for(int sg:{1,0}){ if(sg?P[1]>(ll)((LL)2*S/5)+1:P[0]<(ll)((LL)2*S/5)) continue; int J=0,n5=0; for(int i=0;i<k&&n5<5;i++) if(w[i].s==sg){ J|=1<<i; n5++; } if(n5<5) continue; memcpy(g,f,n*sizeof(ll)); for(int x=0;x<n;x++) if(__builtin_popcount(x&J)==2) g[x]=0; int c=n; for(int i=0;i<k;i++){ c/=2; for(int m=0;m<c;m++) g[m]=mixi(g[2*m],g[2*m+1]); }
      LL z=((LL)P[0]*P[0])>>40; for(int e=0;e<3;e++) z=(z*Q[1])>>40; ll v=g[0]+(ll)((3*z*W[0][I0])>>40); if(v>T){ five++; return {v,-3,p}; } m=max(m,v); }
  if(SM&&k>=SMK){ double v=smooth(w,T1,T2,p.j,(double)(T+1)/VS); ll u=(ll)(v*VS); if(u>T){ return {u,-4,p}; } m=max(m,u); }
  if(L1>0) for(int i=0;i<k;i++) if(w[i].s&&fo(i)>=VS-L1) return {m,i+1,p};
  return {m,NO,p};
}
// ---- ties
struct Fr{ ll n,d; Fr(ll a=0,ll b=1){ ll g=std::gcd(a<0?-a:a,b<0?-b:b); if(!g) g=1; if(b<0) g=-g; n=a/g; d=b/g; } bool z()const{return n==0;} };
Fr operator*(Fr a,Fr b){return Fr(a.n*b.n,a.d*b.d);} Fr operator/(Fr a,Fr b){return Fr(a.n*b.d,a.d*b.n);} Fr operator-(Fr a,Fr b){return Fr(a.n*b.d-b.n*a.d,a.d*b.d);}
Fr EXP(0); typedef vector<Fr> VF; typedef vector<VF> MF;
LL fdiv(LL a,LL b){ LL q=a/b; return q-(a%b!=0&&(a<0)); } LL cdiv(LL a,LL b){ return -fdiv(-a,b); }
struct Prob{ int k,d,k0,dr=0,od=0; vector<int> sg,st,ord; MF u;   // dr: how many of the d variables (the last ones) are revealed weights; ord: bits from the innermost mean out; u: the variables in the od outer ones
  MF g; VF sig; vector<ll> v0; vector<ll> cl[2],ch[2];
  void init(){ for(int e=0;e<2;e++){ cl[e].clear(); ch[e].clear(); for(auto&gi:g) for(int j=0;j<d;j++){ LL n=(LL)gi[j].n*sig[j].d*S-(LL)P[e]*sig[j].n*gi[j].d,D=(LL)gi[j].d*sig[j].d; cl[e].push_back((ll)fdiv(n,D)); ch[e].push_back((ll)cdiv(n,D)); } } } };
struct Bx{ vector<ll> lo,hi; ll T1,T2,w; };
struct TV{ vector<ll> v; vector<pair<ll,ll>> xr; Par p; };
void tvalues(const Prob&K,const Bx&B,TV&o){
  ll w=min(B.w,isq((LL)B.T2*S)+1); o.p=leafpar(B.T1,B.T2,w); const int*row=W[o.p.j].data(); o.v=K.v0; o.xr.resize(K.st.size());
  for(size_t i=0;i<K.st.size();i++){ ll L=0,U=0; for(int e=0;e<2;e++){ LL a=0,b=0; for(int j=0;j<K.d;j++){ LL c=K.cl[e][i*K.d+j],C=K.ch[e][i*K.d+j],x[4]={c*B.lo[j],c*B.hi[j],C*B.lo[j],C*B.hi[j]}; a+=*min_element(x,x+4); b+=*max_element(x,x+4);} 
      ll a_=(ll)(a>>40),b_=(ll)(-((-b)>>40)); if(e==0){L=a_;U=b_;} else {L=min(L,a_);U=max(U,b_);} }
    o.xr[i]={L,U}; o.v[K.st[i]]=look(row,o.p,(LL)L*S); }
}
ll tgood(const Prob&K,const vector<ll>&v,int&why){ ll a=foldo(v.data(),K.ord,-1); why=NO; if(a>T){ why=0; return a; }
  if(L1>0) for(int i=0;i<K.k0;i++) if(K.sg[i]>0&&foldo(v.data(),K.ord,i)>=VS-L1){ why=i+1; return a; }
  return a; }
int express(const MF&R,MF&co,vector<int>&piv){ piv.clear(); int n=R.size(),m=R[0].size(); MF A(m,VF(n)); for(int j=0;j<m;j++) for(int i=0;i<n;i++) A[j][i]=R[i][j]; int r=0;
  for(int c=0;c<n&&r<m;c++){ int s=r; while(s<m&&A[s][c].z()) s++; if(s==m) continue; swap(A[s],A[r]); Fr f=A[r][c]; for(auto&x:A[r]) x=x/f;
    for(int o=0;o<m;o++) if(o!=r&&!A[o][c].z()){ Fr g=A[o][c]; for(int i=0;i<n;i++) A[o][i]=A[o][i]-g*A[r][i]; } piv.push_back(c); r++; }
  co.assign(n,VF(r)); for(int i=0;i<n;i++) for(int b=0;b<r;b++) co[i][b]=A[b][i]; return r; }
bool relax(const Prob&K,const vector<int>&idx,const vector<ll>&v,Prob&R,bool root){ int n=idx.size(); if(n<2) return false; bool s0=true; for(auto&x:K.sig) s0&=x.z();
  // the new variables are forms in the old ones, without p: so sigma has to be expressed as well
  MF B,c; vector<int> piv; if(!s0) B.push_back(K.sig); for(int i:idx) B.push_back(K.g[i]);
  int r=express(B,c,piv); if(r>=n||r>7||r==0||(!root&&(r>=K.d||r>TR))) return false;
  R.k=K.k; R.d=r; R.k0=K.k0; R.dr=0; R.od=K.d; R.sg=K.sg; R.ord=K.ord; R.st.clear(); R.v0=v; for(int i:idx){ R.st.push_back(K.st[i]); R.v0[K.st[i]]=0; }
  // u as the checker reads it: first the signed weights, then the variables of the outer problem
  R.u.clear(); for(int b:piv){ VF x; for(int i=0;i<K.dr;i++) x.push_back(Fr(K.sg[K.k-K.dr+i])*B[b][K.d-K.dr+i]); for(int i=0;i<K.d-K.dr;i++) x.push_back(B[b][i]); R.u.push_back(x); }
  if(s0){ R.sig=VF(r); R.g=c; } else { R.sig=c[0]; R.g=MF(c.begin()+1,c.end()); } R.init(); return true; }
Prob treveal(const Prob&K,int s){ Prob R; int h=1<<K.k; R.k=K.k+1; R.d=K.d+1; R.dr=K.dr+1; R.od=K.od; R.ord=K.ord; R.ord.insert(R.ord.begin()+K.dr,K.k); R.k0=K.k0; R.sg=K.sg; R.sg.push_back(s); for(int e=0;e<2;e++) for(size_t i=0;i<K.st.size();i++){ R.st.push_back(K.st[i]|(e?h:0)); VF g=K.g[i]; g.push_back(Fr(e?s:0)-EXP*Fr(s)); R.g.push_back(g); }
  R.sig=K.sig; R.sig.push_back(EXP.z()?Fr(s):Fr(0)); R.v0=K.v0; R.v0.insert(R.v0.end(),K.v0.begin(),K.v0.end()); R.init(); return R; }
string NODE; int DBG=0,HT=0; double HTS=.004,HTK=.05; struct Budget{}; struct Stop{}; struct OpenEnd{}; double TMAX=0; double secs(); ll bud; struct { ll tries=0,ok=0,tnodes=0,tleaves=0,tlook=0,fail=0,maxok=0,maxk=0; double tt=0; } ts;
void putpar(const Par&p){ put(p.j); out+=s128((LL)p.r2.m<<p.r2.e)+" "; out+=(p.r1.none?string("0"):s128((LL)p.r1.m<<p.r1.e))+" "; }
bool allreal(const Prob&K,int lev); void putprob(const vector<int>&idx,const Prob&K,const Prob&R);
ll nestok=0,nesttry=0; map<string,ll> nshapes; string shape(const Prob&R){ string s; for(int x:R.sg) s+=x>0?'+':'-'; return s+"/"+to_string(R.st.size())+"/d"+to_string(R.d); }
bool tsolve(const Prob&K,Bx B,int lev){
  ts.tnodes++; bud-=1+(ll)K.st.size()*K.d/32; if(bud<0) throw Budget(); if(TMAX>0&&(ts.tnodes&63)==0&&secs()>TMAX) throw Stop(); int d=K.d;
  { ll x=S; for(int j=d-K.dr;j<d;j++) B.hi[j]=x=min(x,B.hi[j]); ll y=0; for(int j=d-1;j>=d-K.dr;j--) B.lo[j]=y=max(y,B.lo[j]); B.w=min(B.w,x); for(int j=d-K.dr;j<d;j++) if(B.lo[j]>B.hi[j]){ pc('E'); return true; } }
  LL a2=(LL)B.T2*S; ll th=isq(a2); th+=(LL)th*th<a2; ll tl=isq((LL)B.T1*S); B.w=min(B.w,th);
  TV o; int why; tvalues(K,B,o); ll a=tgood(K,o.v,why); if(why!=NO){ ts.tleaves++; ts.tlook+=K.st.size(); pc('L'); put(why); putpar(o.p); return true; }
  { ll wd=0; for(int j=0;j<d;j++) wd=max(wd,B.hi[j]-B.lo[j]); if(B.T1==0&&lev<TLEV&&wd<S/10){ vector<int> idx; for(size_t i=0;i<K.st.size();i++) if(o.xr[i].first<S>>20&&o.xr[i].second>-(S>>20)) idx.push_back(i); Prob R; if(relax(K,idx,o.v,R,false)){
      nesttry++; ll full=bud,b0=min(bud,TB); bud=b0; size_t pos=out.size(); putprob(idx,K,R); bool ok=false; try{ ok=allreal(R,lev+1); }catch(Budget&){ } bud=full-(b0-max(bud,0LL)); if(ok){ nestok++; nshapes[shape(R)]++; return true; } out.resize(pos); } } }
  Bx M=B; for(int j=0;j<d;j++) M.lo[j]=M.hi[j]=(B.lo[j]+B.hi[j])>>1; ll Tm=(B.T1+B.T2)/2; M.T1=M.T2=Tm; tvalues(K,M,o); tgood(K,o.v,why); bool pt=why!=NO;
  int best=-1; double gb=-1; ll mn=S/8192;
  for(int j=0;j<=d;j++){ ll wj=j<d?B.hi[j]-B.lo[j]:th-tl; if(wj<mn||(j==d&&(Tm<=B.T1||Tm>=B.T2))) continue; Bx C=B; if(j<d) C.lo[j]=C.hi[j]=M.lo[j]; else C.T1=C.T2=Tm;
    tvalues(K,C,o); int ok; ll aa=tgood(K,o.v,ok); double g=(double)(aa-a)/VS+(ok!=NO?.05:0)+.02*min(1.0,(double)wj/S); if(g>gb){gb=g;best=j;} }
  if((!pt||best<0)&&K.k<KT&&d<9){ ll w=B.w,w2=w-w/4; pc('R'); put(w); put(w2);
    for(int s:{1,-1}){ ll Tb=B.T2-(ll)((LL)w2*w2>>40); if(Tb<0){ pc('E'); continue; } ll Ta=max(0LL,B.T1-(ll)((LL)w*w>>40)-1); Bx C=B; C.lo.push_back(w2); C.hi.push_back(w); C.T1=Ta; C.T2=Tb; C.w=w; if(!tsolve(treveal(K,s),C,lev)) return false; }
    if(w2<(th>>10)) return false; Bx C=B; C.w=w2; return tsolve(K,C,lev); }
  if(best<0) return false; pc('H'); put(best);
  for(int hh=0;hh<2;hh++){ Bx C=B; if(best<d) (hh?C.lo:C.hi)[best]=M.lo[best]; else (hh?C.T1:C.T2)=Tm; if(!tsolve(K,C,lev)) return false; }
  return true; }
bool allreal(const Prob&K,int lev){ vector<ll> u=K.v0; for(int m:K.st) u[m]=W[0][I0]; int why; tgood(K,u,why); if(why==NO) return false; ll Y=YB*S; Bx B{vector<ll>(K.d,-Y),vector<ll>(K.d,Y),S,S,S}; if(!tsolve(K,B,lev)) return false;
  for(int b=0;b<K.d;b++) for(int s:{-1,1}){ Bx C{vector<ll>(K.d,-S),vector<ll>(K.d,S),0,S/(YB*YB),S/YB}; C.lo[b]=C.hi[b]=s*S; if(!tsolve(K,C,lev)) return false; } return true; }
void putprob(const vector<int>&,const Prob&,const Prob&R){ pc('T'); put(R.k); put(R.d); for(int x:R.sg) put(x); put(R.st.size()); for(int x:R.st) put(x); for(auto&g:R.g) for(auto&x:g){ put(x.n); put(x.d);} for(auto&x:R.sig){ put(x.n); put(x.d);} put(R.od); for(auto&g:R.u) for(auto&x:g){ put(x.n); put(x.d);} for(ll x:R.v0) put(x); }
double secs(){ return chrono::duration<double>(chrono::steady_clock::now()-t00).count(); }
map<string,ll> shapes; ll tieTryNodes=0;
bool roottie(const vector<Wt>&w,ll T1,ll T2,ll c){ int k=w.size(); Prob K; K.k=K.d=K.k0=K.dr=k; for(int i=0;i<k;i++) K.ord.push_back(i); for(auto&x:w) K.sg.push_back(x.s?1:-1); for(int m=0;m<1<<k;m++){ K.st.push_back(m); VF g; for(int i=0;i<k;i++) g.push_back(Fr(m>>i&1?K.sg[i]:0)-EXP*Fr(K.sg[i])); K.g.push_back(g);} for(int x:K.sg) K.sig.push_back(EXP.z()?Fr(x):Fr(0)); K.v0.assign(1<<k,0); K.init();
  Bx B; for(auto&x:w){ B.lo.push_back(x.lo); B.hi.push_back(x.hi);} B.T1=T1;B.T2=T2;B.w=c; TV o; tvalues(K,B,o); ll wd=0; for(int j=0;j<k;j++) wd=max(wd,B.hi[j]-B.lo[j]); ll nat=2*wd+4*(isq((LL)T2*S)+1); int last=-1;
  for(int q=0;q<4;q++){ ll kap=q==0?S>>20:q==1?nat:q==2?max(nat,S/32):max(nat,S/10); vector<int> idx; for(size_t i=0;i<K.st.size();i++) if(o.xr[i].first<kap&&o.xr[i].second>-kap) idx.push_back(i); if((int)idx.size()==last) continue; last=idx.size(); Prob R; bool rx=relax(K,idx,o.v,R,true); if(DBG){ vector<ll> u=o.v; for(int i:idx) u[K.st[i]]=W[0][I0]; int y; ll a0=tgood(K,u,y),lo_=0; { for(int i:idx) u[K.st[i]]=0; lo_=tgood(K,u,y);} printf("try %s w=",rx?shape(R).c_str():"norelax"); for(auto&x:w) printf("%c%.5f:%.5f ",x.s?'+':'-',(double)x.lo/S,(double)x.hi/S); printf(" th %.6f ambiguous %zu base %.5f with W00 %.5f T %.5f\n",sqrt((double)T2/S),idx.size(),(double)lo_/VS,(double)a0/VS,(double)T/VS); } if(!rx) continue;
    ts.tries++; bud=TBR; size_t pos=out.size(); putprob(idx,K,R);
    bool ok=false; ll t0=ts.tnodes; double c0=secs(); try{ ok=allreal(R,1);}catch(Budget&){} ts.tt+=secs()-c0; if(DBG) printf("   -> %s, nodes %lld\n",ok?"ok":bud<0?"budget":"open",ts.tnodes-t0); if(ok){ ts.ok++; ts.maxok=max(ts.maxok,ts.tnodes-t0); shapes[shape(R)]++; return true; } ts.fail++; tieTryNodes+=ts.tnodes-t0; out.resize(pos); }
  return false; }
struct { ll tie=0,nodes=0,leaves=0,open=0,triple=0,empty=0,rev=0,pair=0,star=0,look=0; int kmax=0; } st;
double done=0; ll three=0; vector<string> opens; ll wst[8]; int MAXO=1000000000;
void stat(const char*w){ printf("%s nodes %lld leaves %lld open %lld ties %lld triple %lld empty %lld rev %lld star %lld pair %lld kmax %d look %lld | tie tries %lld ok %lld tnodes %lld (failed %lld, largest ok %lld, %.1fs) | done %.6f %.1fs\n",w,st.nodes,st.leaves,st.open,st.tie,st.triple,st.empty,st.rev,st.star,st.pair,st.kmax,st.look,ts.tries,ts.ok,ts.tnodes,tieTryNodes,ts.maxok,ts.tt,done,secs()); fflush(stdout); }
string show(const vector<Wt>&w,ll T1,ll T2,ll c,ll m){ char b[200]; string s; for(auto&x:w){ snprintf(b,200,"%c[%.6f,%.6f] ",x.s?'+':'-',(double)x.lo/S,(double)x.hi/S); s+=b;} snprintf(b,200,"tau2 [%.6f,%.6f] c %.6f value %.5f target %.5f",(double)T1/S,(double)T2/S,(double)c/S,(double)m/VS,(double)T/VS); return s+b; }
ll prof[12][4]={0},reln=0; double SPL=0,KC=1; double RR=0,SHR=0; ll tick=0; ll ATN=0; double TQ=1,tlast=0,MW=1./1024;
// RACE=bit mask of head sizes: when a weight is revealed and the head reaches such a size, every policy (RR,SHR) solves the node and the cheapest tree is kept (free for the checker)
int RACE=0; ll LIM=1LL<<62; struct Over{}; struct Snap{ decltype(st) s; decltype(ts) t; double done; ll prof_[12][4],zl_[8],reln_,five_,smn_,smlook_; string out; map<string,ll> sh,ns; size_t op; };
ll pwin[12][16]={0}; int POLN=99; struct Pol{ double rr,shr,cap; }; vector<Pol> POL={{.05,0,.15},{.4,0,.15},{.05,.1,.15}};
void solve(vector<Wt> w,ll T1,ll T2,ll c,double vol,double fa=1e30);
void race(const vector<Wt>&w,ll T1,ll T2,ll c,double vol){ int k=w.size(); if(!(RACE>>k&1)){ solve(w,T1,T2,c,vol); return; }
  size_t p0=out.size(); auto cst=[&](){ return st.look+ts.tlook; }; auto s0=st; auto t0=ts; double d0=done; ll pr0[12][4],zl0[8],r0=reln,f0=five,m0=smn,l0=smlook; memcpy(pr0,prof,sizeof prof); memcpy(zl0,zl,sizeof zl); auto sh0=shapes,ns0=nshapes; size_t op0=opens.size(); double RR0=RR,SH0=SHR,CA0=CAPR; ll L0=LIM,base=cst(),best=1LL<<61; Snap B; bool have=false;
  auto back=[&](){ st=s0; ts=t0; done=d0; memcpy(prof,pr0,sizeof prof); memcpy(zl,zl0,sizeof zl); reln=r0; five=f0; smn=m0; smlook=l0; shapes=sh0; nshapes=ns0; out.resize(p0); opens.resize(op0); };
  int pi=-1,pb=-1; for(auto&P_:POL){ if(++pi>=POLN) break; RR=P_.rr; SHR=P_.shr; CAPR=P_.cap; LIM=min(L0,have?base+best-1:L0); bool ok=true; try{ solve(w,T1,T2,c,vol); }catch(Over&){ ok=false; }catch(OpenEnd&){ ok=false; } if(ok&&st.open==s0.open&&cst()-base<best){ best=cst()-base; have=true; pb=pi; B.s=st; B.t=ts; B.done=done; memcpy(B.prof_,prof,sizeof prof); memcpy(B.zl_,zl,sizeof zl); B.reln_=reln; B.five_=five; B.smn_=smn; B.smlook_=smlook; B.out=out.substr(p0); B.sh=shapes; B.ns=nshapes; } back(); if(have&&best<=(1LL<<k)) break; }
  RR=RR0; SHR=SH0; CAPR=CA0; LIM=L0; if(!have){ if(L0<(1LL<<62)) throw Over(); solve(w,T1,T2,c,vol); return; }
  pwin[k][pb]++; st=B.s; ts=B.t; done=B.done; memcpy(prof,B.prof_,sizeof prof); memcpy(zl,B.zl_,sizeof zl); reln=B.reln_; five=B.five_; smn=B.smn_; smlook=B.smlook_; out+=B.out; shapes=B.sh; nshapes=B.ns; }
void solve(vector<Wt> w,ll T1,ll T2,ll c,double vol,double fa){   // fa: size of the node of the last failed tie try above; try again only below TQ*fa
  ++st.nodes; if(st.look+ts.tlook>LIM) throw Over(); if(st.nodes>MAXN||(TMAX>0&&(++tick&63)==0&&secs()>TMAX)) throw Stop(); if(PROG>0&&st.nodes%(ll)PROG==0){ stat("..."); }
  if(ATN>0?st.nodes%ATN==0:(st.nodes&255)==0&&secs()-tlast>10){ tlast=secs(); stat("..."); printf("  at %s\n",show(w,T1,T2,c,0).c_str()); }
  ll x=S; for(auto&a:w) a.hi=x=min(x,a.hi); ll y=0; for(int i=w.size()-1;i>=0;i--) w[i].lo=y=max(y,w[i].lo); c=min(c,x);
  for(auto&a:w) if(a.lo>a.hi){ st.empty++; pc('e'); done+=vol; return; }
  Res r=good(w,T1,T2,c); if(r.si!=NO){ st.leaves++; if(r.si<=-10) reln++; st.look+=1<<(w.size()-(r.si>0)); prof[w.size()][T2>S?3:T2>S/16?2:T2>S/1024?1:0]+=1<<w.size(); st.pair+=r.si==-1; if(r.si==-4){ smn++; smlook+=1<<w.size(); } three+=r.si==-2; st.star+=r.si>0; st.kmax=max(st.kmax,(int)w.size()); pc('l'); put(r.si); putpar(r.p); done+=vol; return; }
  if(!ZS.empty()){ int z=inzone(w,T2); if(z){ st.triple++; zl[z-1]++; pc('t'); if(TF>1){ put(z); put(zpre); } done+=vol; return; } }
  if(S1n>0){ int n=0; ll Hs=0; LL o=(LL)T2*S; for(auto&a:w){ if(!a.s&&n<3){ n++; Hs+=a.lo; } else o+=(LL)a.hi*a.hi; } if(n==3&&o*65536<=(LL)Hs*Hs*(S1n*65536/S1d)){ st.triple++; pc('t'); done+=vol; return; } }
  if(GEN){ ll thi=isq((LL)T2*S)+1,wd=0; for(auto&a:w) wd=max(wd,a.hi-a.lo); if((T1==0||(thi<S/20&&thi<16*(wd+1)))&&wd<S/7&&thi<S*3/10) { double sz=(double)wd+thi; if(sz<=TQ*fa){ if(roottie(w,T1,T2,c)){ st.tie++; done+=vol; return; } fa=sz; } } }
  vector<Wt> mid=w; for(auto&a:mid) a.lo=a.hi=(a.lo+a.hi)/2; ll Tm=(T1+T2)/2; vector<Wt> sh=mid; ll Ts1=Tm,Ts2=Tm; if(SHR>0){ for(size_t i=0;i<w.size();i++){ ll hw=(ll)(SHR*(w[i].hi-w[i].lo)/2); sh[i].lo-=hw; sh[i].hi+=hw; } ll hw=(ll)(SHR*(T2-T1)/2); Ts1-=hw; Ts2+=hw; }   // SHR: the test for "halving will do" is a box of SHR times the size, not a point
  Res gm=good(sh,Ts1,Ts2,c); bool pt=gm.si!=NO; if(pt&&gm.si==0&&(double)(gm.m-T)<RR*(gm.m-r.m)) pt=false; int best=-1; double gb=-1,th=sqrt((double)T2/S),tl=sqrt((double)T1/S); int k=w.size();
  for(int j=0;j<=k;j++){ double wj=j<k?(double)(w[j].hi-w[j].lo)/S:th-tl; if(wj<MW) continue; Res a; if(j<k){ vector<Wt> z=w; z[j]=mid[j]; a=good(z,T1,T2,c);} else a=good(w,Tm,Tm,c); double g=(double)(a.m-r.m)/VS+(a.si!=NO?.05:0)+.02*min(1.0,wj); if(g>gb){gb=g;best=j;} }
  // SPL=beta>0: choose the split with the least estimated cost; a child with deficit d=T-value and k head weights is taken to cost 2^(KC*k+beta*d) lookups, a closed one 2^k
  if(SPL>0){ auto cost=[&](const vector<Wt>&z,ll a,ll b2,ll cc){ vector<Wt> y=z; ll X=S; for(auto&q:y) q.hi=X=min(X,q.hi); ll Y=0; for(int i=(int)y.size()-1;i>=0;i--) y[i].lo=Y=max(Y,y[i].lo); for(auto&q:y) if(q.lo>q.hi) return 0.; Res e=good(y,a,b2,min(cc,X)); if(e.si!=NO) return pow(2,(double)y.size()); if(!ZS.empty()&&inzone(y,b2)) return 1.; return pow(2,KC*y.size()+2+SPL*max(0.,(double)(T-e.m)/VS)); };
    double cb=1e300; int bs=-2; for(int j=0;j<=k;j++){ double wj=j<k?(double)(w[j].hi-w[j].lo)/S:th-tl; if(wj<MW) continue; double C; if(j<k){ vector<Wt> a=w,b_=w; a[j].hi=b_[j].lo=mid[j].lo; C=cost(a,T1,T2,c)+cost(b_,T1,T2,c); } else C=cost(w,T1,Tm,c)+cost(w,Tm,T2,c); if(C<cb){ cb=C; bs=j; } }
    ll v=min(c,isq((LL)T2*S)+1),v2=v-(ll)(v*CAPR); bool can=k<KM&&v2>=(isq((LL)T2*S)>>13); if(can){ ll Ta=max(0LL,T1-(ll)((LL)v*v>>40)-1),Tb=max(0LL,T2-(ll)((LL)v2*v2>>40)); double C=cost(w,T1,T2,v2); if((LL)T2*S>=(LL)v2*v2) for(int sg:{1,0}){ vector<Wt> z=w; z.push_back({sg,v2,v}); C+=cost(z,Ta,Tb,v); } if(C<cb||bs<0){ bs=-1; cb=C; } }
    if(bs>=0){ best=bs; pt=true; } else if(bs==-1){ pt=false; } }
  // HT=1: a head whose middle point fails only because of ambiguous outcomes (they would pass with W(0,0)) is near a tie: shrink the tail and the boxes first, so that the tie is tried on this head, before revealing
  if(HT&&!pt&&k>=2&&T1==0&&th>HTS){ static vector<ll> f; f.assign(1<<k,0); double kap=th*2; int amb=0; for(int x=0;x<1<<k;x++){ double A=0,Sg=0; for(int i=0;i<k;i++){ double v=(mid[i].s?1.:-1.)*mid[i].lo/S; if(x>>i&1) A+=v; Sg+=v; } double o=A-(double)P[0]/S*Sg; if(fabs(A)<HTK&&fabs(Sg)<HTK*2){ amb++; f[x]=W[0][I0]; } else f[x]=o>0?VS-1:0; }
    if(amb>=2){ vector<int> od(k); for(int i=0;i<k;i++) od[i]=i; if(foldo(f.data(),od,-1)>T){ double wd=0; int bj=-1; for(int i=0;i<k;i++){ double z=(double)(w[i].hi-w[i].lo)/S; if(z>wd){ wd=z; bj=i; } } if(wd>th&&wd>=MW){ best=bj; } else best=k; pt=true; } } }
  // a cap already negligible against the tail: revealing leads nowhere, halve the tail instead
  if((!pt||best<0)&&k<KM&&th-tl>=MW){ ll v=min(c,isq((LL)T2*S)+1); if(v-v/4<(isq((LL)T2*S)>>13)){ pt=true; best=k; } }
  if((!pt||best<0)&&k<KM){ ll v=min(c,isq((LL)T2*S)+1),v2=v-(ll)(v*CAPR); st.rev++; ll Ta=max(0LL,T1-(ll)((LL)v*v>>40)-1),Tb=max(0LL,T2-(ll)((LL)v2*v2>>40)); if(v2<(isq((LL)T2*S)>>13)){ st.open++; if((int)opens.size()<12) opens.push_back(show(w,T1,T2,c,r.m)); pc('o'); if(st.open>=MAXO) throw OpenEnd(); return; }
    pc('r'); put(v); if(TF) put(v2); for(int s:{1,0}){ if((LL)T2*S>=(LL)v2*v2){ vector<Wt> z=w; z.push_back({s,v2,v}); race(z,Ta,Tb,v,vol/4);} else { pc('e'); done+=vol/4; } } solve(w,T1,T2,v2,vol/2,fa); return; }
  if(best<0){ st.open++; if((int)opens.size()<12) opens.push_back(show(w,T1,T2,c,r.m)); pc('o'); if(st.open>=MAXO) throw OpenEnd(); return; }
  pc('h'); put(best); if(best==k){ solve(w,T1,Tm,c,vol/2,fa); solve(w,Tm,T2,c,vol/2,fa); return; }
  ll z=mid[best].lo; vector<Wt> a=w; a[best].hi=z; solve(a,T1,T2,c,vol/2,fa); a=w; a[best].lo=z; solve(a,T1,T2,c,vol/2,fa); }
int main(int n,char**v){ t00=chrono::steady_clock::now(); FILE*f=fopen(v[1],"r"); if(!f) return 2; if(fscanf(f,"%lld%lld%lld%lld%lld%lld%lld%lld%lld%lld%lld%lld",&P[0],&P[1],&T,&L1,&S1n,&S1d,&G,&I0,&NZ,&H,&TM,&jr)!=12) return 2; h.resize(H); for(auto&x:h) if(fscanf(f,"%lld",&x)!=1) return 2; W.assign(H,vector<int>(NZ)); for(auto&r:W) for(auto&x:r) if(fscanf(f,"%d",&x)!=1) return 2; fclose(f); Q[0]=S-P[0]; Q[1]=S-P[1];
  for(int i=3;i<n;i++){ string a=v[i]; size_t e=a.find('='); string k=a.substr(0,e); if(k.size()==2&&k[0]=='Z'){ Zone Z; if(sscanf(a.c_str()+e+1,"%d,%d,%d",&Z.sg,&Z.j,&Z.W)==3) ZS.push_back(Z); continue; } if(k=="EX"){ ll x=0,y=1; sscanf(a.c_str()+e+1,"%lld/%lld",&x,&y); EXP=Fr(x,y); continue; } if(k=="NODE"){ NODE=a.substr(e+1); continue; } double x=atof(a.substr(e+1).c_str()); if(k=="FAR") FAR=(int)x; if(k=="PAIR") PAIR=(int)x; if(k=="FIVE") FIVE=(int)x; if(k=="SPL") SPL=x; if(k=="REL") REL=(int)x; if(k=="TF") TF=(int)x; if(k=="LIM") LIM=(ll)x; if(k=="CAPR") CAPR=x; if(k=="POLN") POLN=(int)x; if(k=="POL"){ POL.clear(); const char*c=a.c_str()+e+1; char*q; while(*c){ double r_=strtod(c,&q); double h_=0,cp=CAPR; if(*q==':') h_=strtod(q+1,&q); if(*q==':') cp=strtod(q+1,&q); POL.push_back({r_,h_,cp}); c=*q==','?q+1:q; } } if(k=="RACE") RACE=(int)x; if(k=="SHR") SHR=x; if(k=="SM") SM=(int)x; if(k=="SMK") SMK=(int)x; if(k=="KC") KC=x; if(k=="DBG") DBG=(int)x; if(k=="RR") RR=x; if(k=="ATN") ATN=(ll)x; if(k=="HT") HT=(int)x; if(k=="HTS") HTS=x; if(k=="HTK") HTK=x; if(k=="MAXN") MAXN=(ll)x; if(k=="TBR") TBR=(ll)x; if(k=="YB") YB=(ll)x; if(k=="KM") KM=(int)x; if(k=="GEN") GEN=(int)x; if(k=="TLEV") TLEV=(int)x; if(k=="TB") TB=(ll)x; if(k=="TR") TR=(ll)x; if(k=="TMAX") TMAX=x; if(k=="THREE") THREE=(int)x; if(k=="KT") KT=(int)x; if(k=="TQ") TQ=x; if(k=="MW") MW=x; if(k=="PROG") PROG=x; if(k=="MAXO") MAXO=(int)x; }
  bool stop=false; try{ if(!NODE.empty()){ // NODE=+lo:hi,-lo:hi,...;T1;T2;c : only the search below this node
      vector<Wt> w; const char*c=NODE.c_str(); while(*c=='+'||*c=='-'){ int sg=*c++=='+'; char*e; double l=strtod(c,&e); double h_=strtod(e+1,&e); w.push_back({sg,(ll)(l*S),(ll)(h_*S)}); c=e; if(*c==',') c++; } char*e; double t1=strtod(c+1,&e),t2=strtod(e+1,&e),cc=strtod(e+1,&e); solve(w,(ll)(t1*S),(ll)(t2*S),(ll)(cc*S),1); }
    else { solve({{1,S,S}},0,TM*S,S,.5); solve({{0,S,S}},0,TM*S,S,.5); } }catch(Stop&){ stop=true; }catch(OpenEnd&){ stop=true; }catch(Over&){ stop=true; }
  stat(stop?"STOPPED":st.open?"FAIL":"OK"); for(auto&s:opens) printf("open %s\n",s.c_str()); printf("three rule leaves %lld five rule passes %lld\n",three,five); printf("relative leaves %lld tie lookups %lld\n",reln,ts.tlook); for(int k=0;k<12;k++) if(RACE>>k&1){ printf("policy wins k%d:",k); for(size_t i=0;i<POL.size();i++) printf(" (%g,%g,%g) %lld",POL[i].rr,POL[i].shr,POL[i].cap,pwin[k][i]); printf("\n"); } printf("smooth leaves %lld lookups %lld\n",smn,smlook); printf("prof (lookups by head size; tau2<.001,<.06,<1,>1):"); for(int k=1;k<12;k++) if(prof[k][0]+prof[k][1]+prof[k][2]+prof[k][3]) printf(" k%d: %lld %lld %lld %lld;",k,prof[k][0],prof[k][1],prof[k][2],prof[k][3]); printf("\nzone leaves:"); for(size_t z=0;z<ZS.size();z++) { printf(" Z%zu %lld (",z+1,zl[z]); for(int i=0;i<33;i++) if(zg[z][i]) printf(" %d:%lld",i,zg[z][i]); printf(" )"); } printf("\n"); printf("tie shapes:"); for(auto&s:shapes) printf(" %s x%lld",s.first.c_str(),s.second); printf("\nnested tries %lld ok %lld:",nesttry,nestok); for(auto&s:nshapes) printf(" %s x%lld",s.first.c_str(),s.second); printf("\n");
  if(!stop&&!st.open&&strcmp(v[2],"-")){ f=fopen(v[2],"w"); fwrite(out.data(),1,out.size(),f); fclose(f); printf("tree bytes %zu\n",out.size()); } return stop||st.open; }
