# mklean.py PKL NAME OUTDIR M [CHUNK=2500] [FILES=n] [ROWS=10] [RF=4] [G0=n] : one box below 3k as Lean files, from the pickle that box.py writes with OUT=.
# M: the side of 2/5 (0 left, 1 the point, 2 right). Files in OUTDIR: DNAME (numbers), RNAME0.. (table checks), TNAME0.. (search tree), BNAME (the box theorem).
import pickle,sys
from math import isqrt,lcm
from fractions import Fraction as F
sys.setrecursionlimit(100000)
d=pickle.load(open(sys.argv[1],'rb')); n=sys.argv[2]; out=sys.argv[3]; MD=int(sys.argv[4]); kw=dict(a.split('=') for a in sys.argv[5:])
CH=int(kw.get('CHUNK',2500)); RW=int(kw.get('ROWS',10)); RF=int(kw.get('RF',4)); S=1<<40; DIR=out.rstrip('/').split('/')[-1]
P1,P2,T0=d['P1'],d['P2'],d['T']; Q1,Q2=S-P1,S-P2; I0=d['I0']; W=d['W']; W00=int(W[0][I0]); Hh=[x<<20 for x in d['h']]; K=len(Hh)-1; BB=d['BB']; TM=d['TM']
# ---- the claimed minimum on the box, as AK/Target.lean
def upN(x): y=S-x; return (3*x*x*y+x**3)*S*S if MD==0 else 10*x**3*y*y+5*x**4*y+x**5
def dnN(x): y=S-x; return y**5+5*x*y**4 if MD==0 else y*y*S**3
below=lambda N:(N+2*S**4)*65536<=(T0+1)*S**5
def split():
    if MD==1: assert (44*S+250)*65536<=125*(T0+1)*S; return 0
    if below(upN(P2)): return P2
    if below(dnN(P1)): return 0
    lo,hi=P1,P2   # the largest x with upN x below the target
    while hi-lo>1:
        x=(lo+hi)//2
        if below(upN(x)): lo=x
        else: hi=x
    assert below(upN(lo)) and below(dnN(lo)),'target'
    return lo
XS=split(); G0=44*65536//125 if MD==1 else min(upN(P1),dnN(P2))*65536//S**5
if 'G0' in kw: assert int(kw['G0'])<=G0; G0=int(kw['G0'])
assert G0<=T0
# ---- pieces of the tree
P=[]   # (state, text, pieces used, nodes, ties used)
def norm(ws,c):   # as `norm` of Search.lean; the smallest weight first, entries (sign, lo, hi)
    o=[]; x=S
    for s,lo,hi in reversed(ws): x=min(x,hi); o.append((s,lo,x))
    o.reverse(); y=0; r=[]
    for s,lo,hi in o: y=max(y,lo); r.append((s,y,hi))
    return r,min(c,x)
def cut(l,i):
    s,lo,hi=l[i]; x=(lo+hi)//2; return l[:i]+[(s,lo,x)]+l[i+1:],l[:i]+[(s,x,hi)]+l[i+1:]
class T:
    def __init__(s,txt,sub=(),size=1,ties=()): s.txt,s.sub,s.size,s.ties=txt,list(sub),size,list(ties)
def join(head,ts):
    r=T([head])
    for t in ts:
        r.sub+=[k for k in t.sub if k not in r.sub]; r.ties+=[k for k in t.ties if k not in r.ties]; r.txt+=t.txt; r.size+=t.size
    return r
def text(t):
    f=lambda x: x if isinstance(x,str) else f'p{t.sub.index(x[1])};' if x[0]=='p' else f'q{t.ties.index(x[1])};'
    return ''.join(map(f,t.txt))
def piece(st,t): P.append((st,text(t),t.sub,t.size,t.ties)); return len(P)-1
def go(t,ws,T1,T2,c):
    st=(ws,T1,T2,c); r=node(t,ws,T1,T2,c)
    if r.size<CH: return r
    k=piece(st,r); return T([('p',k)],[k])
LK=[0]
XL=[0]
def leaf(k,par,st):   # a letter if the reader (AK/CertText.lean) finds the same numbers, else all of them
    j,r2,r1=par; r1=r1 or 0
    if leafpar(*st)==(j,r2,r1): return T(['mf'[k-1]])
    XL[0]+=1; return T([f'l{k};0;{j};{r2};{r1};'])
def rev(w,w2,cap):
    assert w==cap; return 'r' if w2==w-w*3//20 else 's' if w2==w-w//4 else 'u' if w2==w-w*2//25 else exec('raise SystemExit("cap")')
NONE=T(['x'])   # below a case that does not occur
# ---- the zone leaf, in the integers of `SB.zone` (AK/Find.lean)
KD=[(3,1,lambda c:c>=2),(5,0,lambda c:c<=1),(5,1,lambda c:c>=3),(2,0,lambda c:c==0)]
def zoneI(th,lam,s,w,w1):
    b1=P1*S//(S-P1); b2=P2*S//(S-P2)+1; m=max(0,b1*th//S-lam); B=b1*(S-b1)//S+1 if S<=2*b1 else S//4; rho=w*S//w1+1; X=P2*(S-P2)*s//(S*S)+1; t=th*th//S; u=X*S//(X+t)+1; mm=m*m//S
    if not(m>0 and 2*P2<=S and mm>0): return None
    r=isqrt(rho*S-1)+1
    return r if (S+(B//2+1))*rho*u+(b2*(S+b2)//(2*S)+1)*r*S+S*S<=mm*S//(mm+(s*B//S+1))*(S*S) else None
ZC=[0]*4
def zone(ws,T2):
    for i,(j,sg,win) in enumerate(KD):
        if i==1 and MD!=0 or i==2 and MD!=2: continue
        ix=[a for a,w in enumerate(ws) if w[0]==sg][-j:]
        if len(ix)<j: continue
        J=[ws[a] for a in ix]; Hs=sum(w[1] for w in J)
        if Hs==0: continue
        s=(T2*S+sum(w[2]**2 for a,w in enumerate(ws) if a not in ix))*S//(Hs*Hs)+1; th=None; L=[]
        for A in range(1<<j):
            a=b=0
            for t in range(j):
                lo,hi=(J[t][1],J[t][2]) if sg else (J[t][2],J[t][1])
                if A>>t&1: a+=lo
                else: b+=hi
            c=bin(A).count('1')
            if win(c): x=a*S//(a+b)-P2 if sg else P1-(-(-a*S//(a+b))); th=x if th is None else min(th,x)
            else: L.append((max(0,P2+(-(a*S//(a+b))) if sg else -(-a*S//(a+b))-P1),c))
        if th<=0: continue
        L.sort(); w=sum(P2**bin(A).count('1')*Q1**(j-bin(A).count('1')) for A in range(1<<j) if win(bin(A).count('1'))); w1=0
        for q,(lam,c) in enumerate(L):
            w1+=P1**c*Q2**(j-c)
            if q+1<len(L) and L[q+1][0]==lam: continue
            r=zoneI(th,lam,s,w,w1)
            if r: ZC[i]+=1; return T(['z'])
    raise SystemExit(f'zone leaf not accepted: {ws} {T2}')
def node(t,ws,T1,T2,c):
    k=len(ws)
    if t[0]=='l':
        si=t[1]; LK[0]+=1<<k
        if si==-3: assert MD==0 and sum(w[0] for w in ws)>=5,'rule of five'
        if si in (0,-3): return leaf(1 if si==0 else 2,t[2:5],(T1,T2,norm(ws,c)[1]))
        raise SystemExit(f'leaf kind {si}')
    if t[0]=='h' and t[1]==k: x=(T1+T2)//2; return join('t',[go(t[2],ws,T1,x,c),go(t[3],ws,x,T2,c)])
    w0,c0=norm(ws,c)
    if t[0]=='h':
        i=k-1-t[1]; a,b=cut(w0,i); return join(str(i),[go(t[2],a,T1,T2,c0),go(t[3],b,T1,T2,c0)])
    if t[0]=='r':
        w,w2=(t[1],t[1]-t[1]//4) if len(t)==5 else t[1:3]; ch=t[-3:]; Ta=max(0,T1-(w*w//S+1)); Tb=max(0,T2-w2*w2//S)
        f=lambda x,s: NONE if x[0]=='e' else go(x,[(s,w2,w)]+w0,Ta,Tb,w)
        return join(rev(w,w2,min(c0,isqrt(T2*S)+1)),[f(ch[0],1),f(ch[1],0),go(ch[2],w0,T1,T2,w2)])
    if t[0]=='T': return enter(t,w0,T1,T2,c0,None)
    if t[0]=='t': return zone(w0,T2)
    raise SystemExit('node '+t[0])
# ---- tie problems
def rtup(x): r=isqrt(x); return r+(r*r<x)
def rec(t,up):
    v=S*S//t if not up else -(-S*S//t); e=max(0,v.bit_length()-16); m=v>>e
    if up and (m<<e)!=v: m+=1
    return m<<e
def leafpar(T1,T2,c):   # as in search.cpp
    c2=min(c*c,T2*S); lo,hi=0,K
    if c2==0: lo=K
    while lo<hi:
        m=(lo+hi+1)//2
        if c2*(S*S+Hh[m]**2)<=T1*S*S*S: lo=m
        else: hi=m-1
    th=isqrt(T2*S); th+=th*th<T2*S; tl=isqrt(T1*S); return lo,rec(max(th,1),False),(rec(tl,True) if tl else 0)
def mixi(u,v): return (u*Q1+v*P1)>>40 if u<=v else (u*Q2+v*P2)>>40
def val(b,x):   # Bs.V with the value x for every form
    return b[1] if b[0]=='v' else x if b[0]=='f' else mixi(val(b[1],x),val(b[2],x))
CO={(0,0):0,(0,-1):1,(1,1):2,(1,0):3,(1,-1):4,(0,1):5,(-1,-1):6,(-1,0):7,(-1,1):8}
def form(Q,m):
    i=Q['st'].index(m)
    if MD==1: return ('f',','.join(str(int(x*Q['E'])) for x in Q['g'][i]))   # at 2/5: integers over E
    return ('f',''.join(str(CO[(g,s)]) for g,s in zip(Q['g'][i],Q['sig'])))
def outcomes(Q,par):   # as a tree, bit 0 to the left; the last weight first
    act=set(Q['st'])
    def full(bits,m):
        if not bits: return form(Q,m) if m in act else ('v',Q['v0'][m])
        return ('n',full(bits[1:],m),full(bits[1:],m|1<<bits[0]))
    if par is None: return full(list(range(Q['k']-1,-1,-1)),0)
    bits=list(range(Q['k']-1,par['k']-1,-1)); order=par['order']
    def ext(b,i,m):
        if b[0]=='v': return b
        if b[0]=='f': return full(bits,m)
        return ('n',ext(b[1],i+1,m),ext(b[2],i+1,m|1<<order[i]))
    return ext(par['bs'],0,0)
def wbs(b): return f'v {b[1]}' if b[0]=='v' else f'f {b[1]}' if b[0]=='f' else 'n '+wbs(b[1])+' '+wbs(b[2])
PR=[]; PI={}; PD=[]; PQ={}   # problems: (definition, inner problems, tree, faces, nodes)
def enter(t,ws,T1,T2,c,par):
    _,Q,a,fs=t; Q=dict(Q); Q['E']=lcm(*[x.denominator for g in Q['g'] for x in g],1); Q['bs']=outcomes(Q,par); Q['order']=list(range(Q['k']-1,-1,-1)) if par is None else par['order']+list(range(Q['k']-1,par['k']-1,-1))
    key=repr((Q['bs'],Q['u'],Q['E']))
    if key not in PI:
        assert val(Q['bs'],W00)>T0,'tie: case y=0'
        dd=Q['d']; tr=[tnode(a,Q,[(1,0,16*S)]*dd,[],S,S,S)]
        for b in range(dd):
            for s in (7,9): tr.append(tnode(fs[2*b+(s==9)],Q,[(1,s*S,s*S) if i==b else (1,7*S,9*S) for i in range(dd)],[],0,S//64,S//8))
        inner=[]
        for x in tr: inner+=[k for k in x.ties if k not in inner]
        for x in tr: x.ties=inner
        D=lcm(*[F(x).denominator for r in Q['u'] for x in r],1); df=f'⟨{dd}, bs% "{wbs(Q["bs"])}", {D}, [{", ".join("["+", ".join(str(int(x*D)) for x in r)+"]" for r in Q["u"])}]⟩'
        if MD==1: df=df.replace('bs%','bz%').replace(f', {D}, [',f', {D}, {Q["E"]}, [',1)
        PR.append((df,inner,text(tr[0]),[(text(tr[1+2*b]),text(tr[2+2*b])) for b in range(dd)],sum(x.size for x in tr))); PI[key]=len(PR)-1; PD.append(dd)
    k=PI[key]
    if par is None and MD==1 and k not in PQ:   # the same problem in the signed weights, largest first
        kk=Q['k']
        def low(b,path):   # path: the bits from the smallest weight on
            return b if b[0]=='v' else ('f',''.join('2' if x else '5' for x in reversed(path))) if b[0]=='f' else ('n',low(b[1],path+[0]),low(b[2],path+[1]))
        PQ[k]=f'⟨{kk}, bs% "{wbs(low(Q["bs"],[]))}", 1, [{", ".join("["+", ".join("1" if i==j else "0" for j in range(kk))+"]" for i in range(kk))}]⟩'
    return T([('q',k)],ties=[k])
def tnode(t,Q,ys,ws,T1,T2,c):
    w0,c0=norm(ws,c)
    if t[0]=='L': assert t[1]==0; return leaf(1,t[2:5],(T1,T2,min(c0,rtup(T2*S))))
    if t[0]=='H':
        b=t[1]
        if b==len(ys)+len(ws): x=(T1+T2)//2; return join('t',[tnode(t[2],Q,ys,ws,T1,x,c),tnode(t[3],Q,ys,ws,x,T2,c)])
        if b<len(ys): u,v=cut(ys,b); return join(chr(65+b),[tnode(t[2],Q,u,ws,T1,T2,c),tnode(t[3],Q,v,ws,T1,T2,c)])
        i=len(ws)-1-(b-len(ys)); u,v=cut(w0,i); return join(str(i),[tnode(t[2],Q,ys,u,T1,T2,c0),tnode(t[3],Q,ys,v,T1,T2,c0)])
    if t[0]=='R':
        w,w2=t[1],t[2]; Ta=max(0,T1-(w*w//S+1)); Tb=max(0,T2-w2*w2//S)
        f=lambda x,s: NONE if x[0]=='E' else tnode(x,Q,ys,[(s,w2,w)]+w0,Ta,Tb,w)
        return join(rev(w,w2,min(c0,rtup(T2*S))),[f(t[3],1),f(t[4],0),tnode(t[5],Q,ys,w0,T1,T2,w2)])
    if t[0]=='T': return enter(t,w0,T1,T2,c0,Q)
    raise SystemExit('tie node '+t[0])
roots=[]
for t,s in zip(d['trees'],(1,0)):
    st=([(s,S,S)],0,TM*S,S); roots.append(piece(st,node(t,*st)))
# ---- Lean text
B={1:'true',0:'false'}; gen='written by `kernel/mklean.py`'
def head(im,doc): return ''.join(f'import {i}\n' for i in im)+f'\n/-! # {doc} -/\n\nnamespace AK\n\nopen KSums\n\n'
def w(f,s): open(f'{out}/{f}.lean','w').write(s+'\nend AK\n')
L=lambda x: '['+', '.join(map(str,x))+']'
pk=lambda r: sum(int(v)<<(16*i) for i,v in enumerate(r))
def num(x):
    o=''
    while x>=60: o+=chr(60+x%30+36); x//=30
    return o+chr(x+35+(x>56))
def rows(R):   # as `readRows` of AK/CertText.lean
    R=[[int(x) for x in r] for r in R]; q=[]; o=''; z=0
    for k,r in enumerate(R): q+=[r[0]]+[r[i]-r[i-1] for i in range(1,len(r))] if k==0 else [x-y for x,y in zip(r,R[k-1])]
    assert min(q)>=0,'rows do not increase'; i=0
    while i<len(q):
        o+=num(q[i]); i+=1
        if q[i-1]==0:
            z=0
            while i<len(q) and q[i]==0: z+=1; i+=1
            o+=num(z)
    return f'rows% {len(R)} {len(R[0])} "{o}"'
opt='set_option maxRecDepth 100000\n\n'; o=[]; BRs=d["BR"]
c=[]
for k in range(K):
    al,be,ga,de,xl,xh=d['cells'][k]; c.append('⟨%d, %d, %d, %d, %d, %d, %d, %d⟩'%(Hh[k],Hh[k+1],al,be,ga,de,xl,xh or 0))
o.append(f'def tab{n} : TabData where\n  g := ⟨{d["G"]}, {I0}, {d["NZ"]-1}⟩\n  K := {K}\n  p₁ := {P1}\n  p₂ := {P2}\n  h := {L(Hh)}\n  cell := {L(c)}\n  J := {L(d["J"])}\n  W := {rows(W)}\n  bi := {L(d["bi"])}\n  b := {rows(BRs)}')
sinT='sinT' if BB.M==1920 else 'sinU'; assert BB.M in (1920,3840)
o.append(f'def bd{n} : BD := ⟨{BB.L}, {BB.f}, {BB.M}, {BB.q}, {sinT}, {BB.et}, ⟨{BB.V[0]}, {BB.V[1]}⟩, ⟨{BB.P[0]}, {BB.P[1]}⟩⟩')
o.append(f'def br{n} : List BRow := [⟨{BB.F}, 0, 0, [], 0, 0⟩, '+', '.join(f'⟨{m}, {nn}, {g}, {L(As)}, {SA}, {KK}⟩' for m,nn,g,As,SA,KK in d['BDat'])+']')
w('D'+n,head(['KSums.SineData' if BB.M==1920 else 'KSums.SineDataU','AK.Tab','AK.CertText'],f'Numbers of box {n}, {gen}')+opt*(K>300)+'\n'.join(o)+'\n')
N=len(d['BR'])-1; t_=f'tab{n}'; dk=' = true := by decide +kernel'
w(f'R{n}0',head([f'{DIR}.D{n}'],f'Kernel checks of table {n}: everything but the rows, {gen}')+opt+'\n'.join(f'theorem {a}{n} : {b}{dk}' for a,b in [
  ('half',f'Nat.ble (2 * {t_}.p₂) SS'),('small',f'smallG {t_} {G0}'),('bdc',f'bd{n}.check {t_}.g {t_}.p₁ {t_}.p₂'),('sinerr',f'Nat.ble (bd{n}.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bd{n}.et'),
  ('len',f'Nat.ble {t_}.W.length ({t_}.K + 1)'),('cant',f'cantRow {t_}.g {t_}.p₂ (nth {t_}.b 0)'),('pos',f'Nat.blt 0 (nthB (bd{n}.f * {t_}.g.G) br{n} 0).m'),
  ('fits',f'bd{n}.fits {t_}.g br{n} {K} {N} {t_}.h {t_}.bi'),('baserows',f'bd{n}.rows {t_}.g {t_}.p₂ br{n} {t_}.b 0 {N}')])+'\n')
rc=[(a,min(RW,K-a)) for a in range(0,K,RW)]
NR=-(-len(rc)//RF)
for j in range(NR): w(f'R{n}{j+1}',head([f'{DIR}.D{n}'],f'Kernel checks of table {n}: rows from {rc[j*RF][0]}, {gen}')+''.join(f'theorem rows{n}{i} : rowsG {t_} {G0} {a} {m}{dk}\n' for i,(a,m) in list(enumerate(rc,1))[j*RF:(j+1)*RF]))
def nd(st): return '⟨['+', '.join(f'⟨{B[s]}, {lo}, {hi}⟩' for s,lo,hi in st[0])+f'], {st[1]}, {st[2]}, {st[3]}⟩'
def name(k): return f'(root {"true" if k==roots[0] else "false"} {TM})' if k in roots else f'n{n}{k}'
def lst(l): return '['+', '.join(l)+']'
def allp(l): return ''.join(f'List.forall_mem_cons.2 ⟨{x}, ' for x in l)+'List.forall_mem_nil _'+'⟩'*len(l)
AB='abcdefghi'
def item(x):   # definitions, checks, proof of the statement
    c,k=x
    if c=='q':
        df,inner,a,fs,_=PR[k]
        if MD==1:
            ds=[f'def z{n}{k} : PZ := {df}']+([f'def q{n}{k} : PB := {PQ[k]}'] if k in PQ else [])
            ch=[f'noncomputable def a{n}{k} : Tr := tieT% sc{n} {PD[k]} 0 "{a}"']+[f'noncomputable def f{n}{k}{y} : Tr × Tr := (tieT% sc{n} {PD[k]} {2*z+1} "{u}", tieT% sc{n} {PD[k]} {2*z+2} "{v}")' for z,(y,(u,v)) in enumerate(zip(AB,fs))]+[
              f'theorem r{n}{k} : z{n}{k}.run sc{n} {lst(f"z{n}{i}" for i in inner)} a{n}{k} {lst(f"f{n}{k}{y}" for y,_ in zip(AB,fs))}{dk}']+([f'theorem s{n}{k} : z{n}{k}.trans q{n}{k}{dk}'] if k in PQ else [])
            return ds,ch,f'theorem y{n}{k} : sc{n}.ZOK z{n}{k} := PZ.run_ok h{n} ({allp([f"y{n}{i}" for i in inner])}) r{n}{k}'+(f'\ntheorem p{n}{k} : sc{n}.TieOK q{n}{k} := PZ.tie rfl y{n}{k} s{n}{k}' if k in PQ else '')
        return [f'def q{n}{k} : PB := {df}'],[f'noncomputable def a{n}{k} : Tr := tieT% sc{n} {PD[k]} 0 "{a}"']+[f'noncomputable def f{n}{k}{y} : Tr × Tr := (tieT% sc{n} {PD[k]} {2*z+1} "{u}", tieT% sc{n} {PD[k]} {2*z+2} "{v}")' for z,(y,(u,v)) in enumerate(zip(AB,fs))]+[
          f'theorem r{n}{k} : q{n}{k}.run sc{n} {lst(f"q{n}{i}" for i in inner)} a{n}{k} {lst(f"f{n}{k}{y}" for y,_ in zip(AB,fs))}{dk}'],f'theorem p{n}{k} : sc{n}.TieOK q{n}{k} := PB.run_ok h{n} ({allp([f"p{n}{i}" for i in inner])}) r{n}{k}'
    st,txt,sub,_,ties=P[k]
    return ([] if k in roots else [f'def n{n}{k} : Nd := {nd(st)}']),[f'noncomputable def t{n}{k} : Tr := srch% sc{n} {name(k)} "{txt}"',f'theorem c{n}{k} : sc{n}.run {lst(name(i) for i in sub)} {lst(f"q{n}{i}" for i in ties)} t{n}{k} {name(k)}{dk}'],(
      f'theorem k{n}{k} : sc{n}.Cl {name(k)} := SB.run_ok h{n} ({allp([f"k{n}{i}" for i in sub])}) ({allp([f"p{n}{i}" for i in ties])}) c{n}{k}')
NF=int(kw.get('FILES',LK[0]//300000+1)); IT=[('q',k) for k in range(len(PR))]+[('p',k) for k in range(len(P))]; wt=lambda x: PR[x[1]][4]*3+20 if x[0]=='q' else P[x[1]][3]
tot=sum(map(wt,IT)); fs=[[] for _ in range(NF)]; acc=0
for x in IT: fs[min(NF-1,acc*NF//tot)].append(x); acc+=wt(x)
bd={x:item(x) for x in IT}
w(f'T{n}0',head(['AK.PointText' if MD==1 else 'AK.CertText',f'{DIR}.D{n}'],f'The search of box {n}: constants, nodes and tie problems, {gen}')+opt+f'def sc{n} : SB := ⟨{t_}.g, {t_}.p₁, {t_}.p₂, {t_}.h, {t_}.W, {T0}, {MD}⟩\n\n'+'\n'.join(l for x in IT for l in bd[x][0])+'\n')
for i,f in enumerate(fs,1): w(f'T{n}{i}',head([f'{DIR}.T{n}0'],f'The search tree of box {n}, part {i}, {gen}')+opt+'\n\n'.join('\n'.join(bd[x][1]) for x in f)+'\n')
rows=''.join(f'    rcases Nat.lt_or_ge k {a+m} with h | h\n    · exact ⟨{a}, {m}, by omega, by omega, rows{n}{i}⟩\n' for i,(a,m) in enumerate(rc[:-1],1))+f'    exact ⟨{rc[-1][0]}, {rc[-1][1]}, by omega, by omega, rows{n}{len(rc)}⟩\n'
w('B'+n,head(['AK.Boxes']+['AK.PointSound']*(MD==1)+[f'{DIR}.R{n}{i}' for i in range(NR+1)]+[f'{DIR}.T{n}{i}' for i in range(1,NF+1)],f'Box {n}: biases from {P1/S:.7f} to {P2/S:.7f}, {gen}')+opt+f'''theorem runs{n} : RunsG {t_} {G0} bd{n} br{n} {N} where
  half := half{n}
  bd := bdc{n}
  sine := ⟨Or.{'inl' if BB.M==1920 else 'inr'} ⟨rfl, rfl⟩, sinerr{n}⟩
  small := small{n}
  rows := fun k hk => by
    have hk : k < {K} := hk
{rows}  len := len{n}
  cant := cant{n}
  base := fun j hj => ⟨0, {N}, by omega, by omega, baserows{n}⟩
  fits := fits{n}
  pos := pos{n}

theorem h{n} : nth sc{n}.h 0 = 0 := by decide +kernel

'''+'\n'.join(bd[x][2] for x in IT)+f'''

/-- **Box {n}.** -/
theorem box{n} : BoxOK {P1} {P2} {MD} :=
  runs{n}.box (C := sc{n}) (x := {XS}) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show sc{n}.top {G0} {TM} {d["jr"]} = true by decide +kernel) k{n}{roots[0]} k{n}{roots[1]}
''')
print(n,'g0',G0,'target',T0,'rows',K,'x',d['NZ'],'row files',NR,'| pieces',len(P),'nodes',sum(p[3] for p in P),'largest',max(p[3] for p in P),'lookups',LK[0],'leaves written out',XL[0],'zones',ZC,'| ties',len(PR),'nodes',sum(p[4] for p in PR),'largest',max([p[4] for p in PR]+[0]))
