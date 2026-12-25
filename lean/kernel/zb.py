# zb.py: the four families on (1/3,1/2), their zones and box runs through cover.py with search.cpp.
# Floating point: this is a search for a cover, not a proof; the hand inequality is evaluated on a grid of p with a margin.
import sys,os,math,json
from math import comb
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
P1=0.39526342415805720; P2=0.41450852046709860
# family: (sign, j, W): sign + : winners have >= W of the j bits, gain = W-1 bits; sign - : winners <= W bits, gain = W+1 bits
FAM={'+3':(1,3,2),'-5':(-1,5,1),'+5':(1,5,3),'-2':(-1,2,0)}
def wts(f,p):
    s,j,W=FAM[f]; q=1-p; pr=lambda c: comb(j,c)*p**c*q**(j-c)
    win=sum(pr(c) for c in range(j+1) if (c>=W if s>0 else c<=W)); gain=pr(W-1 if s>0 else W+1); return win,gain
def natural(f,p):   # offsets / H at equal weights: weakest winner, weakest gain pattern
    s,j,W=FAM[f]
    if s>0: return (W/j-p),(p-(W-1)/j)      # winner offset >= th0 H, gain offset >= -la0 H
    return (p-W/j),((W+1)/j-p)
def hand_ok(f,p,th,la,s):
    q=1-p; b=p/q; C=1+b*(1-b)/2; D=b*(1+b)/2; wW,wG=wts(f,p); m=b*th-la
    if m<=0: return False
    um=p*q*s/(p*q*s+th*th); V=wW*um/wG
    return V<=.5 and m*m/(m*m+s*b*(1-b)) > C*V+D*math.sqrt(wW/wG)+1e-6
def s1(f,pa,pb,th,la,n=40):
    ps=[pa+(pb-pa)*i/n for i in range(n+1)]; lo,hi=0.,1.
    if not all(hand_ok(f,p,th,la,1e-9) for p in ps): return 0.
    for _ in range(40):
        mid=(lo+hi)/2
        if all(hand_ok(f,p,th,la,mid) for p in ps): lo=mid
        else: hi=mid
    return lo*.999
def zone_arg(f,k):
    s,j,W=FAM[f]; return f'Z{k}={s},{j},{W}'
def gflat(p,M=80):
    q=1-p; b=9
    for m in range(1,M+1):
        a=sum(comb(m,i)*p**i*q**(m-i) for i in range(math.ceil(m*p-1e-12),m+1)); c=sum(comb(m,i)*p**i*q**(m-i) for i in range(0,math.floor(m*p+1e-12)+1)); b=min(b,a,c)
    return b
def fams(pa,pb):
    out=[]
    if pa<P1+1e-9: out.append('+3')
    if pb>P1-1e-9 and pa<.4: out.append('-5')
    if pb>.4 and pa<P2+1e-9: out.append('+5')
    if pb>P2-1e-9: out.append('-2')
    return out
def valid(pa,pb):
    # A zone of F proves only c >= w_F(p), so F may be used in a box only if w_F >= g there. +3 and -2 are fine on all of (1/3,1/2); -5 only for p <= 2/5
    # (w_-5(.41)=.320 < g=.336) and +5 only for p >= 2/5 (w_+5(.39)=.300 < g=.338): beyond 2/5 the pattern set is no longer the event of five equal weights.
    v=['+3','-2']+(['-5'] if pb<=.4+1e-12 else [])+(['+5'] if pa>=.4-1e-12 else [])
    G=lambda p:min(wts(f,p)[0] for f in fams(p,p))
    for i in range(1,40):
        p=pa+(pb-pa)*i/40
        for f in v: assert wts(f,p)[0]>=G(p)-1e-9,(f,p)
    return v
def run(pa,pb,G=256,zones_=None,**kw):
    import cover
    fs=fams(pa,pb)   # families that are least somewhere on the box; g = their minimum
    # g is monotone on each piece, and at a crossing the maximum of the minimum is the crossing value: so the ends and the crossings inside suffice.
    # One-sided limits at 1/3, 2/5, 1/2 are automatic (the formulas of the pieces, not the value at the jump).
    g=lambda p: min(wts(f,p)[0] for f in (fams(p,p) or fs) if f in fs); t=max([g(pa) if len(fs)>1 else wts(fs[0],pa)[0],g(pb) if len(fs)>1 else wts(fs[0],pb)[0]]+[wts(f,x)[0] for x in (P1,P2) if pa<=x<=pb for f in fs])
    t=float(t)+1e-7; za=[zone_arg(f,i+1) for i,f in enumerate(valid(pa,pb) if zones_ is None else zones_)]
    if kw.pop('IND',1): kw['IND']=f'{min(wts(f,p)[0] for f in valid(pa,pb) for p in (pa,pb))-1e-7:.10f}'   # below low(p) on the box: each w_F is monotone
    a=dict(G=G,MAXO=1,TMAX=kw.pop('TMAX',60),TBR=1500,KM=kw.pop('KM',7)); a.update(kw)
    for z in za: k,v=z.split('=',1); a[k]=v
    r=cover.run(f'{pa:.10f}',f'{pb:.10f}',t=f'{t:.10f}',L1=-1,s1=-1,out=os.environ.get('OUTF'),timeout=a['TMAX']+120,**a); log=r.pop('log',''); log2=log[-400:] if r.get('state')=='?' else ''; zl=[l for l in log.split('\n') if l.startswith('prof') or l.startswith('policy') or l.startswith('relative') or l.startswith('smooth') or l.startswith('zone') or l.startswith('open') or l.startswith('try') or l.startswith('  at') or l.startswith('   ->') or l.startswith('FAIL') or l.startswith('STOP')]
    return dict(ts=f'{t:.10f}',ind=a.get('IND'),opt={x:a[x] for x in ('G','FM','TM','KM','K0','ST','REL','FIVE','RACE','POL','CAPR','RR','TBR') if x in a},err=log2,p=(pa,pb),fams=fs,t=t,zones=valid(pa,pb),**{x:r.get(x) for x in('state','nodes','open','ties','look','entries')},cost=round(((r.get('entries') or 0)*.30+(r.get('look') or 0)*.11)/1000,1),zl=zl[:int(os.environ.get('SHOW','4'))])
def point(**kw):   # the single point p = 2/5, target 44/125: here five equal negative weights also win with two bits, and g jumps up to the +3 value
    import cover
    a=dict(G=256,MAXO=1,TMAX=60,TBR=3000,KM=7,FIVE=1,EX='2/5',Z1=zone_arg('+3',1).split('=')[1],Z2=zone_arg('-2',2).split('=')[1]); a.update(kw)
    if a.pop('IND',1): a['IND']='0.352'
    r=cover.run('2/5','2/5',t='0.3520001',L1=-1,s1=-1,out=os.environ.get('OUTF'),timeout=a['TMAX']+120,**a); log=r.pop('log',''); return dict(r,p='point',ts=a.get('t','0.3520001'),ind=a.get('IND'),zones=['+3','-2'],opt={x:a[x] for x in ('G','FM','TM','KM','K0','ST','REL','FIVE','RACE','POL','CAPR','RR','TBR') if x in a},zl=[l for l in log.split('\n') if l.startswith(('zone','prof','  at','open','STOP','three','try','   ->'))][:int(os.environ.get('SHOW','5'))] or log[-300:])
if __name__=='__main__' and sys.argv[1]=='point': print(json.dumps(point(**{k:(int(v) if v.isdigit() else v) for k,v in (x.split('=') for x in sys.argv[2:])}))); sys.exit()
if __name__=='__main__':
    a,b=float(sys.argv[1]),float(sys.argv[2]); kw=dict(x.split('=') for x in sys.argv[3:]); kw={k:(int(v) if v.isdigit() else v) for k,v in kw.items()}
    print(json.dumps(run(a,b,**kw)),flush=True)
