# KS_SCRATCH: folder with the binary `search` (from search.cpp), also for the pickles
# cover.py: one bias box through table and C++ search.  run(p1,p2,**kw) -> dict; as a script: cover.py P1,P2 ... key=value ...
import subprocess,sys,os,re,uuid
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
import zones
S=1<<40; HERE=os.path.dirname(os.path.abspath(__file__)); X=os.environ.get('KS_SCRATCH') or HERE+'/scratch'
def consts(p1,p2,h=F(1,4)):   # t, L1, s1 with four decimals, below the zone bounds
    P1=F(p1).numerator*S//F(p1).denominator; P2=-(-F(p2).numerator*S//F(p2).denominator)
    t=zones.target(P1,P2); L,s=zones.zones(P1,P2,h); d=lambda x:F(int(x*10**4),10**4)
    return F(int(t*10**8)+2,10**8),d(L),min(d(s),F(999,10000))
def run(p1,p2,out=None,h=F(1,4),L1=None,s1=None,t=None,timeout=60,**kw):
    c=consts(p1,p2,h); t=t or c[0]; L1=c[1] if L1 is None else L1; s1=c[2] if s1 is None else s1
    k=dict(G=256,K0=32,ST=.03,FM=3,GEN=1,CPL=1,TLEV=2,TBR=3000,MAXN=3000000,PROG=0); k.update(kw); n=f'{X}/run{uuid.uuid4().hex[:12]}'
    cmd=[sys.executable,HERE+'/box.py',str(p1),str(p2),str(t),str(L1),str(s1)]+[f'{a}={b}' for a,b in k.items()]+[f'CPP={os.environ.get("KS_SEARCH",X+"/search")}',f'TAB={n}.tab']+([f'OUT={out}'] if out else [])
    try: r=subprocess.run(cmd,capture_output=True,text=True,timeout=timeout); r=r.stdout+r.stderr
    except subprocess.TimeoutExpired as e: r=(e.stdout or b'').decode()+'\nTIMEOUT'
    m=re.findall(r'^(OK|FAIL|STOPPED|\.\.\.) nodes (\d+) .*?open (\d+) ties (\d+) .*?look (\d+) .*?largest ok (\d+)',r,re.M); z=re.search(r'table (\d+)x(\d+)',r); q=re.findall(r'nested tries \d+ ok (\d+)',r)
    if os.path.exists(n+'.tab'): os.remove(n+'.tab')
    if not m: return dict(p1=p1,p2=p2,state='?',log=r[-300:])
    m=m[-1]; H,N=int(z[1]),int(z[2]); lk=int(m[4])
    return dict(p1=p1,p2=p2,state=m[0],nodes=int(m[1]),open=int(m[2]),ties=int(m[3]),nested=int(q[0]) if q else 0,look=lk,entries=H*N,cost=round((H*N*.3+lk*.35)/1000),t=str(t),L1=str(L1),s1=str(s1),log=r)
if __name__=='__main__':
    from concurrent.futures import ThreadPoolExecutor as TP
    iv=[a.split(',') for a in sys.argv[1:] if ',' in a and '=' not in a]; kw=[dict(b.split('=') for b in a.split(';')) for a in sys.argv[1:] if '=' in a] or [{}]
    jobs=[(a,b,k) for a,b in iv for k in kw]
    with TP(5) as ex:
        for j,r in zip(jobs,ex.map(lambda j: run(j[0],j[1],**j[2]),jobs)): r.pop('log',None) if r['state']!='?' else 0; print(j[2],{a:b for a,b in r.items() if a!='log' or r['state']=='?'},flush=True)
