# make.py NAME ... : searches boxes of boxes.txt and writes their Lean files to ../Cert; `make.py all` for all of them; `make.py closed` writes ../AK/ClosedAll.lean from the files ../Cert/B*.lean.
# Needs Python with numpy and mpmath, and a C++ compiler (c++). KS_SCRATCH: folder for the program and the trees (default: scratch, beside this file). A box takes from seconds to some minutes.
import sys,os,subprocess,json,re
HERE=os.path.dirname(os.path.abspath(__file__)); X=os.environ.setdefault('KS_SCRATCH',HERE+'/scratch'); os.makedirs(X,exist_ok=True); OUT=os.environ.get('CERT',HERE+'/../Cert'); os.makedirs(OUT,exist_ok=True)
BOX={l.split()[0]:l.split()[1:] for l in open(HERE+'/boxes.txt') if l.strip() and l[0]!='#'}
OPT='REL=0 RR=.05 CAPR=.15 MAXN=1000000000 TMAX=3000'.split()
IV=OPT+['TBR=3000','RACE=12','POL=.05:0:.15,.05:.1:.15,.05:0:.25,.05:0:.08,.05:.1:.25,.02:0:.15,.1:0:.15']
PT=OPT+['FIVE=0','TBR=60000','RACE=28','POL=.05:0:.15,.05:.1:.15,.05:0:.25,.05:0:.08,.4:0:.15']
def one(n):
    a,b,m,G,FM,K0,ST=BOX[n]; exe=X+'/search'
    if not os.path.exists(exe) or os.path.getmtime(exe)<os.path.getmtime(HERE+'/search.cpp'): subprocess.run(['c++','-O3','-std=c++17','-o',exe,HERE+'/search.cpp'],check=True)
    pk=f'{X}/{n}.pkl'; t=[f'G={G}',f'FM={FM}',f'K0={K0}',f'ST={ST}']
    r=subprocess.run([sys.executable,HERE+'/zb.py']+(['point'] if n=='P' else [a,b])+t+(PT if n=='P' else IV+[f'FIVE={int(m=="0")}']),capture_output=True,text=True,env=dict(os.environ,OUTF=pk,KS_SEARCH=exe)); q=json.loads(r.stdout)
    if q['state']!='OK': sys.exit(f'{n}: {q}')
    print(n,{k:q[k] for k in ('nodes','ties','look','entries')}); r=subprocess.run([sys.executable,HERE+'/mklean.py',pk,n,OUT,m],capture_output=True,text=True)
    if r.returncode: sys.exit(r.stderr[-2000:]+r.stdout[-2000:])
    print(r.stdout.strip(),flush=True)
def closed():
    S=1<<40; E={}
    for n in BOX: q=re.search(r'BoxOK (\d+) (\d+) (\d)',open(f'{OUT}/B{n}.lean').read()); E[n]=tuple(map(int,q.groups()))
    def chain(m):
        l=sorted((E[n],n) for n in BOX if E[n][2]==m); o=''
        for (e,n),(f,_) in zip(l,l[1:]): assert f[0]<=e[1]; o+=f'(Chain.cons box{n} (by decide) '
        return o+f'(Chain.one box{l[-1][1]})'+')'*(len(l)-1),l[0][0][0],l[-1][0][1]
    c=[chain(m) for m in (0,1,2)]; assert 3*c[0][1]<=S and 2*S<=5*c[0][2] and 5*c[1][1]<=2*S<=5*c[1][2] and 5*c[2][1]<=2*S and S<=2*c[2][2]
    ar=' '.join(f'(by norm_num [SS])' for _ in range(6))
    open(HERE+'/../AK/ClosedAll.lean','w').write(''.join(f'import Cert.B{n}\n' for n in BOX)+f'''
/-!
# The computation, put together

{len(BOX)-1} boxes cover the biases from `1/3` to `1/2`, and one more is the point `2/5`. Written by `kernel/make.py closed`.
-/

namespace AK

open KSums

/-- Biases between `1/3` and `2/5`. -/
theorem chain0 : Chain 0 {c[0][1]} {c[0][2]} :=
  {c[0][0]}

/-- The bias `2/5`. -/
theorem chain1 : Chain 1 {c[1][1]} {c[1][2]} :=
  {c[1][0]}

/-- Biases between `2/5` and `1/2`. -/
theorem chain2 : Chain 2 {c[2][1]} {c[2][2]} :=
  {c[2][0]}

/-- **What the computation gives**: at every bias in `(1/3, 1/2)` every list of weights has probability above the claimed minimum with a fixed room, or lies in
the zone of an admitted family. -/
theorem closed : Closed :=
  closed_of_chains chain0 chain1 chain2 {ar}

end AK
''')
if __name__=='__main__':
    for n in (list(BOX) if sys.argv[1:]==['all'] else sys.argv[1:]): closed() if n=='closed' else one(n)
