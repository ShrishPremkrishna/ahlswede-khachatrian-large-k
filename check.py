"""Checks of the numbers in paper/ak.tex against the Lean files, and of small computations in the text.
Not needed for the proof. Run: python3 check.py"""
import re
from fractions import Fraction as F
from itertools import combinations
from math import ceil, comb, sqrt
from pathlib import Path

here = Path(__file__).resolve().parent
lean = here / 'lean'
tex = (here / 'paper' / 'ak.tex').read_text()
C = lambda n, k: comb(n, k) if 0 <= k <= n else 0

KINDS = {'S': (1, {1}), 'A': (3, {0}), 'T': (3, {2, 3}), 'M': (5, {0, 1}), 'P': (5, {3, 4, 5}), 'Z': (2, {0})}
f = {t: (lambda p, j=j, R=R: sum(comb(j, r) * p**r * (1 - p) ** (j - r) for r in R)) for t, (j, R) in KINDS.items()}


def size(t, n, k):
    j, R = KINDS[t]
    return sum(comb(j, r) * C(n - j, k - r) for r in R)


def admitted(n, k):
    if 3 * k < n:
        return 'SA'
    if n == 3 * k:
        return 'S'
    return 'TMZ' if 5 * k < 2 * n else 'TZ' if 5 * k == 2 * n else 'TPZ'


def mu(n, k):
    """The right side of (1.3)."""
    T = lambda t: size(t, n, k)
    if 3 * k < n:
        return min(T('A'), T('S'))
    if n == 3 * k:
        return T('S')
    return min(T('M'), T('T')) if 5 * k < 2 * n else T('T') if 5 * k == 2 * n else min(T('P'), T('Z'))


side = lambda n, k, s: -(-n * s // k) - 1
H = lambda n, k, s: sum(C(side(n, k, s), i) * C(n - side(n, k, s), k - i) for i in range(s, k + 1))
best = lambda n, k: max(H(n, k, s) for s in range(1, k + 1))

# --- Table 1 and the families H_s -------------------------------------------------------------------------------------
for n in range(3, 14):
    for k in range(1, n):
        sets = list(combinations(range(n), k))
        for j, R in KINDS.values():
            if j <= n:
                assert sum(sum(i < j for i in S) in R for S in sets) == sum(comb(j, r) * C(n - j, k - r) for r in R)
        for s in range(1, k + 1):
            a = side(n, k, s)
            assert a >= 1 and a * k < n * s <= (a + 1) * k
            x = [-(n - a)] * a + [a] * (n - a)
            for S in sets:  # Lemma 3.2 (i)
                assert (sum(x[i] for i in S) >= 0) == (sum(i < a for i in S) <= s - 1)
for k in range(3, 41):  # the conjectured maximum is (1.3), also for small k, and Lemma 3.3
    for n in range(k + 1, 5 * k + 2):
        assert best(n, k) == best(n, n - k)
        if 2 * k < n < 4 * k:
            assert best(n, k) == comb(n, k) - mu(n, k) and all(mu(n, k) <= size(t, n, k) for t in admitted(n, k)), (n, k)
        elif n >= 4 * k:
            assert best(n, k) == C(n - 1, k)

# --- Lemma 4.1, condition (Q) -----------------------------------------------------------------------------------------
def Q(j, R, n, k):
    th = lambda d, e: F(k - e, n - j - k + d)
    lose = [e for e in range(j + 1) if e not in R]
    return all(any(e <= j - d and (e == j - d or e >= th(d, e) * (j - d)) for e in lose) and any(e <= j - d and e <= th(d, e) * (j - d) for e in lose) for d in R if d <= j)


count = 0
for k in range(6, 24):
    for n in range(2 * k, 6 * k):
        for t in 'STP':
            assert Q(*KINDS[t], n, k)
        assert n > 3 * k or Q(*KINDS['Z'], n, k) and Q(*KINDS['M'], n, k)
        assert n > 4 * k or Q(*KINDS['A'], n, k)
        for s in range(1, k + 1):
            if side(n, k, s) < n - k:
                assert Q(side(n, k, s), set(range(s)), n, k)
                count += 1
for k in range(1, 15):  # Lemma 4.1 (i), both directions
    for n in range(2 * k, 6 * k):
        for s in range(1, k + 1):
            for j in range(s - 1, n - k):
                assert Q(j, set(range(s)), n, k) == (n * s <= (j + 1) * k), (n, k, s, j)
print('Lemma 4.1:', count, 'families H_s')

# --- the numbers in the introduction ----------------------------------------------------------------------------------
def root(g, lo, hi):
    for _ in range(80):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if (g(mid) > 0) == (g(lo) > 0) else (lo, mid)
    return lo


p1, p2, p3 = root(lambda p: f['T'](p) - f['M'](p), 1 / 3, 2 / 5), root(lambda p: f['P'](p) - f['Z'](p), 2 / 5, 1 / 2), root(lambda p: p - (1 - p) ** 3, .25, 1 / 3)
for p, a, b in ((p1, '0.395263', '2.529958'), (p2, '0.414508', '2.412495')):
    assert f'{int(p * 1e6) / 1e6:.6f}' == a and f'{int(1e6 / p) / 1e6:.6f}' == b and a in tex and b in tex
assert f['T'](F(2, 5)) == F(44, 125) < f['Z'](F(2, 5))
near = lambda x, y: abs(x - y) < 6e-5
for t, x, y in (('P', 2.5, .31744), ('M', 2.5, .33696), ('T', 2.5, .352), ('T', 3, .25926), ('A', 3, .2963), ('S', 3, .33333), ('Z', 2, .25), ('Z', 2.4125, .3428), ('T', 2.53, .3452), ('S', 3.1479, .31767)):
    assert near(f[t](1 / x), y) and re.search(rf'\({x:g},{y:g}\)'.replace('0.', '0?.').replace('.', r'\.').replace(r'0?\.', '0?[.]'), tex), (t, x, y)

# --- Lemma 5.2, and the zones for s = 0 -------------------------------------------------------------------------------
grid = lambda a, b: [a + (b - a) * i / 4000 for i in range(4001)]
assert all(f['T'](p) + 1 / 200 <= f['Z'](p) for p in grid(1 / 3, 2 / 5))
assert all(f['P'](p) + 1 / 200 <= f['T'](p) for p in grid(2 / 5, 21 / 50))
assert all(f['Z'](p) + 1 / 200 <= f['T'](p) for p in grid(21 / 50, 1 / 2))
for t, sign, gain, lo, hi in (('T', 1, 1, 1 / 3, p1), ('T', 1, 1, 2 / 5, 2 / 5), ('M', -1, 2, p1, 2 / 5), ('P', 1, 2, 2 / 5, p2), ('Z', -1, 1, p2, 1 / 2)):
    j, R = KINDS[t]
    for p in grid(lo, hi):
        b = p / (1 - p)
        off = lambda r: sign * (r / j - p)
        theta, lam = min(off(r) for r in R), -off(gain)
        assert theta > 0 and b * theta - lam > 0 and b * (1 + b) / 2 * sqrt(f[t](p) / (comb(j, gain) * p**gain * (1 - p) ** (j - gain))) < .71
assert all(f['Z'](p) < .3 and min(f['T'](p), f['P'](p)) > .4 for p in grid(1 / 2.1, 1 / 2))

# --- Section 8: small constants ---------------------------------------------------------------------------------------
assert F(6, 19) < p3  # a star is smaller than a family of kind A for n >= 19k/6
for k in range(1, 30):
    n = 4 * k**3 + 3 * k**2
    assert 2 * C(n - 2 * k * k, k - 1) >= C(n - 1, k - 1) and 2 * (k - 1) * (2 * k * k - 1) <= n - k + 1

# --- the certificate --------------------------------------------------------------------------------------------------
SS = 2**40
boxes = {}
for line in (lean / 'kernel' / 'boxes.txt').read_text().splitlines():
    if line and line[0] in 'CP':
        name, a, b, *_ = line.split()
        text = (lean / 'Cert' / f'D{name}.lean').read_text()
        q1, q2 = (int(re.search(rf'p{c} := (\d+)', text)[1]) for c in '₁₂')
        assert abs(q1 - F(a) * SS) < 64 and abs(q2 - F(b) * SS) < 64, name
        boxes[name] = q1, q2
order = [boxes[f'C{i:02}'] for i in range(1, 31)]
assert len(boxes) == 31 and 3 * order[0][0] <= SS and SS <= 2 * order[-1][1]
assert all(order[i][1] >= order[i + 1][0] for i in range(29))
shown = re.search(r'label\{eq:boxes\}(.*?)\\end\{gathered\}', tex, re.S)[1].replace('\\begin{gathered}', '').replace('\\\\', '')
ends = []
for w in shown.split(','):
    w = w.replace('\\', ' ').strip(' .\n')
    w = w.replace('dots', '').strip()
    m = re.fullmatch(r'tfrac(\d)(\d)', w)
    ends.append(F(int(m[1]), int(m[2])) if m else F('0.' + w))
assert len(ends) == 31
for i, (q1, q2) in enumerate(order):
    assert abs(q1 / SS - ends[i]) < 1.1e-6 and abs(q2 / SS - ends[i + 1]) < 1.1e-6, i
assert abs(order[11][1] / SS - p1) < 64 / SS and abs(order[18][1] / SS - p2) < 64 / SS
cert = {q.name: q.read_text() for q in (lean / 'Cert').glob('*.lean')}
number = lambda kind, start: sum(len(re.findall(rf': {kind} :=', t)) for name, t in cert.items() if name.startswith(start))
assert [number('PB', 'TC'), number('PZ', 'TC'), number('PB', 'TP'), number('PZ', 'TP')] == [1719, 0, 194, 212]
assert '$1719$ homogeneous' in tex and '$194$ problems' in tex and '$212$ of the second type' in tex
rows = [[c.strip().replace(',', '') for c in line.split('|')[1:-1]] for line in (lean / 'BOXES.md').read_text().splitlines() if re.match(r'\| (C\d\d|P|all) ', line)]
assert len(rows) == 32
total = {i: sum(int(r[i]) for r in rows[:-1]) for i in (7, 9)}
assert all(int(rows[-1][i]) == total[i] for i in total) and f'${total[7]}$ nodes' in tex and round(total[9] / 1e6) == 21 and 'about $21$ million' in tex
assert 1 / 3 < int(rows[-2][9]) / total[9] < .4
size_mb = sum(len(t.encode()) for t in cert.values()) / 1e6
assert round(size_mb) == 5
low = (lean / 'STATE.md').read_text()
assert '30,612' in low and '$30612$ nodes' in tex and '| 324 |' in low and '$324$ nodes' in tex
print('certificate:', len(boxes), 'boxes,', total[7], 'nodes,', total[9], 'lookups, %.1f MB' % size_mb)

# --- the Lean names in the paper and in claims.md ---------------------------------------------------------------------
commit = re.search(r'at commit \\texttt\{(\w+)\}', tex)[1]
assert re.search(r'"rev": "' + commit, (lean / 'lake-manifest.json').read_text())
files = [q for d in ('.', 'AK', 'KSums') for q in (lean / d).glob('*.lean')]
declared = {q.stem for q in files}
for q in files:
    text = q.read_text()
    declared |= {n.split('.')[-1] for n in re.findall(r'(?m)^(?:private |noncomputable )*(?:theorem|lemma|def|structure) (\S+)', text)}
final = (lean / 'final.txt').read_text()
for statement, theorem in re.findall(r'& \\texttt\{([^}]*)\} & \\texttt\{([^}]*)\}\\\\', tex):
    assert re.search(rf'AK\.{theorem} : .*AK\.{re.escape(statement.split(" ")[0])}', final), theorem
names = {n.replace('\\_', '_').split('.')[-1].split(' ')[0] for n in re.findall(r'\\texttt\{([^}]*)\}', tex) if not re.search(r'\.(lean|md|sh)$|^[0-9a-f]{10}$', n)}
names |= {n.split('.')[-1] for n in re.findall(r'`([A-Za-z][\w.₁₂]*)`', (here / 'claims.md').read_text()) if not n.endswith(('.py', '.md', '.txt'))}
missing = names - declared - {'AK', 'KSums', 'Cert', 'lean', 'propext', 'choice', 'sound', 'decide', 'native_decide', 'con-leche', 'nanoda'}
assert not missing, missing
print('Lean names found:', len(names))
print('all checks passed')
