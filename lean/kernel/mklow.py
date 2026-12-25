"""The two boxes for n >= 4k, with the programs of the published proof for 3k < n < 4k (`kernel2`).
S00: signed sums at biases in [.315, 1/3] are nonnegative with probability at least 1/4. C00: biases in [.24, 1/4], target just above 1/4, star zone only.
Usage: KS_SCRATCH=<folder with the binary search> uv run --with numpy --with mpmath python kernel/mklow.py
Writes AK/{Data,Run,Tree}{S00,C00}*.lean and AK/LowRuns.lean; none of it has to be trusted."""
import glob, os, re, sys, tempfile
from fractions import Fraction as F
here = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, here + "/kernel2")
import mkbox as m
par = {"S00": dict(G=128, p1=F(315, 1000), p2=F(1, 3), K0=16, ST=.06, t=F(1, 4), L1=F(-1), s1=F(1, 1000), GEN=1, THREE=1),
       "C00": dict(G=128, s1=F(-1), THREE=0, p1=F(24, 100), p2=F(1, 4), t=F(25000001, 10**8), L1=m.star(F(1, 4))[2], TBR=3000)}
m.par = lambda n: par[n]
with tempfile.TemporaryDirectory() as tmp:
    m.OUT = tmp
    for n in par: m.main(n)
    imports, runs = ["import KSums.Boxes"], []
    for f in sorted(glob.glob(tmp + "/*.lean")):
        b = os.path.basename(f)
        s = re.sub(r"import KSums\.((?:Data|Run|Tree)(?:S00|C00))", r"import AK.\1", open(f).read())
        if b.startswith("Box"):
            imports += re.findall(r"^import AK.*", s, re.M); runs.append(re.search(r"theorem runs.*?\n\n", s, re.S)[0])
        else: open(f"{here}/AK/{b}", "w").write(s.replace("`kernel2/", "`kernel/mklow.py` with `kernel2/"))
    open(f"{here}/AK/LowRuns.lean", "w").write("\n".join(imports) + "\n\n/-! # The tables of the boxes S00 and C00, written by `kernel/mklow.py` -/\n\nnamespace KSums\n\n" + "".join(runs) + "end KSums\n")
