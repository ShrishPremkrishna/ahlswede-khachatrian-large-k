#!/bin/bash
# check.sh [record] : clean build of everything against the prebuilt mathlib, then compare definitions, statements and axioms with definitions.txt, parts.txt and final.txt.
# KEEP=1 keeps the files in .out that were built from the same sources (after an interruption). The other settings are those of build.py: LEAN_PACKAGE_DIR, JOBS.
cd "$(dirname "$0")" || exit 1; [ -n "$KEEP" ] || rm -rf .out
python3 - <<'P' || exit 1
import glob, re, sys
files = ["AKAll.lean"] + [f for d in ("KSums", "AK", "Cert") for f in sorted(glob.glob(d + "/**/*.lean", recursive=True))]
word = lambda w: re.compile(r"(?<![A-Za-z_])(?:" + w + r")(?![A-Za-z_])")
FORBIDDEN = word(r"sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|opaque|debug\.[A-Za-z]+|bv_decide|nativeDecide|[a-zA-Z.]*(?:reduceBool|reduceNat|ofReduceBool|ofReduceNat|trustCompiler)")
# Nothing that changes what Lean text means, except the readers of the certificate's texts in three files (they make numbers and trees; the kernel sees the result).
LANGUAGE = word(r"elab|elab_rules|by_elab|macro|macro_rules|syntax|notation3?|infix[lr]?|prefix|postfix|run_(?:cmd|meta|tac|elab)|initialize|d?simproc|csimp|addDecl[A-Za-z]*|modifyEnv|setEnv|instance|local|scoped|(?:builtin_)?(?:term|command|app|do)_elab|(?:builtin_)?(?:term|command|tactic)_parser|(?:app_)?(?:unexpander|delab)|parenthesizer|formatter|binder_predicate|declare_syntax_cat|attribute")
NATIVE = re.compile(r"\+ *native|native *:=")
ATTRIBUTE = re.compile(r"@\[(?!inherit_doc [\w.₀-₉]+\]|reducible\])")   # outside of strings; the certificate's texts contain any characters
READERS, READER = ("KSums/TreeText.lean", "AK/CertText.lean", "AK/PointText.lean"), re.compile(r'elab "|.*prefix order')
OPTION = re.compile(r"set_option (?!(?:maxRecDepth|maxHeartbeats|exponentiation\.threshold|linter\.unusedSectionVars) )")
bad = []
for f in files:
    for i, l in enumerate(open(f), 1):
        why = "forbidden word" if FORBIDDEN.search(l) or NATIVE.search(l) else "changes the language" if ATTRIBUTE.search(re.sub(r'"[^"]*"', "", l)) or LANGUAGE.search(l) and not (f in READERS and READER.match(l)) else "option" if OPTION.search(l) else ""
        if why: bad.append(f"FAIL: {why}: {f}:{i}: {l.strip()[:200]}")
# Every definition of the three statement files is printed by AK/AuditDefs.lean.
printed = open("AK/AuditDefs.lean").read()
for f, ns in (("KSums/Statement.lean", "KSums."), ("AK/Statement.lean", "AK."), ("AK/Printed.lean", "Printed.")):
    for m in re.findall(r"(?m)^(?:@\[.*?\] )?(?:noncomputable )?(?:def|structure|abbrev|inductive|class) (\S+)", open(f).read()):
        if f"#print {ns}{m}\n" not in printed: bad.append(f"FAIL: {ns}{m} of {f} is not in AK/AuditDefs.lean")
if bad: sys.exit("\n".join(bad))
P
python3 build.py || exit 1
if cat .out/AK/Audit*.log | tr '\n' ' ' | grep -oE 'depends on axioms: *\[[^]]*\]' | grep -oE '\[.*\]' | tr -d '[] ' | tr ',' '\n' | grep -vxE 'propext|Classical.choice|Quot.sound'; then echo "FAIL: an axiom that is not standard"; exit 1; fi
for t in AuditDefs:definitions.txt AuditHand:parts.txt AuditAll:final.txt; do
  [ "$1" = record ] && cp .out/AK/${t%:*}.log ${t#*:}
  diff .out/AK/${t%:*}.log ${t#*:} || { echo "FAIL: ${t#*:}"; exit 1; }
done
echo "OK: no errors, no warnings, standard axioms"
