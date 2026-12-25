#!/bin/bash
# second-kernel.sh : after check.sh, two kernels written independently of Lean's read the final theorems with everything they use, mathlib included.
# leanexport, con-leche and nanoda_bin come with the Lean toolchain. The first run also compares with Challenge.lean, which states the theorems from the statement files alone.
cd "$(dirname "$0")" || exit 1; P=$(cd "${LEAN_PACKAGE_DIR:-.lake/packages}" && pwd) || exit 1; export PATH=$HOME/.elan/toolchains/$(sed 's|/|--|;s|:|---|' lean-toolchain)/bin:$PATH
[ -f .out/AK/AuditAll.olean ] || { echo "FAIL: run check.sh first"; exit 1; }
LP=$PWD/.out; for d in "$P"/*/; do LP=$LP:$d.lake/build/lib/lean; done; O=.out/second; mkdir -p $O/ch
C="AK.starLarge AK.exactThree AK.stable AK.bitGapAll AK.exactTwoFourAll AK.largestBelowAll AK.akLargeAll"
C="$C AK.low_le_half AK.side_pos AK.side_unique AK.compl_famH_few AK.compl_famH_many AK.compl_famH_wins AK.admitted_compl AK.star_compl AK.star_attained AK.card_star AK.star_least AK.Q_side AK.Q_iff AK.side_iff_Q AK.card_lt_of_wins AK.wins_neg AK.wins_pos AK.five_neg AK.five_pos AK.wins_centred AK.least_total_zero AK.ak_iff AK.ak_mirror"   # AK/Remarks.lean
C="$C AK.largest_converse AK.admitted_Q Printed.conj1_of_AKAt Printed.conj1_large"   # AK/PrintedProof.lean
LEAN_PATH=$LP lean -o $O/ch/Challenge.olean Challenge.lean > /dev/null && LEAN_PATH=$O/ch:$LP leanexport Challenge -- $C > $O/challenge.ndjson && LEAN_PATH=$LP leanexport AK.AuditAll -- $C > $O/all.ndjson || { echo "FAIL: export"; exit 1; }
ls -l $O/all.ndjson | awk '{printf "export: %.1f GB\n", $5 / 1e9}'
con-leche --jobs=${JOBS:-2} --compare $O/challenge.ndjson $O/all.ndjson 2>&1 | tee $O/first.txt; [ ${PIPESTATUS[0]} = 0 ] || { echo "FAIL: con-leche"; exit 1; }
for t in $C; do grep -qF "theorem $t justified by the solution" $O/first.txt || { echo "FAIL: con-leche did not compare $t"; exit 1; }; done   # an empty challenge would be accepted
echo "{\"export_file_path\": \"$PWD/$O/all.ndjson\", \"use_stdin\": false, \"permitted_axioms\": [\"propext\",\"Classical.choice\",\"Quot.sound\"], \"unpermitted_axiom_hard_error\": true, \"nat_extension\": true, \"string_extension\": true, \"num_threads\": ${JOBS:-2}}" > $O/nanoda.json
nanoda_bin $O/nanoda.json || { echo "FAIL: nanoda"; exit 1; }
rm -rf $O; echo "OK: both kernels accept, and these are the statements of Challenge.lean: $C"
