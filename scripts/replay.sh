#!/usr/bin/env bash
# Run at repository root after the pinned Lean build.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
pkg=lean/picard-brauer-cert
records=(node scripts/records.cjs "$pkg/PicardBrauerCert/Picard9of9.lean")
"${records[@]}" <evidence/Comps.m | diff -u evidence/records.json -
"${records[@]}" --audit <evidence/Comps.m | diff -u evidence/records_audit.txt -
for name in lean_statements_digest lean_signatures_part{1,2} axiom_summary; do
  node scripts/digests.cjs "$name" | diff -u "evidence/$name.txt" -
done
echo 'Records and Lean digests match'
MATRIX_DIR="$tmp" node scripts/meridians.cjs | diff -u evidence/meridians.txt -
for file in evidence/matrices/*.json.gz; do
  gzip -dc "$file" > "$tmp/reference"
  gzip -dc "$tmp/${file##*/}" | cmp "$tmp/reference" -
done
node scripts/verify.cjs | diff -u evidence/verify.txt -
node scripts/verify_galois.cjs | diff -u evidence/galois_action_audit.txt -
node scripts/verify_q2_trace.cjs | diff -u evidence/q2_trace.txt -
echo 'Meridian matrices, Smith forms, Galois action and Q2 trace match'
(cd "$pkg" && node ../../scripts/orbifold.cjs) | diff -u evidence/orbifold.txt -
g++ -std=c++17 -O3 scripts/cosets.cpp -o "$tmp/cosets"
node scripts/orbifold.cjs wires | COSET_TABLE="$tmp/table" "$tmp/cosets" >"$tmp/log" 2>&1
diff -u evidence/cosets.txt "$tmp/log"
gzip -dc evidence/cosets.table.gz | cmp "$tmp/table" -
echo 'Orbifold projections, coset log and table match'
