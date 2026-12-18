# Integral Picard lattices, Brauer–Manin obstructions, and orbifold covers of magic square surfaces

[![Verify Lean 4.36.0 Kernel & Evidence](https://github.com/VladimirMynka/magic-squares-paper3-picard-brauer/actions/workflows/verify.yml/badge.svg)](https://github.com/VladimirMynka/magic-squares-paper3-picard-brauer/actions/workflows/verify.yml)

Vladimir Mynka · [ORCID 0009-0007-0538-3716](https://orcid.org/0009-0007-0538-3716) · [aiXiv:2612.04758](https://aixiv.online/abs/2612.04758) · [certXiv:2612.00114](https://certxiv.org/abs/certxiv:2612.00114) · [Interactive workbench](https://magic-squares.mynka.tech/en/lean) · [Umbrella archive](https://github.com/VladimirMynka/magic-squares-lean)

This repository supports Paper 3. The paper combines mathematical proofs, finite Lean certificates and external calculations. Only the Lean directory is declared in `certxiv.json`. The external scripts, input and transcripts are for independent replay. The canonical PDF embeds the nine Lean package files and the four main scripts. The certXiv edition uses this repository and has no attachments. The additional matrix verifier and evidence are repository files.

## Review guide

Start with the [theorem and evidence map](evidence/VERIFICATION_MAP.md).
The [Lean digest](evidence/lean_statements_digest.txt) gives the main definitions
and statements. The complete verbatim signatures are split into
[part 1, 217](evidence/lean_signatures_part1.txt) and
[part 2, 216](evidence/lean_signatures_part2.txt).
The [axiom summary](evidence/axiom_summary.txt) groups the 433 names by
module and exact dependencies. The [records audit](evidence/records_audit.txt),
[Q₂ trace](evidence/q2_trace.txt) and [Galois audit](evidence/galois_action_audit.txt)
give compact entry points to the external evidence.

## What Lean checks

The complete package is in [lean/picard-brauer-cert](lean/picard-brauer-cert), pinned to Lean 4.36.0 with no Mathlib dependency.

* [Picard9of9.lean](lean/picard-brauer-cert/PicardBrauerCert/Picard9of9.lean) checks finite-field arithmetic, encoded traces, polynomial and determinant tests, character totals, record supports and representative equations. Identifying the traces with geometric Frobenius, proving the upper bound and interpreting the splitting curves require the paper. Neither the 426 nor the 222 argument needs Singer's file.
* [BrauerManin.lean](lean/picard-brauer-cert/PicardBrauerCert/BrauerManin.lean) checks the initial lattice character data, cocycle identities, tangent and sign calculations and fixed-space witnesses. The meridian presentation and geometric interpretation of the symbols are proved in the paper. Saturation and the final cohomology upper bounds use the external matrices.
* [MainTheorems.lean](lean/picard-brauer-cert/PicardBrauerCert/MainTheorems.lean) contains five results. `divisorCounts` sums the specified columns to 766, 426 and 424. The 424 rule already subtracts two in character 495. Its identification with the posted cycles requires the separate sign-orbit proof and transcription. `sameInputs` compares the splitting inputs. `rankTable` returns the twelve triples of geometric rank, rational rank and initial cohomology dimension under the character rule. `evaluationSpanOrders` gives the twelve finite span orders 8, 8, 2, 4, 2, 1, 2, 1, 1, 2, 4, 2 used as lower bounds. `fixedSpaceTest` compares 22 witness pairs against the polynomial tables.
* [OrbifoldCovers.lean](lean/picard-brauer-cert/PicardBrauerCert/OrbifoldCovers.lean) checks twelve projected binary exceptional matrices with rank witnesses, `allArrangements`, `dyadicChart`, `oddDivisor` and `AFtwist`. The comparison with meridian rows and the Todd–Coxeter enumeration are external. The fundamental group, irregularity, compact finiteness for the twelve base resolutions, and simultaneous adelic descent on covers use mathematical arguments in the paper.

## Kernel replay

From the repository root run

```bash
(
  set -eo pipefail
  cd lean/picard-brauer-cert
  export LEAN_NUM_THREADS=2
  ulimit -s 8192 &&
  lake clean &&
  lake build &&
  lake env leanchecker PicardBrauerCert.BrauerManin PicardBrauerCert.MainTheorems PicardBrauerCert.OrbifoldCovers PicardBrauerCert.Picard9of9 PicardBrauerCert &&
  lake env lean PicardBrauerCert/AxiomCheck.lean | diff -u ../../evidence/axiom_report.txt -
)
```

[Build and replay](evidence/replay_receipt.txt) and [axiom output](evidence/axiom_report.txt) record the local run. The latter covers 433 declarations. These are local results and make no claim about a new remote CI run.

## External replay

After the kernel build, run from the root with Bash, Node.js 22, GNU C++17,
gzip and the pinned Lake environment. The [replay script](scripts/replay.sh)
uses temporary files, compares the decompressed bytes of every matrix and
the coset table, and diffs every generated transcript. It leaves the
archived inputs intact.

```bash
sha256sum -c evidence/SHA256SUMS
bash scripts/replay.sh
```

To inspect individual checks from the same directory, run

```bash
set -eo pipefail
pkg=lean/picard-brauer-cert
node scripts/records.cjs "$pkg/PicardBrauerCert/Picard9of9.lean" <evidence/Comps.m | diff -u evidence/records.json -
node scripts/records.cjs "$pkg/PicardBrauerCert/Picard9of9.lean" --audit <evidence/Comps.m | diff -u evidence/records_audit.txt -
for name in lean_statements_digest lean_signatures_part{1,2} axiom_summary; do
  node scripts/digests.cjs "$name" | diff -u "evidence/$name.txt" -
done
node scripts/meridians.cjs | diff -u evidence/meridians.txt -
node scripts/verify.cjs | diff -u evidence/verify.txt -
node scripts/verify_galois.cjs | diff -u evidence/galois_action_audit.txt -
node scripts/verify_q2_trace.cjs | diff -u evidence/q2_trace.txt -
(cd "$pkg" && node ../../scripts/orbifold.cjs) | diff -u evidence/orbifold.txt -
```

[verify_q2_trace.cjs](scripts/verify_q2_trace.cjs) reverses each cluster by
prefix conjugation. It compares all 20 responses on each mask with both
the worked table and the archived Q₂ column.
[verify_galois.cjs](scripts/verify_galois.cjs) reconstructs curve signs from
restricted forms and exceptional translations from ratios at triple points.
It checks the transported line equations against Picard9of9.splitLines,
matches curves by mask and ordinal and keeps binary node labels fixed.
It evaluates the actual Lean definitions through `lake env lean --stdin`
and checks signed conjugacy, all eight multiplicities and stability of H
modulo 65536. The separate Smith check bounds each valuation below 16,
so reduction detects membership over the 2-adic integers. Auxiliary 238
uses the general definitions only. The twelve main masks also have
explicit rank theorems.

### Data provenance

[Comps.m](evidence/Comps.m) preserves [Singer's pinned bytes](https://raw.githubusercontent.com/BenSinger2005/A-Geometric-Approach-to-3-x-3-Magic-Squares-of-Squares/558c99945561bc3eb7a07c01c2ce72798b9cfea7/Comps.m) including CRLF. SHA-256 is `2c262f22a83d73d30d3f97483290eaf2ae2ad1f61c099f838403ab78cd4c9d80`. The parser verifies that digest, 948 records, the 416 line records and the remaining 532 supports. [The audit](evidence/records.json) lists all 112 parenthesized factors by one-based record and equation. It preserves those coefficients, checks nonvanishing by their restricted form and rejects duplicate monomials. They occur only in support comparisons. The paper proves why sorting factors, clearing denominators and normalizing an equation's overall sign are valid.

### Matrices and both inclusions

Each mask in [matrices](evidence/matrices) has two gzip-compressed JSON files, including auxiliary mask 238. Use zero-based indices except for signed permutations. Arithmetic is modulo 65536.

* In `T-rows.json.gz`, `raw` contains every equation, including zeros. Each row alternates column and residue, with omitted entries zero. The width is `n`. The outer order is infinity, then the return rows in `arr.ev` order with each triple followed by its exceptional equation. The inner order is `sheets`. Columns are the oriented free `edges`, the plane class, signed curves `cs` and negative exceptional blocks `ns`. The array `C` gives the signed curve responses before sheet multiplication.
* In `T-smith.json.gz`, `H` is the dense trailing basis of L, `sn` its Smith valuations, `u` their sum and `G` the three signed one-based permutations. Each of four `levels` stores j, the basis for J + 2^j L and its valuations. The free rank is `rho`. The entries of `d` subtract u and j times that rank from the four valuation sums.
* [verify.cjs](scripts/verify.cjs) reads the files without importing the generator. It constructs pivots by input combinations, reduces every original row back to zero, checks free unit pivots and compares the resulting bases. It repeats the two inclusions for all four levels, checks the invariant rank by averaging traces and recomputes Smith multiplicities by iterated reduction modulo two. [Output](evidence/verify.txt) gives mask, height, width, log index of L, four log indices and four corrected dimensions. This verifies the algebra given the rows. The access paths, completeness and exceptional weights require the meridian argument in the paper.

### Enumeration

[orbifold.txt](evidence/orbifold.txt) starts with the crossing blocks, followed by mask, projected rank and sign image size. The enumeration is for the projective nine-line arrangement orbifold group on 511, before taking the kernel of the 256-sheet sign map. It uses nine involutions and eight triple commutators, also involutions. The 61 words impose the projective product, the 36 pair relations and the 24 triple centralizations.

[cosets.txt](evidence/cosets.txt) records allocated and surviving vertices after each pass, ending at 665611 and 32768. In [cosets.table.gz](evidence/cosets.table.gz) the header gives generator and word counts. Each word has a length then zero-based generator indices. Each remaining line has a surviving vertex label followed by its 17 neighbors in generator order. The program checks every involution and relator at every surviving vertex. The upper bound uses the replay of the forced merges. The matching lower bound uses the paper's explicit covers.
