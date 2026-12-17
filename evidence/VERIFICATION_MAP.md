# Paper 3 verification map

Use the TeX labels and section titles below. The package under
`lean/picard-brauer-cert/PicardBrauerCert/` has no Mathlib dependency.
TCB-0 concerns Lean kernel replay only. The 433 results and their hypotheses
are transcribed in [part 1](lean_signatures_part1.txt) and
[part 2](lean_signatures_part2.txt). See the [definitions](lean_statements_digest.txt),
[axiom counts](axiom_summary.txt) and [full report](axiom_report.txt).
AxiomCheck.lean queries dependencies. It adds no geometric implications.

Module abbreviations are P (Picard9of9, namespace PicardBrauerCert.Picard),
B (BrauerManin, PicardBrauerCert.Brauer), M (MainTheorems, PicardBrauerCert)
and O (OrbifoldCovers, Wave4K). Unless parameters are mentioned, these are
closed computations on the supplied data. Scripts are under `scripts/`.
Evidence paths are relative to this file. All external comparisons run via
`bash scripts/replay.sh` from the root after the build.

## th:geom — geometric rank 426 and rational rank 222

* The unnamed deck-character lemma treats even R contained in T, with
  the empty character separate. P.arrangement, hodge and orbits check
  incidences, dimension sums and representative coverage. Blowups, the
  double-plane formulas, exceptional contributions and descent are prose.
  P.lineCertificates and centreEquations check polynomial data. The paper
  constructs the splitting curves and proves independence.
* P.fieldCheck, bits8_*, bits14_*, bits17_*, their part and total theorems
  and all trI_J declarations certify the encoded field computations.
  P.signs, sufficient and allPolynomials check the determinant choices,
  data lengths and Newton identities. The trace formula, good reduction,
  the geometric determinant argument and completeness of the cyclotomic
  tests are proved in the upper-bound section.
* **lem:skew** assumes two good primes different from 3, common even
  noncyclotomic degree and different valuation parities for the products
  at plus and minus the prime. The skew-pairing argument is prose.
  P.twoPrimes checks testNC and mismatch for the listed pairs.
  P.onePrime handles the listed even residual degrees.
* P.ledger and characterRanks sum the specified dimensions. M.divisorCounts
  adds columns. M.sameInputs equates the splitting lists after square-class
  conversion. B.boundary, splittingFields and rankT for each T below check
  initial characters and fixed traces. M.rankTable reads off the twelve
  triples, including initial cohomology dimensions. Neither Picard rank
  needs Comps.m or a saturation calculation.

## prop:posted — one reduced cycle per record, plus the exceptional classes

M.divisorCounts gets 424 because P.charRow **already subtracts two at
495**. This subtraction is an input. P.outsideCentre checks the 532
encoded parity unions. P.recordEquations checks substitutions on the ten
encoded representatives. P.fourSupport and sixSupport check the missing
directions and conic data. The projection, sign sums, cycle multiplicities,
upper bound and attainment in “The posted cycles” justify the subtraction
and identify the two missing conics.

`records.cjs` reads [Comps.m](Comps.m) and P. It checks the digest,
33 line orbits, ten further selected orbits (192 records), representative
coefficients and all 532 unions. See [records.json](records.json) and
[records_audit.txt](records_audit.txt). The 112 binomials survive parsing
apart from whitespace. Their monomials enter support tests only.

## th:arith — integral lattice, algebraic Brauer quotient and weak approximation

T ranges over 511, 495, 383, 510, 382, 351, 367, 319, 381, 506, 494, 254.
Here rankT and nodesT mean the literal suffixes, for example B.rank511
and O.nodes511. Auxiliary 238 has neither theorem.

* B.signCocycle assumes a negative generator and the commutation identity.
  B.signQuotient and basisCocycles check parity and sign representatives.
  B.permCocycle assumes the cocycle, stabilizer vanishing, transport and
  product identities in its signature. B.stabilizer uses e=e+e and e=2x.
  These concern the starting lattice. The paper proves simple connectivity,
  orthogonal lifting, odd saturation and the residue criterion.
* **lem:sign** fixes the relative axes of 6o and 6p using the specified
  initial meridians. The intersection and orientation proof is in prose.
  `meridians.cjs` checks isolating intervals, Gram integrality and stability
  with those conventions. [meridians.txt](meridians.txt) and
  [matrices/](matrices/) include the auxiliary calculation. For the worked
  Q2 transport, `verify_q2_trace.cjs` checks both full response columns by
  prefix conjugation, including the gap slides. See [q2_trace.txt](q2_trace.txt).
* For each T, `verify.cjs` checks both inclusions from T-rows.json.gz,
  the trailing basis H and four levels in T-smith.json.gz, and Smith
  multiplicities modulo 65536. See [verify.txt](verify.txt).
  `verify_galois.cjs` derives signs and node translations, checks raw
  trailing coordinates and lattice preservation, and compares with B.act
  after the explicit coordinate permutation. It also checks transported lines against P.splitLines and evaluates B.row on 238.
  See [galois_action_audit.txt](galois_action_audit.txt). The paper supplies
  van Kampen, the precision argument, duality and the passage to H¹.
* The unnamed **five-algebra proposition** uses B.ruling and normMult
  (integer identities), tangents, lower and M.evaluationSpanOrders.
  The latter are span orders for the supplied signs. Extension to Azumaya
  classes, evaluation as local invariants, independence, equality with
  the upper bounds and the weak approximation argument are prose.

## th:open — compact finiteness and the restricted open condition

B.noFixed checks distinct primes and nonzero evaluations after stripping
the specified factors. M.fixedSpaceTest links the 22 pairs to P.appendix
and P.split. Kummer, the integral fixed-space deduction, perturbation,
the torus argument for the distinct nonzero locus and the real connected
component assertion are prose. No additional script certifies adelic points.

## th:covers — fundamental group, irregularity, twists and common adeles

* O.nodesT checks **supplied** binary rows and packed rank witnesses via
  O.check, including equal block parities and increasing pivot bits.
  `orbifold.cjs` recomputes projected rows from the meridian generator
  and checks equality of binary spans with the Lean literals, allowing
  different bases. It also counts sign images. See [orbifold.txt](orbifold.txt).
  The geometric identification with exceptional divisibility is prose.
* O.allArrangements checks finite geometry. O.dyadicChart uses the eight
  residues 1 modulo 4 modulo 32. O.oddDivisor assumes 2a=(2k+1)b.
  O.AFtwist checks the displayed integer identities. Local charts, lifting,
  Hilbert symbols and the interpretation of the AF witness are prose.
* The wires from `orbifold.cjs` feed `cosets.cpp` on 511. The forced merges
  and final table are replayed in [cosets.txt](cosets.txt) and
  [cosets.table.gz](cosets.table.gz). The presentation, lower bound by
  covers, deletion argument and irregularity calculation are prose.
* **lem:localcurve** assumes a smooth projective geometrically integral
  variety over Q_p with a rational point, vanishing geometric first
  p-adic cohomology and a smooth geometrically integral projective curve
  through that point. Local duality, the relative cohomology argument and
  Bloch–Kato comparison are prose. Bright–Newton uniformity, Bertini,
  reciprocity and functoriality give the simultaneous adelic conclusion.

The supplementary braid-free comparisons in “Independent checks and the
upper bounds” are outside this package and are not inputs to the replay.
