# Paper 3 — Integral Picard lattices, Brauer--Manin obstructions, and orbifold covers of magic square surfaces

**Author:** Vladimir Mynka ([ORCID: 0009-0007-0538-3716](https://orcid.org/0009-0007-0538-3716))  
**Preprint:** [aiXiv:2612.04758](https://aixiv.online/abs/2612.04758)  
**Interactive Lean 4 Proof Workbench:** [https://magic-squares.mynka.tech/en/lean](https://magic-squares.mynka.tech/en/lean) ([Русская версия](https://magic-squares.ru.mynka.tech/ru/lean))  
**Full Six-Paper Archive:** [VladimirMynka/magic-squares-lean](https://github.com/VladimirMynka/magic-squares-lean)

This focused verification repository contains the **zero-Mathlib Lean 4.36.0** certificate package (`lean/picard-brauer-cert/`, **433 public theorems**) for Paper 3 of the six-paper magic-squares series, proving unconditionally that the nine-square magic surface has geometric Picard number 426 and rational Picard number 222, computing integral Picard saturations and algebraic Brauer groups across all 12 types with $\ge 7$ roots, and proving $q(\widetilde{W}) = 0$ for every finite orbifold cover.

## Contents (`lean/picard-brauer-cert/`)
- `PicardBrauerCert/Picard9of9.lean` — local determinant comparison at 3 proving $\rho_{\overline{\mathbb{Q}}}(X) = 426$, $\rho_{\mathbb{Q}}(X) = 222$, and locating the two missing curve classes beyond rank 424
- `PicardBrauerCert/BrauerManin.lean` — integral meridian saturation, explicit generators of $\operatorname{Br}_1(X)/\operatorname{Br}(\mathbb{Q})$ across all 12 types, and restricted adeles orthogonal to all compact Brauer classes
- `PicardBrauerCert/OrbifoldCovers.lean` — orbifold fundamental groups, finite quasi-étale covers, irregularity $q(\widetilde{W}) = 0$, and Todd–Coxeter / character-table certificates
- `PicardBrauerCert/MainTheorems.lean` — top-level theorem exports
- `PicardBrauerCert/AxiomCheck.lean` — `#print axioms` audit (standard kernel axioms only, zero `sorry`, zero `native_decide`, zero custom axioms)

## Independent Replay (Lean 4.36.0)
```bash
cd lean/picard-brauer-cert
lake build
lake env leanchecker PicardBrauerCert
lake env lean PicardBrauerCert/AxiomCheck.lean
```
