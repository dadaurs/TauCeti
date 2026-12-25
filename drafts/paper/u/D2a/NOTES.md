# D2a notes
Design: generic file `RingTheory/Filtration/DeterminantLine/Adic/Specialization.lean` (Filtration.detLineAdicMap F A' : detLine -> AdicDet of base change;
refine invariance; tower iff `..._eq_iff`), plus `Ideal.Filtration.baseChange` def; then `WittVector/DeterminantLine/Canonical.lean`
with halg-style instances ([Algebra (W A) (W K)] (halg : algebraMap = WittVector.map φ)); refl/symm/trans, eq, baseChange, of_refines, of_isVCover.
Refined design (4 files):
 1 RingTheory/Filtration/BaseChange/Basic.lean : Ideal.Filtration.baseChange (A') + baseChange_N
 2 RingTheory/Filtration/DeterminantLine/Adic/Algebra.lean : def detLineBaseChangeAdicEquiv F A' hA' h0 hh : (A'/IA') ⊗ detLine ≃ AdicDet(A'⊗M);
   refine lemma; tower T: ∃ Φ semilinear injective, F'.Λ_D(1⊗β(1⊗x)) = Φ(F.Λ_C(1⊗x)) for C→D flat (D=C ok), F' over B; Demazure abbrev.
 3 RingTheory/RingHom/VCover/PerfectField.lean : (D) flat module elements detected at perfect fields; (V) descent of elements with compatibility at perfect fields;
   (L) A→K extends to B_k→K' for pi v-cover
 4 WittVector/DeterminantLine/Canonical.lean. Descent is done ELEMENTWISE: relation "y canonical value of x"; unique; exists by V; then build LinearEquiv.
files 1,2 in tree and build. 3 draft: PF.lean
file 3 in tree, builds. 4: draft Can.lean
QUIRK: in 'variable' commands write (WittVector p A), not the local notation 𝕎 A (silently becomes sorry)
Can.lean: definition, refl/symm/trans, of_refines, Witt tower lemma exists_adicDet_map done; next base change, uniqueness, lemma C (rTensor_eq), descent
Can.lean complete, no sorry; remaining: polish (docs, split long proofs), move to tree, lint, axioms, CHANGES.md
all 4 files in tree; polish/lint left
DONE: 4 files in tree, built, linted (lint.lean), axioms standard. CHANGES.md updated.
DEFERRED (existing files, not edited):
* Filtration/Demazure/BaseChange.lean: define DemazureFiltration.baseChange through Ideal.Filtration.baseChange (toFiltration := F.toFiltration.baseChange A').
* Perfect/PointModule/VCover.lean: eq_of_forall_isField / existsUnique_restrict_eq repeat the argument of Module.Flat.eq_of_forall_perfectField_one_tmul_eq; could use it.
* WittVector/ExactType.lean: private map_span_p is Ideal.map_span_natCast.
REPAIR ROUND (review findings Q3 etc.): backups of the 4 files in u/D2a/fix/bak. New files: Flat/Reduced/PerfectField.lean (moved detection lemma),
RingHom/VCover/PerfectRefinement.lean (v-cover refined by p-radical maps to perfect rings, used by PerfectField.lean and Canonical.lean).
REPAIR ROUND DONE: all 9 findings fixed, 6 files build, lint + interface checks in u/D2a/fix/lint.lean, CHANGES.md updated.
