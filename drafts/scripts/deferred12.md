P2
The mathematics is correct and complete for P2. The two issues are docstring text only; no Lean code needs to change.

CORRECTNESS
- `lake build` of both modules succeeds. Elaborating each file directly gives no errors or warnings. Batteries `#lint` on scratch copies of both files finds 0 errors.
- The three public declarations depend only on propext, Classical.choice and Quot.sound. There is no sorry, set_option, change/show or line over 100 characters, and every proof is under 50 lines.
- The main statement is the one asked for. The filter on k is outside the quantifiers over c, P and q, so the bound does not depend on c or on the degree. The equation `mk P = a^k * b^c` always has a solution (every class is represented), so the statement is not vacuous. IsAmple and IsSemiample are the usual definitions of the branch.
- "Proper with an ample class" covers the projective case. The globally generated case follows through `IsGloballyGenerated.isSemiample`.
- The hypotheses shown by `#check` are exactly those reported; none is hidden.
- The proof follows P.2 of the plan: descending induction from `exists_subsingleton_cohomology`, then induction on c, then remainders modulo r.

GUIDELINES
- Q1/Q2: I searched HEAD and refs/upstream/main (Cohomology/Ample, LineBundle/GlobalGeneration including the new Evaluation.lean, Semiample, ProjectiveMap) and found no existing version of the three public results or of the private helpers. Existing API is reused where it exists: Serre vanishing, `subsingleton_cohomology_tensor_free`, `exists_finset_iSup_nonvanishingLocus_eq_top`, `epi_freeHomEquiv_symm_of_iSup_nonvanishingLocus_eq_top`.
- Q3: the counterexamples in the P2 notes are adequate for the main theorem. The notes give none for `[CompactSpace X]` in the two lemmas of GlobalGeneration/Finite.lean, and the PR text needs one. For the first: take the disjoint union of P^n_k over n ≥ 1 with O(1) on each component. It is globally generated but not by finitely many sections. For the second: take F = B on the same scheme.
- Q4 and Q5 are fine. Naming, namespaces and the split into two files are fine. Compare with AmpleUniform.lean: the two theorems are independent (free restriction to a divisor there, semiample twists here), and what can be shared is shared.

DEFERRED (needs edits to other files; I agree with the author's three items)
1. The new directory Cohomology/Ample/ stands next to the flat siblings Ample.lean and AmpleUniform.lean. The placement rubric asks for the moves to Ample/Basic.lean and Ample/Uniform.lean in the same PR, so do this before the PR is opened.
2. Move `subsingleton_cohomology_biproduct` and `subsingleton_cohomology_tensor_free` from AmpleUniform.lean to Cohomology/Biproduct.lean. Semiample.lean imports AmpleUniform for the second and, through it, Serre vanishing, so it would then import Ample/Basic directly.
3. Share the tensor-with-the-dual step between `exists_epi_biproduct_of_isAmple` and `exists_epi_tensor_dual_tensor_free`.
CORRECTNESS. `lake build` of both modules succeeds. Compiling each file directly gives no errors or warnings. All three public declarations depend only on propext, Classical.choice and Quot.sound. There are no forbidden tokens and no line over 100 characters.

STATEMENT. The main theorem delivers P.2 of the plan, for X proper over a Noetherian ring:
- a is ample, b is semiample (some positive power is globally generated), and F is quasi-coherent of finite type.
- The bound on k is chosen before c, P and q, so it is uniform in c.
- It covers all q > 0, all c >= 0 and every line bundle P of class a^k * b^c. Such a P always exists, so the statement is not vacuous.
- The globally generated case follows from the semiample one with r = 1.
- I found no hidden or trivializing hypotheses. The proof matches the plan and the module docstring.

EARLIER FINDINGS, both fixed:
1. The module docstring now says that semiample bundles are nef, and credits the uniform bound for nef twists to Fujita (algebraically closed field) and Keeler (Noetherian ring). Keeler's paper and corrigendum are in the references. A web search confirms the journal data: J. Algebra 259 (2003), 243-283, and corrigendum J. Algebra 507 (2018), 592-598. The corrigendum data comes from another paper's bibliography. I did not open the corrigendum or reread Theorem 1.5, because arXiv and Crossref were blocked by the network settings here. According to the search summary, the arXiv v4 note says the erratum corrects Lemma 3.3 and that the other results still hold.
2. The docstring of the private inductive step now only says 'There is a coherent sheaf G such that ...'. The kernel description is a comment at the `refine` line.

UPSTREAM. By name search, refs/upstream/main (24 December) has no uniform vanishing for semiample twists and no version of the two lemmas in GlobalGeneration/Finite.lean.

DEFERRED (other files, as the author listed; not re-examined):
- Move Cohomology/Ample.lean to Ample/Basic.lean and Cohomology/AmpleUniform.lean to Ample/Uniform.lean.
- Move `subsingleton_cohomology_biproduct` and `subsingleton_cohomology_tensor_free` to Cohomology/Biproduct.lean.
- Share the tensor argument between `exists_epi_biproduct_of_isAmple` and `exists_epi_tensor_dual_tensor_free`.

P3 and P4 were not part of this check. I edited no project file.

Both findings were correct and are fixed. Only docstrings and one comment changed, all in Cohomology/Ample/Semiample.lean; no statement or proof term was touched. `lake build TauCeti.AlgebraicGeometry.Cohomology.Ample.Semiample` succeeds and no line is over 100 characters. I did not rerun the axiom check, since no code changed. Nothing is committed.

1. **Attribution.** The module docstring now says:
   - Semiample line bundles are nef.
   - For X projective, the same uniform bound holds for all nef twists. This is Fujita's theorem over an algebraically closed field and Keeler's theorem over a Noetherian ring.
   - The semiample case has the elementary proof given in the file.

   I checked the source: Theorem 1.5 of arXiv math/0108068 reads as the finding quotes it. Keeler credits Fujita for the case of an algebraically closed field, so I wrote that instead of the finding's "over a field". The arXiv listing gives J. Algebra 259 (2003), 243–283, with a corrigendum in J. Algebra 507 (2018), 592–598. The corrigendum repairs a reduction used in the proof of Theorem 1.5, so the reference list cites both.

2. **Private docstring.** The docstring of `IsGloballyGenerated.exists_forall_subsingleton_cohomology_tensor` now only says "There is a coherent sheaf `G` such that ...". That G is the kernel of the surjection is now a comment at the `refine ⟨kernel π, ...⟩` line.

**DEFERRED** (these need edits to existing files; unchanged from the previous report and listed in /tmp/claude-0/s/646376591868/scratchpad/P2/NOTES.md):
- Move Cohomology/Ample.lean to Ample/Basic.lean and Cohomology/AmpleUniform.lean to Ample/Uniform.lean.
- Move `subsingleton_cohomology_biproduct` and `subsingleton_cohomology_tensor_free` to Cohomology/Biproduct.lean.
- Share the tensor argument between `exists_epi_biproduct_of_isAmple` and `exists_epi_tensor_dual_tensor_free`.

P3 and P4 were not part of this repair and are not started.

---

P3
CORRECTNESS: no fault found.
- **Build:** the four modules build with no errors or warnings. All 10 public declarations depend only on propext, Classical.choice and Quot.sound. There is no sorry, set_option, `show` or `change`; every line is at most 100 characters and every proof is under 50 lines.
- **Specification:** I checked the elaborated signatures against PLAN P.3.
  - Proper over a Noetherian ring covers projective over a field.
  - `IsAmple` is the genuine Stacks-style definition, and `IsSemiample` has a positive exponent.
  - `l ^ N = a * [I]⁻¹` is L^N = A ⊗ O(D).
  - Dropping N ≥ 1 is legitimate: off D the proof uses the exponent N*j + 1.
  - `i.ker ≤ I.radical` is what the docstring calls 'image contains D'.
  - The conclusion holds for all large e, which is stronger than the specification asks.
  - Nothing is vacuous, and no difficulty is hidden in a hypothesis.
- **Docstring claims:** the P^1 counterexample for m = 0 and the E × Spec k[ε] example in characteristic 0 are right.
- **References:** I read Keel's text in the scratch directory. Proposition 1.6 and Lemma 1.4 (parts 1, 2 and 4) match the citations. Keel also assumes L nef; that follows from the other hypotheses, so 'this is a result of Keel' is fair.
- **IsNoetherianRing R:** the author's Q3 line begins 'declined', which is acceptable.

Issues 1 and 2 were tested together on a full copy of EffectiveCartierDivisor.lean, so both fixes are cheap.

OPTIONAL, not required:
- In Thickening.lean, `J ^ n = 0` with `n ≤ p ^ e` is equivalent to `J ^ (p ^ e) = 0`. The parameter n could go, at the cost of `pow_eq_zero_of_le` at the call sites.
- `p = 0 on X` could be weakened to p nilpotent, as the author notes.

DEFERRED (needs edits to other files):
- **EffectiveCartierDivisor/Cohomology.lean:** the private `subsingleton_cohomology_of_tensorProduct` (EffectiveCartierDivisor.lean:81) is general: H^q(P) = 0 if it vanishes for P|_D and P(-D). The same argument is written out in IntersectionNumber/ExceptionalCurve/Twist.lean (about lines 126-139). Near-variants are in ExceptionalCurve/Cohomology.lean:84 and Cohomology/AmpleUniform.lean:162. It should become public in EffectiveCartierDivisor/Cohomology.lean and be used in Twist.lean.
- **LineBundle/NonvanishingLocus.lean:** the private `exists_isAffineOpen_nonvanishingLocus_eq` (Thickening.lean:65), small affine neighbourhoods on which M has a generator, is general and belongs there as a public lemma.
- **Modules/Tensor/PowerSections.lean:** move the private `mapTensorPowIso_comp_hom_app` there (already on the author's list).
- **IdealSheaf/Reduced.lean:** the lemma of Radical.lean could move next to `isNilpotent_nilradical`. Once generalised it uses only Mathlib and the power API, so IdealSheaf/Power.lean is also a natural home.
- **CartierDivisor/Effective/CanonicalSection.lean:** removing integrality from `exists_nonvanishingLocus_eq_inf_support_compl` is still worthwhile, through `exists_nonvanishingLocus_eq_support_compl`. That lemma would fit better in EffectiveCartierDivisor/CanonicalSection.lean than in AffineCoverProjectivity.lean.
All three earlier findings are fixed, and I found nothing new that must be fixed inside these files.

CORRECTNESS
- The four modules build with no errors or warnings.
- `#print axioms` on all 10 public declarations gives only propext, Classical.choice and Quot.sound.
- There is no sorry, admit, set_option, native_decide or maxHeartbeats. No line exceeds 100 characters, counted in characters.
- I read the elaborated types of both main theorems and of the radical lemma; there are no hidden hypotheses.
  - `IsSemiample.of_pullback_of_pow_eq_mul_inv` is stronger than the P.3 specification: X is proper over a Noetherian ring, and there is no condition on N.
  - `IsSemiample.eventually_exists_pullbackSections_eq_tensorPowSection` covers every closed Z whose ideal sheaf lies in rad I, all large e and m > 0. This includes the case of D_red that P4 needs.
- The docstrings match what is proved. I checked the P^1 counterexample for m = 0 and the two counterexamples in the Radical.lean docstring (dropping compactness, dropping finite type) by hand.

EARLIER FINDINGS
1. Reuse: fixed. The private duplicate is gone and the proof uses `IsEffectiveCartier.exists_nonvanishingLocus_eq_support_compl` from AffineCoverProjectivity.lean.
2. Generality: fixed. `exists_pow_le_of_le_radical_of_fg` assumes `[CompactSpace X]` and finite generation on affine opens, and is proved from Mathlib's ideal lemma. The BaseChange, Noetherian and Reduced imports are gone, the docstrings and reference are restated, and both uses are adapted.
3. Naming: fixed. The theorem and the 'Main results' list use the new name, and no old name is left in TauCeti/.

NOT BLOCKING
- Two private imports are also available transitively, and each file still compiles without its one: Mathlib.RingTheory.Finiteness.Ideal in Radical.lean and Mathlib.AlgebraicGeometry.Noetherian in EffectiveCartierDivisor.lean. Both name modules whose declarations are used directly, so keeping them is fine.
- `[IsNoetherianRing R]` is not shown to be necessary. The author records this as declined, because removing it would need Noetherian approximation. The committed P2 vanishing results used here have the same hypothesis.

DEFERRED (other files)
- IdealSheaf/Reduced.lean: `isNilpotent_nilradical` repeats the finite affine cover argument of the new lemma. It could be derived from `exists_pow_le_of_le_radical_of_fg` with I = 0 and J the nilradical, with the lemma moved there or imported.
- CartierDivisor/Effective/CanonicalSection.lean: `exists_nonvanishingLocus_eq_inf_support_compl` could drop integrality of X, as the author notes.
- Modules/Tensor/PowerSections.lean: the private `mapTensorPowIso_comp_hom_app` of Thickening.lean could move there.

All three findings were correct and are fixed; no statement was weakened. The changes are in IdealSheaf/Radical.lean and LineBundle/Semiample/EffectiveCartierDivisor.lean; Thickening.lean and Pointwise.lean are unchanged. Everything builds. The changed theorem in Radical.lean and both main theorems use only propext, Classical.choice and Quot.sound. In the two edited files no line exceeds 100 characters, and there is no sorry or set_option. Nothing is committed.

1. **Reuse:** the private `exists_nonvanishingLocus_dual_toInvertibleSheaf_eq` is deleted. The proof now uses the public `IsEffectiveCartier.exists_nonvanishingLocus_eq_support_compl D rfl`, imported from EffectiveCartierDivisor/AffineCoverProjectivity.lean.

2. **Generality:** the lemma in IdealSheaf/Radical.lean is now `exists_pow_le_of_le_radical_of_fg`.
   - It assumes `[CompactSpace X]` and `∀ U : X.affineOpens, (J.ideal U).FG`, and is proved from Mathlib's `Ideal.exists_pow_le_of_le_radical_of_fg` on a finite affine cover.
   - The Noetherian, BaseChange and Reduced imports are gone from that file.
   - The docstrings are restated. The module docstring gives a counterexample for dropping each hypothesis, and Atiyah-Macdonald 7.14 is now cited only for the Noetherian case.
   - Both uses pass the Noetherian finiteness. EffectiveCartierDivisor.lean now imports Mathlib.AlgebraicGeometry.Noetherian directly.

3. **Naming:** the extension theorem is now `IsSemiample.eventually_exists_pullbackSections_eq_tensorPowSection`, and the 'Main results' list is updated. P4 must use the new name.

**Still open from before:** I found no counterexample for `[IsNoetherianRing R]`. Removing it would need Noetherian approximation, so that Q3 line stays 'declined'.

**DEFERRED edits to existing files:**
- Move `exists_pow_le_of_le_radical_of_fg` into IdealSheaf/Reduced.lean, where `isNilpotent_nilradical` uses the same affine cover argument.
- Generalize `exists_nonvanishingLocus_eq_inf_support_compl` in CartierDivisor/Effective/CanonicalSection.lean to non-integral X.
- Move the private `mapTensorPowIso_comp_hom_app` into Modules/Tensor/PowerSections.lean.

The notes in /tmp/claude-0/s/646376591868/scratchpad/P3/NOTES.md are up to date.

---

P4
VERDICT: the mathematics is correct and the target is delivered. All six issues are local to the new files, and I compiled the replacements for the Lean changes in scratch.

CORRECTNESS
- `lake build` of Semiample.AugmentedBaseLocus, which imports the other three modules, succeeds with no errors and no warnings shown. All 18 public declarations use only propext, Classical.choice and Quot.sound.
- I found no vacuous or weakened statement. The main theorems cover P.4. Its hypothesis (B the common zeros of sections of L^N ⊗ A⁻¹) gives `l.augmentedBaseLocus ⊆ range i` by `notMem_augmentedBaseLocus_iff`. Replacing the sets R_m by all sections on B, and allowing N, A and M to depend on the point, are real strengthenings. Extension to a closed Y ⊆ X follows by pulling back.
- If X has no ample class, the locus is all of X and the theorem reduces to a nilpotent thickening, which is consistent.
- Homogeneous prime avoidance is not needed; `exists_homogeneous_mem_notMem_of_finset` exists in ProjectiveSpectrum/FiniteSet.lean.
- I rechecked the counterexamples in NOTES.md for properness, the condition on B, closed immersion, m > 0 and semiampleness in the extension theorem: all correct. I did not recheck Keel's example for p = 0.
- The citations of Cascini, McKernan and Mustaţă (Section 2, Corollaries 3.4 and 3.6) match the text.

GUIDELINES
- No proof exceeds 50 lines (the longest is about 39). There is no `change`, `show` or `set_option`, and lines are at most 100 characters. Names and file placement are fine, apart from the deferred moves.
- The touched files are untracked, and no tracked file is modified. I ran `touch` once on LineBundle/AugmentedBaseLocus.lean, which changed only its modification time.

NOT BLOCKING
- `[IsNoetherianRing R]`: keep it as `declined` in Q3, but the note should say that it is probably removable by Noetherian approximation (compare LineBundle/Limit/Noetherian.lean), not only that it was not shown necessary.
- `CommSq.pullbackSections_ext` only needs `f.app` and `g.app` to be jointly injective, not the full pullback hypothesis. This is acceptable as the uniqueness half of `exists_pullbackSections_eq`.
- `exists_pullbackSections_eq` is stated only over ⊤, while the uniqueness lemma is over any open U. This suffices for its use.
- In `comp` and `of_commSq`, the step 'pullback of φ applied to the pullback of φ⁻¹ t is the pullback of t' occurs three times (h₁, h₁, h₂). A two-line private lemma would shorten both proofs.

DEFERRED (other files)
- Move `mapTensorPowIso_hom_app_pullbackSections` (now private), `mapTensorPowIso_hom_app_pullbackComp_hom_app` and `mapTensorPowIso_hom_app_pullbackCompIsoOfCommSq_hom_app` to Modules/Tensor/PowerSections.lean. They have nothing to do with Frobenius.
- Derive the private `mapTensorPowIso_comp_hom_app` in LineBundle/Frobenius/Thickening.lean from the second of these.
- Give `TauCeti.tensorPowMulIso` lemmas for 0 and n + 1 and its value on powers of sections. The private isomorphism of the first issue can then be replaced by it.
- In Semiample/EffectiveCartierDivisor.lean, use the new common lemma for the product of sections, and `isNoetherian_of_finiteType` in place of the two hand-built Noetherian blocks.
CORRECTNESS
- `lake build` of the four modules succeeds, with no errors and no warnings.
- `#print axioms` on all 19 public declarations gives only propext, Classical.choice and Quot.sound.
- There is no sorry, set_option, native_decide or heartbeat override. No line exceeds 100 characters, and the longest proof has 48 lines (`exists_isIntegral_subscheme_and_support_inf_eq_top`).
- I read the elaborated statements of the main theorems and found no hidden hypothesis and nothing vacuous.
- The two main theorems deliver P.4 of PLAN.md in a stronger form:
  - X is proper over a Noetherian ring with p = 0, instead of projective over a field.
  - The witness (N, M, s) may depend on the point.
  - Extension is to X itself, for all large e; extension to a closed Y follows by restriction, as the module docstring says.
  - The hypothesis on B follows from a common zero set of sections of L^N ⊗ A⁻¹ through `notMem_augmentedBaseLocus_iff`.
- Homogeneous prime avoidance is not needed on this route, because one component is treated at a time. NOTES.md names the library lemma that exists for it.

EARLIER FINDINGS: all six are fixed.
1. `comp` and `eventually` have neither `[Fact p.Prime]` nor `hX`. Those hypotheses remain only on `of_isNilpotent_ker`. The public lemma `mapTensorPowIso_hom_app_pullbackSections_tensorPowPrimePowIso` is gone from the tree and its callers are updated.
2. `augmentedBaseLocus_eq_empty_iff` has no `[CompactSpace X]`, and the docstrings match.
3. The duplicated block is now `exists_nonvanishingLocus_eq_inf_of_mk_eq_mul_pow`. The stable-base-locus statement is the named lemma `exists_mem_nonvanishingLocus_of_notMem_augmentedBaseLocus`. Both are used.
4. The false 'effective divisor' sentence is replaced by a correct one. The comparison with the stable base locus is restricted to schemes projective over a field.
5. `isNoetherian_of_finiteType f` is used in both places.
6. The `omit` line without effect is gone.

DECLINED ITEM: keeping `[isInvertible X M]` on the private helper `exists_mapTensorPowIso_hom_app_eq_tensorPowSection_mul` is acceptable. It is private, it is applied only to line bundles, and the reason is recorded in NOTES.md.

IMPORTS: I removed each import in turn. In Semiample/AugmentedBaseLocus.lean three can be dropped, one at a time or all together, and the file still compiles: IdealSheaf.MayerVietoris, IdealSheaf.VanishingIdeal and Noetherian. Each contains declarations the file uses directly, so listing them is fine.

DEFERRED (edits to other files, already in the author's notes):
- LineBundle/Semiample/EffectiveCartierDivisor.lean: replace the third copy of the block by one of the two new lemmas.
- CategoryTheory/Monoidal/TensorPow/Basic.lean: add a successor formula for `tensorPowMulIso`. This would make the private existence lemma in Frobenius/Extension.lean explicit.
- LineBundle/Frobenius/Thickening.lean: the private `mapTensorPowIso_comp_hom_app` follows from `mapTensorPowIso_hom_app_pullbackComp_hom_app`.

All six findings were correct and are fixed; no statement was weakened. The files are in the tree, build with lake on the current toolchain (v4.38.0-rc2), and are not committed. The two main theorems, `comp`, `augmentedBaseLocus_eq_empty_iff` and the new stable-base-locus lemma use only propext, Classical.choice and Quot.sound. MayerVietoris.lean was not changed.

1. `ExtendsSectionsUpToPowers.comp` and `.eventually` now hold for every scheme and every natural number p. `[Fact p.Prime]` and `hX` remain only on `of_isNilpotent_ker`.
   - Both proofs use (M^a)^b ≅ M^(ab), through two private lemmas; `comp` treats p = 0 separately with e = 1.
   - The public lemma `mapTensorPowIso_hom_app_pullbackSections_tensorPowPrimePowIso` is deleted.
   - Extension.lean no longer imports Frobenius.Root directly. The docstrings and the callers in Semiample/AugmentedBaseLocus.lean are updated.

2. `augmentedBaseLocus_eq_empty_iff` no longer needs `[CompactSpace X]`, and the docstrings are adjusted.

3. The duplicated block is now one public lemma, `exists_nonvanishingLocus_eq_inf_of_mk_eq_mul_pow`, stated for sections over any open U.
   - A second public lemma, `exists_mem_nonvanishingLocus_of_notMem_augmentedBaseLocus`, says that the stable base locus lies in the augmented one. The semiampleness proof now uses it.

4. The false 'effective divisor' sentence is replaced by the correct one (a line bundle with a global section that does not vanish at the point). The comparison with the stable base locus is restricted to schemes projective over a field.

5. Both three-line blocks are replaced by `isNoetherian_of_finiteType f`.

6. The `omit` line without effect is deleted. The unused `MonoidalCategory` open and a redundant import in that file are also gone.

DECLINED (Q3): the private helper `exists_mapTensorPowIso_hom_app_eq_tensorPowSection_mul` keeps `[isInvertible X M]`. It should hold without it, but the proof would need a compatibility of `mapTensorPowIso` with `tensorPowAddIso` that I did not find in the library, and the helper is only applied to line bundles. `IsNoetherianRing R` stays declined as before.

DEFERRED (edits to existing files, listed in the notes):
- The third copy of the block, in Semiample/EffectiveCartierDivisor.lean, can now use either new lemma.
- A successor formula for `tensorPowMulIso` would make a private existence lemma in Extension.lean explicit.
- The private `mapTensorPowIso_comp_hom_app` in Frobenius/Thickening.lean follows from a public lemma in Extension.lean.

Notes: /tmp/claude-0/s/646376591868/scratchpad/P4/NOTES.md