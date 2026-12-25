N1
CORRECTNESS: no mathematical error found.
- All five modules now build with `lake build`, including VStack/Perfect.lean (12744 jobs, no errors or warnings shown). The LimitObject.lean failure the author reported occurred once here and was gone on the next build.
- `#print axioms` on the listed theorems gives only propext, Classical.choice and Quot.sound. I did not run it on the definitions other than `perfectionIso`, nor on instances; I did not rerun `#lint`.
- No sorry, `set_option` or meta code.
- The statements are not vacuous: `inferInstance` finds the v-stack hypothesis for Vect, its core, invertible modules and Picard groupoids. Test objects are arbitrary schemes over Y, as in the audit21 theorem `perf`.
- The general lemma is stated once and all module versions are one-line consequences.
- The dual-number remark in the docstring is correct and is presented as an unformalized remark.

Q3 STATUS OF THE OTHER HYPOTHESES (my own arguments on paper, not formalized; use them for the Q3 line)
- `Finite ι` and `CompactSpace (X i)`, kept: let Y be a profinite set, viewed as the Spec of the ring of locally constant 𝔽_p-valued functions. The family of all its points, or their disjoint union, is v-surjective, but descent data allow ranks that are not locally constant.
- `QuasiSeparatedSpace Y`, kept: glue two copies of the profinite set ℕ ∪ {∞} along ℕ. The cover by one copy and the second point ∞ is a v-surjective monomorphism, and the rank at the second ∞ is unconstrained.
- `Y.IsPerfect p`, kept: Spec 𝔽_p ⟶ Spec 𝔽_p[ε].
- `(X i).IsPerfect p`, kept for the equivalence: over the perfected affine plane, take the perfected blowup of the origin together with Spec R/(x,y). The function (0, x^{1/p} y^{1-1/p}) is compatible but does not descend.
- `QuasiSeparatedSpace (X i)`: for the module versions this looks removable, by refining to an affine cover and using Zariski descent. That needs a refinement argument on all schemes, not only on C_p. I do not require it, since BS17 defines v-covers for qcqs schemes, but the Q3 line must begin `declined` and say so. The author's reason, that the unit is about qcqs schemes, is not an accepted state.
- `existsUnique_map_eq_vectPseudofunctor`: for morphisms, reducedness of the X i should suffice. The affine case is already `Scheme.Modules.existsUnique_pullback_map_eq_of_isVCover` in Descent/QuasicoherentSheaf/PerfectVCover.lean. The general `existsUnique_map_eq_of_isPerfect` would also hold with a prestack hypothesis. Both go beyond the unit; mention them in the same Q3 line.

OPTIONAL: a single `include p` after the `variable` block can replace the seven `include p in`.

DEFERRED (needs other files)
1. Move `Pseudofunctor.comp_core` into Bicategory/Functor/Core.lean and delete CompCore.lean. This is its canonical home and is required by the placement rubric before a PR.
2. Move Sites/VTopology.lean, VTopologyAffine.lean and VTopologyBlowupSquare.lean to Sites/VTopology/Basic.lean, Affine.lean and BlowupSquare.lean. This is required before a PR, since VTopology/Perfect.lean now sits beside the flat siblings.
3. Merge GluingMorphisms.lean into Descent/IsPrestack.lean next to `IsPrestackFor.existsUnique_map_eq`, if file length allows.
4. In VStack/Invertible.lean, derive the Picard groupoid instance from `isStack_toPseudofunctor_comp_core`. In VStack/FinitelyPresented.lean, consider `isStack_toPseudofunctor_comp`.
5. A public lemma `IsVSurjective.compactSpace` in Morphisms/VSurjective.lean could replace the inline `have` of the first issue.
6. Roadmap section 2.5 also asks for functoriality in refinements, compatibility with rank, duals and tensor products, and the check on units for the perfect node. None of this is proved here, so section 2.5 should not be marked complete.
The mathematics is correct and complete for the unit, and all four earlier findings are fixed. The only issue is one unused import, a one-line deletion.

EARLIER FINDINGS, checked in the current files
1. `[CompactSpace Y]` is gone from all seven theorems in `namespace IsVSurjective`. It is derived inside `isEquivalence_toDescentData_of_isPerfect`, and that docstring says so.
2. `coverPreserving_toQCQSCharPScheme` is deleted. `isStack_ι_comp` uses Mathlib's `Functor.IsDenseSubsite.coverPreserving`.
3. `comp_core` is proved with the existing `Pseudofunctor.hext`; the sixteen underscores are gone.
4. Both docstrings in GluingMorphisms.lean now state the hypothesis correctly.

BUILD
- In the shared tree, `lake build` of VStack/Perfect still fails, but only in Frobenius/PerfectUniversalHomeomorphism.lean and RingTheory/Valuation/FppfModel.lean. Both have uncommitted edits by another agent and are not part of this unit.
- To get around that, I exported HEAD (c82e17ec79) to a scratch directory, added the unit's five files (byte-identical to the tree) and built there. The build of VStack/Perfect and GluingMorphisms, which covers all five modules, succeeded with no errors or warnings. This settles the point the author left open. I have deleted the copy.
- Once the other agent's edits are finished, the shared tree needs one more build.

OTHER CHECKS
- `#print axioms` on all 31 reported declarations gives only propext, Classical.choice and Quot.sound.
- `#lint` passes on all five files. No line exceeds 100 characters, and there is no sorry, set_option or native_decide.
- I found no vacuous or weakened statement. The remaining hypotheses are the unit's: Y quasi-separated and perfect, and each X i quasi-compact, quasi-separated and perfect. The general lemma is stated once, for any F whose restriction along perfection is a v-stack. The vector bundle, core, invertible and Picard versions are instances of it.
- Length-one Hom descent (section 2.4) is covered by `existsUnique_map_eq_vectPseudofunctor` and by the stack statements.
- The counterexample in the docstring for non-perfect schemes is correct.
- I found no existing version of these results on refs/upstream/main or in Mathlib's descent files.

NOT COVERED by this unit: section 2.5 of the roadmap also asks for functoriality in refinements, compatibility with rank, duals and tensor products, and the unit check for the perfect node. The task text for N1 does not ask for these, and the file does not claim them. Section 2.5 should not be marked complete on the strength of this unit.

DEFERRED (needs edits to existing files; I agree with the author's list)
1. Move `Pseudofunctor.comp_core` into Bicategory/Functor/Core.lean and delete CompCore.lean.
2. Move Sites/VTopology.lean, VTopologyAffine.lean and VTopologyBlowupSquare.lean into Sites/VTopology/ as Basic, Affine and BlowupSquare. The placement rubric requires this in the same PR that adds VTopology/Perfect.lean, so do it before opening that PR.
3. In VStack/Invertible.lean, derive `isStack_perfection_comp_picardGroupoidPseudofunctor_vTopology` from `isStack_toPseudofunctor_comp_core`, which replaces its hand-written core argument.
4. Consider merging GluingMorphisms.lean into Descent/IsPrestack.lean, next to `IsPrestackFor.existsUnique_map_eq`.
EARLIER FINDING: fixed. GluingMorphisms.lean now imports only Mathlib.CategoryTheory.Sites.Descent.DescentData.

BUILD
- In the shared tree, `lake build` of the four lower modules (VTopology/Perfect, Restriction, GluingMorphisms, CompCore) succeeds.
- I built VStack/Perfect in an isolated copy of HEAD (33bf6fdf60) plus the unit's five files. `lake build TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Perfect` succeeds (12758 jobs), with no errors or warnings in the output I kept (the last 25 lines). I have since deleted the copy.
- I did not build VStack/Perfect in the shared tree, where other agents have uncommitted edits to its dependencies. Re-run that build once those files are finished.

AXIOMS: all 31 reported declarations depend only on propext, Classical.choice and Quot.sound. The five files contain no sorry, admit, set_option or native_decide, and no line over 100 characters.

STATEMENTS: no weakened or vacuous statement and no hidden hypothesis found.
- The family theorems assume a finite index type in any universe, Y quasi-separated and perfect, each X i quasi-compact, quasi-separated and perfect, and `IsVSurjective f`. Compactness of Y is derived in the proof.
- The conclusion is that Mathlib's `toDescentData f` for the family itself is an equivalence, as in the draft theorem `perf`.
- The general lemma is stated once, for any pseudofunctor whose restriction along perfection is a v-stack. That is an instance argument, and it was found automatically for vect, its core, invertible modules and Picard groupoids.
- The induced topology is characterised by `mem_vTopology_iff`.
- I also checked that the theorem applies to a one-member family indexed by `PUnit.{1}` over schemes in any universe, and that the category of perfect schemes is nonempty (the perfection of Spec F_p).
- The docstrings match what is proved. The remark that perfectness cannot be omitted is only prose here, and is not claimed as a formalized result.

NOT RE-RUN: `#lint`. The author reports that it passed last round, and only an import has been deleted since.

OUTSIDE THE TASK TEXT: section 2.5 also asks for compatibility with rank, duals, tensor products and refinements, and for the unit check on the node. These files do not do this, and the author says so.

DEFERRED (needs other files; I agree with the author's list)
1. Move `comp_core` into Bicategory/Functor/Core.lean and delete CompCore.lean.
2. Move Sites/VTopology.lean, VTopologyAffine.lean and VTopologyBlowupSquare.lean into Sites/VTopology/. That directory now exists beside the sibling files with the same stem.
3. In VStack/Invertible.lean, derive `isStack_perfection_comp_picardGroupoidPseudofunctor_vTopology` from `isStack_toPseudofunctor_comp_core`. Its current proof repeats that argument by hand.
4. In VStack/FinitelyPresented.lean, consider using `isStack_toPseudofunctor_comp`.
5. Consider merging GluingMorphisms.lean into Descent/IsPrestack.lean.

The finding was correct and is fixed. I deleted the unused line `import TauCeti.CategoryTheory.Sites.Descent.IsPrestack` from GluingMorphisms.lean and changed nothing else: no statement, proof or docstring. I edited no existing files and committed nothing.

CHECKS THIS ROUND
- `lake build TauCeti.CategoryTheory.Sites.Descent.GluingMorphisms` succeeds without warnings.
- VStack/Perfect.lean, the only file that imports GluingMorphisms, elaborates against the rebuilt GluingMorphisms with `lake env lean`: exit code 0, no messages.
- I did not re-run the axiom and `#lint` checks. They passed last round, and only an import has changed since.

STILL OPEN
In the shared tree, `lake build TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Perfect` still fails. The only failing target is Blowup/FrobeniusTrivialization.lean, which has uncommitted changes from another agent (for example, unknown identifier `pullbackIsoFreeOfCompEq` at line 388). So the check of VStack/Perfect.lean above used existing compiled imports for its other dependencies. The reviewer reports that the full build passes in an isolated copy of HEAD with this same deletion; I did not repeat that. Re-run the build once that file is finished.

NOT DONE, outside the task text: section 2.5 also mentions compatibility with rank, duals, tensor products and refinements, and the unit check for the node.

DEFERRED (these need edits to existing files)
1. Move `Pseudofunctor.comp_core` into Bicategory/Functor/Core.lean and delete CompCore.lean.
2. Move Sites/VTopology.lean, VTopologyAffine.lean and VTopologyBlowupSquare.lean into Sites/VTopology/ as Basic, Affine and BlowupSquare.
3. In VStack/Invertible.lean, derive `isStack_perfection_comp_picardGroupoidPseudofunctor_vTopology` from `isStack_toPseudofunctor_comp_core`.
4. In VStack/FinitelyPresented.lean, consider deriving `isStack_finitePresentationForget_comp` from `isStack_toPseudofunctor_comp`.
5. Consider merging GluingMorphisms.lean into Descent/IsPrestack.lean, next to `IsPrestackFor.existsUnique_map_eq`.
6. Update the BS17 roadmap status for sections 2.5 and 2.4 at length one.

---

N3
CORRECTNESS: passes. Both modules build with no errors or warnings. Every declaration I checked depends only on propext, Classical.choice and Quot.sound: both main theorems, `restrict_injective`, `mem_range_restrict_iff`, `isVCover_restrict`, and the two `example`s, which I restated as theorems in a scratch copy. I found no vacuous or weakened statement. The two theorems imply the exact signatures of Suggested.lean: I recompiled /tmp/claude-0/s/646376591868/scratchpad/N3/T2.lean and got only unused-section-variable warnings. The sign convention agrees with `Amitsur.differential`. The cocycle example is non-degenerate, and the non-flatness proof is sound. The positive degrees are untouched, as the unit specifies.

GUIDELINES: Q4 and Q5 pass; no proof is over 50 lines. The names mirror `exact_augmentation`, the placement is right, and the reference is cited. The main obstacle is duplication of the existing `TauCeti.NodeAlgebra` API. The fixes for issues 1 to 5 are already compiled in /tmp/claude-0/s/646376591868/scratchpad/N3rev/P2.lean (example file) and /tmp/claude-0/s/646376591868/scratchpad/N3rev/V.lean (main file). I edited no project file.

Q3 LINE for the PR, counterexamples for the main file (paper arguments, not formalized):
- `[IsReduced A]` in the injectivity theorem: A → A_red with M = A and A not reduced.
- `[Module.Flat A M]`: the two examples of issue 6.
- `[IsReduced B]`: the example of issue 7.
- `[PerfectRing A p]`: A = k[x,y]/(xy(x+y)) and B the product of its three lines. The cocycles are all triples with equal constant term, which have three independent linear terms, but A provides only two.
- `hA : (p : A) = 0`: see the first DEFERRED item. I believe it is removable, so its line should begin `declined` until that is done.

DEFERRED (needs other files):
(a) RingTheory/Perfect/VCoverDescent.lean: `hA : (p : A) = 0` looks removable from the exactness statements, by the following paper argument, which I did not formalize. `PerfectRing A p` only says that x ↦ x^p is bijective. For p ≥ 2, suppose b lies in a reduced extension with b² and b³ in A. Then b^p = a^p with a in A, uniqueness of p-th roots in A gives a² = b² and a³ = b³, and hence a = b, so A is seminormal. The equalizer E of B ⇉ B ⊗[A] B is integral over A, bijective on spectra and has trivial residue field extensions, so it is subintegral over A. A reduced subintegral extension of a seminormal ring is trivial. The natural theorem therefore assumes A seminormal and B reduced. It needs a new proof in place of `IsUniversalHomeomorphism.bijective_of_perfectRing`. I found no commutative-algebra notion of seminormal ring in Mathlib or Tau Ceti by file-name search of the matches; the hits seen were about seminormal forms of Hecke algebras.
(b) VCoverDescent.lean: `injective_algebraMap_of_perfectRing` and `injective_mk_flip_one_of_perfectRing` need only `[IsReduced A]`. Add a lemma to RingTheory/RingHom/VCover.lean saying that a v-cover out of a reduced ring is injective, by `RingHom.denseRange_comap_iff_injective` and `comap_surjective`, and use it in both files. The author reported this too, but the existing `denseRange_comap_iff_injective` makes it a one-liner.

The other two checks of roadmap section 2.3 (A → A × A, and the localization that misses the origin) are not part of this unit and are not covered by these files.
CORRECTNESS. Both modules build with `lake build`, and `lake env lean` on each source file gives zero errors and zero warnings. No line exceeds 100 characters. There is no sorry, no set_option and no meta code. `#print axioms` shows only propext, Classical.choice and Quot.sound for the two main theorems and for `finite_restrict`, `isVCover_restrict`, `mem_range_restrict_iff`, `restrict_injective`, `restrict_of` and `origin_of`. I did not run `#print axioms` on the two anonymous examples; the author did, through named copies. `#check @` shows no hidden hypotheses. Both signatures of Suggested.lean follow from the main theorems: I recompiled N3/T2.lean, whose only warnings are unused section variables in that scratch file. Neither statement is weakened or vacuous, and the perfected-node check applies the exactness theorem to a finite, non-flat v-cover.

EARLIER FINDINGS. All seven are fixed.
1. The `Node` section is gone, and `NodeAlgebra k 0`, `branchMap` and `coord 0 1` are used.
2. `[PerfectRing k p]` is dropped, and `origin` takes values in `PerfectClosure k p`.
3. `finite_restrict` proves module-finiteness and `isVCover_restrict` follows from it. The (f, f) argument is correct.
4. `charP_node` is a local instance that calls `charP_of_injective_algebraMap'`.
5. `hker` uses `RingHom.denseRange_comap_iff_injective`.
6. The docstring separates the injectivity and exactness counterexamples for non-flat M. I rechecked both by hand and they are correct: v = 1 + u, u = w and v = w at the origin is a contradiction.
7. The example for non-reduced B is recorded and is correct.

I found no duplicate in Mathlib, in the tree, or on refs/upstream/main for the new declarations or the private helpers.

NOTES FOR THE Q3 LINE (no file change required)
- `[IsReduced A]` in the injectivity theorem is kept. Counterexample: A = k[ε] → B = k, M = A.
- `[PerfectRing A p]` in the exactness theorem is kept. Counterexample: A = k[x,y]/(xy(x+y)), B the product of its three lines, M = A. This B is finite, injective and reduced. Any two lines meet in the reduced origin, so the cocycles are all triples agreeing at the origin. That is strictly more than A, whose linear parts have dimension 2 rather than 3.

DEFERRED (needs RingTheory/Perfect/VCoverDescent.lean, or a new file it imports)
- `hA : (p : A) = 0` in `exact_augmentation_of_isVCover` is in fact removable. It is inherited from `RingHom.IsVCover.bijective_algebraMap_equalizer_of_perfectRing`. Until that is done, the Q3 line should say `declined`, with the reason that removal needs a new proof upstream, not that the question is open. This is a paper proof that I have not formalized.
  - Setup: assume only that x ↦ x^p is bijective on A. Then A is reduced. Let E be the equalizer inside the reduced ring B. The map A → E is injective and integral, and it is bijective on spectra by the lemmas already used.
  - Residue fields are trivial: for t in E and a prime P of A, κ(P) → κ(P) ⊗ B is faithfully flat, so 1 ⊗ t lies in κ(P).
  - A is seminormal in E: suppose e in E has e², e³ in A. Then e^p is in A, so e^p = c^p with c in A. Injectivity of the p-th power on A gives c² = e² and c³ = e³. Since E is reduced, c = e.
  - Swan's argument then gives A = E. For t in E, let R = A[t], with conductor c in A. By seminormality c is radical in R. If c ≠ A, localize at a prime P of A minimal over c. Then c_P is the maximal ideal of both A_P and R_P, and the residue fields agree, so A_P = R_P, a contradiction.
- As the author already noted, `injective_algebraMap_of_perfectRing` and `injective_mk_flip_one_of_perfectRing` need only A reduced. Neither B reduced nor p = 0 is needed.

All seven findings were correct and all are fixed. No statement was weakened. Both modules build with `lake build` without warnings and have no sorry. `#print axioms` shows only propext, Classical.choice and Quot.sound for the two main theorems, `finite_restrict`, `isVCover_restrict`, `mem_range_restrict_iff` and both examples (the examples checked through named scratch copies). The exact signatures of Suggested.lean still follow from the main theorems; the scratch derivation /tmp/claude-0/s/646376591868/scratchpad/N3/T2.lean was recompiled. Nothing is committed.

FIXES
1. The `Node` section of PerfectNode.lean is deleted. The file now uses `NodeAlgebra k 0`, `branchMap`, `branchMap_injective`, `mem_range_branchMap_iff` and `coord 0 1` from TauCeti/RingTheory/Node/BranchSequence.lean. The `restrict_of` docstring says `branchMap`.
2. `[PerfectRing k p]` is dropped everywhere. `origin` now takes values in `PerfectClosure k p`, and the module docstring says `a field`.
3. `finite_restrict` proves `Module.Finite (PerfectNode k p) (PerfectLine k p × PerfectLine k p)`, and `isVCover_restrict` is deduced from it. The proof is shorter than the one in N3rev/P2.lean: every pair (f, f) comes from the node, so b = (b.1, b.1)(1,0) + (b.2, b.2)(0,1), and surjectivity of `origin` is not needed. The module docstring says `finite`.
4. `charP_node` is a `local instance` whose body is `charP_of_injective_algebraMap' k p`.
5. `hker` in VCover.lean uses `RingHom.denseRange_comap_iff_injective`.
6. The VCover.lean docstring now ties the node example with M = A/(x+y) to injectivity only. It adds the three-plane example with M = A/(x+y+z) for exactness. I rechecked that argument by hand.
7. The docstring also records the example B = A/√(y) × A/√(x) × A/(x+y), M = A, for `[IsReduced B]`. I rechecked it by hand as well.

HYPOTHESES (for the Q3 line)
- `Module.Flat A M` is kept in both theorems, and `[IsReduced B]` is kept in the exactness theorem. The counterexamples are in the module docstring as prose arguments, not formalized.
- `hA : (p : A) = 0` in the exactness theorem is still `declined`. It is inherited from RingTheory/Perfect/VCoverDescent.lean, and I have neither a proof without it nor a counterexample. Without it, `PerfectRing A p` only says that x ↦ x^p is bijective.

DEFERRED (edits to existing files, not made)
- In RingTheory/Perfect/VCoverDescent.lean, `injective_algebraMap_of_perfectRing` and `injective_mk_flip_one_of_perfectRing` assume B reduced and p = 0, but only A reduced is needed. `RingHom.denseRange_comap_iff_injective` with `IsVCover.comap_surjective` gives the first one directly.

The positive degrees are untouched, as the unit specifies.

---

N2
CORRECTNESS: no defect found.
- Build: `lake build` of the three modules succeeds with no error or warning.
- Axioms: `#print axioms` on all ten public declarations gives only propext, Classical.choice and Quot.sound.
- Lint: the Batteries environment linters pass on the example module. There is no sorry, set_option, change, show or line over 100 characters in the three files.
- Meaning: the negative theorems concern `vectPseudofunctor` restricted along the inclusion of `Scheme.isQCQSCharP p` (compact, quasi-separated, p = 0 in global sections) and `vTopology p`. This is the setting of the positive theorem with the perfection removed. They are not vacuous: the covering is the explicit one-element family Spec k ⟶ Spec k[ε] with k = ULift (ZMod p).

HYPOTHESES (Q3): `p ≠ 1` is needed, since for p = 1 every object is empty and Vect is trivial. `[Nontrivial k]` is needed, since for k = 0 the scheme Spec k[ε] is empty. The library lemmas in Faithful.lean have no removable hypothesis.

OTHER CHECKS: Q4 is clean. All proofs are far below 50 lines (Q5). I found no existing equivalent of the three lemmas in Faithful.lean, here or in a name search of upstream main (Q1, Q2). Naming, placement of Faithful.lean and of the example, and the BS17 citation are fine; root namespace `DualNumber` has precedent in the repository.

OPTIONAL, not required:
- The docstring of `pullback_specMap_map_smul_id_eq_iff` could say that the 'structure sheaf' is represented by the sheaf associated with the regular module R (the image of `finiteProjectiveModulesRegular R` under `finiteProjectiveEquiv`).
- `not_isStack_vectPseudofunctor_vTopology` also follows from the core version by `Pseudofunctor.core_isStack` (this compiles). The present one-line proof is equally good.

DEFERRED (needs other files):
1. TauCeti/RingTheory/RingHom/VCover.lean: add the general lemma that a surjective ring homomorphism with kernel in the nilradical is a v-cover, and derive `DualNumber.isVCover_fstHom` from it. This would also cover `TrivSqZeroExt k M`.
2. TauCeti/AlgebraicGeometry/Descent/FiniteLocallyFreeSheaf/Pseudofunctor.lean: add the public comparison that restriction in `vectPseudofunctor` identifies two morphisms if and only if `FiniteLocallyFreeSheaf.pullback` does. It is now built inside a private lemma of the example.
3. TauCeti/CategoryTheory/Sites/Descent/Core.lean: only `core_isStack` exists. An instance `core_isPrestack` (F a prestack implies F.core a prestack) would make both non-core negative statements one-line consequences of the core ones.

My test files are in /tmp/claude-0/s/646376591868/scratchpad/N2rev/ (A.lean, B.lean, C.lean). The replacements in issue 1 are in B.lean, whose only errors come from its last example; the working version of that example is in C.lean. I edited no project file.
Unit N2 passes. Nothing needs fixing in its two files, and I edited no project file.

**Correctness**
- Both modules build with no errors or warnings. I rebuilt them after another agent's uncommitted edit to `Descent/FiniteLocallyFreeSheaf/Pseudofunctor.lean`, and they still compile.
- `#print axioms` on all 9 public declarations gives only propext, Classical.choice and Quot.sound.
- The 14 Batteries environment linters, which the author had not run, report nothing on any declaration of the two modules, private ones included. I did not run `scripts/local-checks.sh`.
- No line is over 100 characters.
- **Statements are not vacuous or weakened.** `C_p` is the full subcategory of quasi-compact quasi-separated schemes with p = 0, and `vectPseudofunctor` is the full pseudofunctor of finite locally free modules. The only hypothesis is `p ≠ 1`. It is weaker than p prime, and it is needed because `C_1` contains only empty schemes. I checked that last point by argument, not in Lean.
- The results hold in every universe `u`. The prestack failure is proved for both `Vect` and its core, and it implies the stack failure in each case.

**Earlier findings, all fixed**
1. **Reuse:** `JointlyFaithful.lean` and its build products are gone, and nothing refers to it. Both prestack proofs now use `IsPrestackFor.hom_ext`.
2. **Docstring of `exists_iso_ne_id_pullback_specMap_fstHom_eq_id`:** both "namely" clauses are removed, and it now says exactly what is proved.
3. **Module docstring of `Faithful.lean`:** it is restricted to closed immersions of affine schemes, and the corrected claim about the reduction of a nonreduced affine scheme is true.

**DEFERRED (needs other files; I agree with the author's two items)**
1. `TauCeti/RingTheory/RingHom/VCover.lean`: add the lemma that a surjective ring map with kernel in the nilradical is a v-cover, and derive `DualNumber.isVCover_fstHom` from it.
2. `TauCeti/AlgebraicGeometry/Descent/FiniteLocallyFreeSheaf/Pseudofunctor.lean`: expose the lemma that restriction in `vectPseudofunctor` identifies two morphisms iff `FiniteLocallyFreeSheaf.pullback` does. It is currently proved inside a private lemma of the example.

All three findings were correct and are fixed. No theorem statement changed.

1. **Reuse:** I deleted `TauCeti/CategoryTheory/Sites/Descent/JointlyFaithful.lean`, which was this unit's own untracked file, along with its build products. The example now imports `TauCeti.CategoryTheory.Sites.Descent.IsPrestack`, and both prestack proofs use the existing `IsPrestackFor.hom_ext`. Nothing in the tree refers to the deleted file any more.
2. **Docstring of `exists_iso_ne_id_pullback_specMap_fstHom_eq_id`:** I took option (i) and removed both "namely ..." clauses. The docstring now says exactly what the statement says. The 1+ε mechanism is still explained in the module docstring.
3. **Module docstring of `Faithful.lean`:** it now speaks only of closed immersions of affine schemes. The false general claim is replaced by the correct one: descent of morphisms fails along the inclusion of the reduction of a nonreduced affine scheme.

**Checks after the fixes:** both modules build without warnings. `#print axioms` on the four `not_is...` theorems, `exists_iso_ne_id_...` and `DualNumber.isVCover_fstHom` shows only propext, Classical.choice and Quot.sound. No line is over 100 characters. I did not rerun the Batteries linters or run scripts/local-checks.sh. Nothing was committed, and no file outside this unit was edited.

**DEFERRED (needs edits to existing files):**
1. `TauCeti/RingTheory/RingHom/VCover.lean`: add the general lemma that a surjective ring map with kernel in the nilradical is a v-cover, and derive `DualNumber.isVCover_fstHom` from it.
2. `TauCeti/AlgebraicGeometry/Descent/FiniteLocallyFreeSheaf/Pseudofunctor.lean`: expose the comparison that restriction in `vectPseudofunctor` identifies two morphisms iff `FiniteLocallyFreeSheaf.pullback` does. It is currently built inside a private lemma of the example file.

Working notes are in /tmp/claude-0/s/646376591868/scratchpad/N2/NOTES.md.