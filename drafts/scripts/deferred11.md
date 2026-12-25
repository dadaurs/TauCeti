Q1
VERDICT: the mathematics is correct and complete for the unit. The three issues are additive API fixes in one file, Descent/FiniteLocallyFreeSheaf/FixedRank.lean. The other two files need no change.

CORRECTNESS
- `lake build` of VStack.FixedRank, which builds the FiniteLocallyFreeSheaf/FixedRank file, and of Sites.Descent.ObjectProperty succeeds with no errors or warnings.
- `#print axioms` on all 22 reported declarations gives only propext, Classical.choice and Quot.sound.
- `#lint` on copies of the three files (converted from module form) reports 0 errors.
- I found no weakened or vacuous statement and no hidden hypothesis.
- The two rank criteria for v-surjective families need neither finiteness nor perfectness, as reported.
- The finite-family theorems carry exactly the hypotheses of the existing `isEquivalence_toDescentData_of_isPerfect`. Compactness of Y is correctly not assumed.
- I confirmed the claims made without wrapper theorems. The groupoid version on C_p is found by `inferInstance`. The family version on perfections is `isEquivalence_toDescentData_perfection_map` applied to `fixedRankPseudofunctor r`.
- `isStackFor_fullsubcategory` does need `IsClosedUnderIsomorphisms`. Counterexample: let F(S) be a point, let F(X) have two isomorphic objects x and y, let the pullback of the point be y, and let P hold only for x. The locality hypothesis is then vacuous, but descent for P fails. `IsClosedUnderMapObj` is needed to state the theorem.

GUIDELINES
- Q1 and Q2: I found no duplicate of the general theorem or of the rank pseudofunctor in Mathlib, on the branch or in refs/upstream/main. I did not check open pull requests.
- Q3 and Q4: nothing to drop.
- Q5: all proofs are short.
- Naming, module headers and docstrings are consistent with the sibling files.

NOT BLOCKING
- Both reference lists cite Stacks Section 8.4 for effective descent. As I recall, the definition of an effective descent datum is in Section 8.3, which Sites/Descent/DescentData.lean cites, and 8.4 defines stacks. 'Sections 8.3 and 8.4' would be safer. I could not check this or Tag 01C9 online, because the Stacks site is blocked by this session's network settings.

DEFERRED (needs other files)
1. FiniteLocallyFreeSheaf/Invertible.lean, lines 104-111: the rank-locus argument is now repeated in `isConstantRank_iff_forall_pullback_of_faithful_toDescentData`. The invertible case should become the case r = 1. For that, `exists_mem_of_faithful_toDescentData_vectPseudofunctor` must move to a file below both. This is real duplication and should be done before a pull request that contains both files.
2. The private lemma `IsVSurjective.forall_iff` is a general fact about v-surjective families. It belongs, public, next to `exists_mem_range` in Morphisms/VSurjective.lean.
3. `IsVSurjective.rank_eq_iff_forall_pullback` and `IsVSurjective.isConstantRank_iff_forall_pullback` use neither descent nor perfection, and the stack proofs do not use them. A lower file on the rank of vector bundles would be a better home.
4. `vectPseudofunctor_isEquivalence_toDescentData` in FiniteLocallyFreeSheaf/Pseudofunctor.lean could probably use `isStackFor_fullsubcategory`. I did not test this.
5. A version of `rank_eq_of_iso` for isomorphisms in `FiniteLocallyFreeSheaf X` would remove the repeated `ι.mapIso` step here and in VectorBundle/FixedRank.lean.
6. The module docstring of VStack/Perfect.lean could point to VStack/FixedRank.lean.

SCOPE: this unit gives only the rank clause of section 2.5. Duals, tensor products, functoriality in refinements and the check on units for the perfect node remain open, as the author says.
Q1 passes: no correctness problem found, and all three earlier findings are fixed. I edited no project file.

CORRECTNESS
- `lake build` of Descent.Perfection.VStack.FixedRank, which imports the other two files, succeeds. Compiling each of the three files directly gives no errors and no warnings. No line is over 100 characters.
- `#print axioms` on the public definitions, theorems and the v-stack instance of the three files gives only propext, Classical.choice and Quot.sound. I did not print the two closure instances on `isConstantRank` separately.
- I ran `#lint` myself on a copy of FiniteLocallyFreeSheaf/FixedRank.lean: 0 errors with 14 linters, simpNF included. I did not re-lint the other two files, which the author reports as unchanged.
- The statements deliver the specification:
  - the rank function, and constancy of value r, are detected on a v-surjective family (no finiteness or perfectness needed);
  - the v-stack holds on perfect qcqs F_p-schemes and on C_p with perfections;
  - both the module version and the groupoid version hold for finite v-surjective families of perfect schemes.
- I found no vacuous statement or hidden hypothesis. Quasi-compactness of Y is not assumed; it is derived from the finite family.
- The docstring sends the reader to `isEquivalence_toDescentData_perfection_map` for families of perfections. That theorem exists in VStack/Core.lean, and I checked that it applies to `fixedRankPseudofunctor r`. The groupoid version on C_p follows by `inferInstance`.

EARLIER FINDINGS
1. Fixed. The three inverse-direction lemmas are present, documented and `@[simp]`. From another module, `simp` proves the object lemma and `rw` proves the other two.
2. Fixed. The four `mapId`/`mapComp` lemmas are present, together with the `mapComp'` pair needed for transitions of `toDescentData`.
3. Fixed. `rank_vectPseudofunctor_map_apply` is `@[simp]`, and `by simp` proves its statement from another module.

LIMITATION (not an issue for this unit)
From another module, plain `simp` rewrites the left side of the `mapId` hom, `inverse_map_hom`, `PullbackIso_hom_app_hom` and `PullbackIso_inv_app_hom` lemmas, but stops at a goal whose two sides print identically. I checked that `rw` with the lemma closes the `mapId` hom, `inverse_map_hom` and `PullbackIso_inv` goals, and that `simp; rfl` closes the last two of these. The existing `mapId` lemmas of `vectPseudofunctor` and `invertiblePseudofunctor` behave the same way, so this comes from the shared pattern.

DEFERRED (needs other files)
The author's five items stand. The main one is code shared with the invertible case: `isInvertible_iff_forall_pullback_of_faithful_toDescentData` in Descent/FiniteLocallyFreeSheaf/Invertible.lean repeats the open-and-closed-locus argument of the new constant-rank lemma. It should be derived from the case r = 1, after moving `exists_mem_of_faithful_toDescentData_vectPseudofunctor` below both files.

All three findings were correct and are fixed. Only FiniteLocallyFreeSheaf/FixedRank.lean changed in this round. The changes are additions plus one attribute: no existing statement or proof was altered. The other two Q1 files are unchanged. Nothing was committed.

FIXES
1. **Inverse direction of the comparison:** I added the three documented `@[simp]` lemmas `fixedRankPseudofunctorEquiv_inverse_obj_obj`, `fixedRankPseudofunctorEquiv_inverse_map_hom` and `fixedRankPseudofunctorEquivPullbackIso_inv_app_hom`, with the statements given in the finding.
2. **Coherence isomorphisms:** I added the four `@[simp]` lemmas for `mapId` and `mapComp` (hom and inv).
   - I also added the two for `mapComp'` (hom and inv), which the finding did not list. The transitions of `toDescentData` are composites of `mapComp'`, so the four alone would not cover the use the finding describes. `vectPseudofunctor` has the same pair.
   - From another module I checked that these two lemmas reduce a transition of the canonical rank-r descent datum to the `vectPseudofunctor` transition. The proof has the same shape as `vectPseudofunctor_toDescentData_obj_hom_hom`.
3. **Automation:** `rank_vectPseudofunctor_map_apply` is now `@[simp]`, and `by simp` proves its statement from another module.

CHECKS
- `lake build` of Descent.Perfection.VStack.FixedRank, which imports the changed file, succeeds.
- `#lint` on a copy of the changed file reports 0 errors with 14 linters, simpNF included.
- `#print axioms` on two of the new lemmas and on the main v-stack theorem gives only propext, Classical.choice and Quot.sound.
- No line is longer than 100 characters.

LIMITATION OF PLAIN `simp`
For the `mapId` hom lemma and the `inverse_map_hom` lemma, `by simp` on the lemma's own statement does rewrite the left side. It then stops at a goal whose two sides print identically. I think the sides differ only in how their implicit types are unfolded. For `mapId`, `rw` with the lemma, or `simp; rfl`, closes the goal; I did not try this for `inverse_map_hom`. The existing `mapId` lemmas for `vectPseudofunctor` and `invertiblePseudofunctor` behave the same way, so this comes from the shared pattern rather than from the new lemmas.

DEFERRED
The five items of the previous report still stand; they need edits to existing files. NOTES.md in the Q1 scratch directory is updated.

---

Q2
CORRECTNESS: passes. `lake build TauCeti.CategoryTheory.Sites.Descent.Monoidal.Dual` succeeds with no warnings. The build was cached, so any stored warnings would have been replayed. I ran collectAxioms over every constant of the four modules, private ones included: only propext, Classical.choice and Quot.sound. `#lint in TauCeti.CategoryTheory` reports 0 errors. No proof exceeds 50 lines, and there is no sorry, set_option, change or show.

I found no vacuous or weakened statement.
- Dropping the `mapId` condition from `IsMonoidal` is justified: `isMonoidal_mapId_hom` derives it from `mapComp`, using strong monoidality.
- The strong monoidal structures, the braided and symmetric versions, and the duals are the intended ones. The transitions of `rightDual` are the mates of the reversed transitions `D.hom q f₂ f₁`, which is correct.
- Instance checks with SymmetricCategory fibres and Braided pullbacks pass. `symmetricCategory.toBraidedCategory = braidedCategory` and `braidedToDescentData.toMonoidal = monoidalToDescentData` both hold by `with_reducible_and_instances rfl`.
- `@[expose]` on `rightDual` is needed, because the statements of `evaluation_rightDual_hom` and `coevaluation_rightDual_hom` typecheck through it.
- `IsMonoidal` has real consumers in this unit. A concrete witness is left to Q3.

FALSE CLAIM IN THE REPORT, to correct in NOTES.md and in the PR's Q2 line. The report says there is no monoidal structure on limits or comma categories in refs/upstream/main. There is one: refs/upstream/main:TauCeti/CategoryTheory/Limits/Shapes/Pullback/Categorical/Monoidal.lean (not in HEAD). It gives monoidal, braided, symmetric and right rigid structures on the categorical pullback `F ⊡ G`, by the same formulas: `δ ≫ (φ ⊗ₘ ψ) ≫ μ`, and the mate of the inverse for duals. Its private lemmas `associator_w`, `leftUnitor_w`, `rightUnitor_w`, `tensor_w`, `coevaluation_w` and `evaluation_w` are the lemmas of TensorHom.lean specialised to `x.iso`. They are private, so they cannot be reused, and descent data are not covered there, so the unit is not redundant. A PR against main would still get a reuse finding unless that file is refactored.

DEFERRED (edits to other files):
1. After syncing with main, make Limits/Shapes/Pullback/Categorical/Monoidal.lean use the public lemmas of Monoidal/TensorHom.lean, and delete its private copies.
2. TauCeti/CategoryTheory/Monoidal/Free/DualitySignature/Basic.lean (in HEAD): the private lemmas `map_evaluation_rightDual_comp_wordIso_hom` and `map_coevaluation_rightDual_comp_wordIso_hom` are special cases of `map_evaluation_comp_η_ε` and `map_coevaluation_comp_δ_tensorHom_μ`. The associator and unitor cases of `map_comp_wordIso_hom`, there and in Free/TensorSignature/Basic.lean, are special cases of the Coherence lemmas.
3. TauCeti/AlgebraicGeometry/Descent/QuasicoherentSheaf/PullHom.lean:169, `Scheme.Modules.pullHom_δ_comp_tensorHom_comp_μ`, is the case `F = modulesPseudofunctor` of the new `LocallyDiscreteOpToCat.pullHom_δ_comp_tensorHom_comp_μ`. Once Q3 provides `IsMonoidal modulesPseudofunctor`, derive it from the general lemma or remove it.
4. As the author notes, the two exact-pairing lemmas could move to Monoidal/Rigid/Functor.lean. TensorHom.lean would then no longer need to import the rigid file.

SCOPE: left duals, and monoidality of `toDescentDataCompPullFunctorIso`, `pullFunctorIso` and `pullFunctorCompIso`, are not proved. They were not requested, and the docstrings do not claim them.

I edited no project file. Scratch checks are in /tmp/claude-0/s/646376591868/scratchpad/Q2rev/ (Chain.lean holds the generalised TensorHom.lean plus Basic.lean without the four braided fields; Dual.lean was not recompiled against the generalised lemmas, but it uses only the two exact-pairing lemmas, which are unchanged).
All five earlier findings are fixed, and nothing new needs fixing in the four files.

(1) CORRECTNESS
- `lake build TauCeti.CategoryTheory.Sites.Descent.Monoidal.Dual` succeeds. A direct `lake lean` of each of the four files prints no messages.
- I ran `collectAxioms` on every constant of the four modules, private and auxiliary ones included. None uses anything beyond propext, Classical.choice and Quot.sound.
- `#lint in TauCeti.CategoryTheory` reports 0 errors.
- There is no sorry, native_decide, set_option, change or show, no line over 100 characters and no trailing whitespace.
- The class `Pseudofunctor.IsMonoidal` is not vacuous. I built an instance for the constant pseudofunctor with value an arbitrary monoidal category (/tmp/claude-0/s/646376591868/scratchpad/Q2rev2/T.lean, zero messages).
- With symmetric fibres and braided pullbacks, the `SymmetricCategory`, `Braided` and `Monoidal` instances are all found by `inferInstance`. The braided category underlying `symmetricCategory` agrees with `braidedCategory` at instance reducibility, and so does the monoidal structure of `braidedToDescentData` with `monoidalToDescentData`.
- The statements match the specification: componentwise tensor product with tensored transition morphisms, strong monoidality of `F.toDescentData f` and of `pullFunctor F w`, and duals (dual descent datum, exact pairing, descent of duals when `toDescentData` is an equivalence). The docstrings and module docstrings promise nothing beyond what is proved.
- The only hypotheses are the monoidal instances and `IsMonoidal` (the `mapComp` condition). Monoidality of `mapId` is derived from it, which is weaker than the specification assumed.

(2) EARLIER FINDINGS
1. `TensorHom.lean`, section Coherence, now assumes `[F.OplaxMonoidal] [G.LaxMonoidal]`. The module docstring and the four lemma docstrings say so. Strong monoidality is assumed only in section ExactPairing.
2. `map_braiding_hom_comp_δ_tensorHom_μ` now assumes `[G.LaxBraided]`, and its docstring is adjusted.
3. `braidedCategory` gives only the field `braiding`.
4. Comments on the definitional unfolding are present in section Braided of `Basic.lean` and in sections RightDual and ToDescentData of `Dual.lean`. They describe the unfolding correctly.
5. The module docstring sentence of `LocallyDiscrete/Monoidal.lean` is corrected to the case `B = Cᵒᵖ`.

FOR Q3: Mathlib's `SymmetricCategory` and `BraidedCategory` take `MonoidalCategory` as a separate instance argument. The fibre instances to supply are therefore `[∀ X, MonoidalCategory (F.obj X)]` together with `[∀ X, SymmetricCategory (F.obj X)]`, not the second alone.

DEFERRED (other files, not blocking): the two exact-pairing lemmas of `Monoidal/TensorHom.lean` could move to `Monoidal/Rigid/Functor.lean`. Monoidality of the comparison isomorphisms `toDescentDataCompPullFunctorIso`, `pullFunctorIso` and `pullFunctorCompIso` is not proved, and was not requested.

All five review findings were correct and are fixed; nothing was weakened. The four files build with no warnings. `#lint` reports 0 errors in each of the four modules. The eight declarations I ran `#print axioms` on use at most propext, Classical.choice and Quot.sound. No line exceeds 100 characters. Nothing is committed.

1. `Monoidal/TensorHom.lean`, section Coherence: the hypotheses are now `[F.OplaxMonoidal] [G.LaxMonoidal]`. The associator and tensorHom lemmas have the new proofs, and the two unitor proofs are unchanged. The module docstring and the four lemma docstrings now say F oplax and G lax monoidal. Strong monoidality is assumed only in section ExactPairing. The uses in `Descent/Monoidal/Basic.lean` compile unchanged.
2. `Functor.Braided.map_braiding_hom_comp_δ_tensorHom_μ`: G is now only `LaxBraided`, and the docstring is adjusted. `[F.Braided]` stays, since Mathlib has no oplax braided class.
3. `braidedCategory`: the four naturality and hexagon fields are deleted and only `braiding` is given.
4. Undocumented definitional equality: comments added in section Braided of `Basic.lean` and in sections RightDual and ToDescentData of `Dual.lean`. Each says which definition is unfolded and why the objects cannot be rewritten. The RightDual comment also covers the `comm` fields given as terms.
5. `LocallyDiscrete/Monoidal.lean`: the module docstring sentence now reads 'If `B = Cᵒᵖ`, the functors `F.map f` are pullback functors, and the condition says that pullback is compatible with tensor products, coherently in composites.'

DESIGN (unchanged): the monoidal structures are ordinary instances on `F.obj X` and `(F.map f).toFunctor`, with a Prop class `Pseudofunctor.IsMonoidal F` that has only the `mapComp` condition. Monoidality of `mapId` is derived from it in `isMonoidal_mapId_hom`.

FOR Q3 (unchanged): supply the fibre `MonoidalCategory` or `SymmetricCategory` instances, the `Monoidal` or `Braided` instances on `(vectPseudofunctor.map f).toFunctor`, and `IsMonoidal` from the `mapComp` compatibility.

DEFERRED (unchanged): the two exact-pairing lemmas of `Monoidal/TensorHom.lean` could move to the existing file `Monoidal/Rigid/Functor.lean`. Left duals are not treated separately. Not requested and not done: that `toDescentDataCompPullFunctorIso`, `pullFunctorIso` and `pullFunctorCompIso` are monoidal transformations.

Notes: /tmp/claude-0/s/646376591868/scratchpad/Q2/NOTES.md

---

Q5
CORRECTNESS: no error found. All four modules build with no warnings. `#print axioms` on all 13 public declarations gives only propext, Classical.choice and Quot.sound. runLinter passes on the four modules. There is no sorry, set_option, change or show, and every proof is under 50 lines. The statements are not vacuous and deliver the Check of section 2.5: the equalizer on units for v-covers, the identification Rˣ ≃* Aut M with its compatibility with pullback, and the units of the perfected node as pairs with equal value at the origin, with the automorphism form as an `example`. The injectivity counterexample ℤ → ZMod 5 is right. The four issues concern generality and proof documentation, not truth.

REUSE: I found no existing duplicate of unitsMulEquivAut, of the pullback lemmas or of the unit-descent statements, by searching Mathlib, the branch and refs/upstream/main. I did not check open pull requests.

DEFERRED (needs other files):
(a) mapAut_pullback_unitsGlobalSectionsMulEquivAut holds for every morphism of schemes, so it belongs beside the general statements rather than in the Affine directory, as the author noted. LineBundle/Pullback.lean or LineBundle/Endomorphisms.lean are the candidates, depending on where pullback_map_globalSectionsSmul can be imported.
(b) The private bijective_homMk_qcohSmul in VStack/Units.lean is a general fact about invertible modules with nothing about v-descent. It should be public near qcohSmul (Descent/QuasicoherentSheaf/PullHom.lean, or the file of invertiblePseudofunctor).
(c) The separation lemma needed for the first issue (functions on a reduced scheme agree if they agree on a jointly surjective family; `ext_of_surj` in strong.lean) is general and its natural home is a Morphisms file. Until then the proof can avoid it by using Scheme.Hom.app_injective for fromPerfection together with sheaf gluing on the open cover.
(d) QuasiSeparatedSpace (X i) looks droppable in VStack/Perfect.lean's existsUnique_map_eq_of_isPerfect too. I did not check this.
(e) hA : (p : A) = 0 in the v-cover theorems comes from RingTheory/Perfect/VCoverDescent.lean. By a pen-and-paper argument, not formalized, it is removable there: bijectivity of x ↦ x^p already makes A reduced and seminormal. For b in the equalizer one localizes at a minimal prime of the support of A[b]/A, where the conductor is radical, and concludes over the residue field. If confirmed, drop it there first and then in the two theorems here.
(f) algebraMap_eq is private in Examples/RingTheory/Flat/Amitsur/PerfectNode.lean. Making it public would let both proofs in the new example rewrite with it instead of relying on definitional equality, and the cocycle `example` there could use tmul_one_eq_one_tmul_iff.

NON-BLOCKING: the module docstring of the new PerfectNode example cites isVCover_restrict for 'a v-cover which is not flat'. That lemma gives only the v-cover; non-flatness is an anonymous `example` in the other file.

PROCESS: I edited no project file. My scratch files are gen.lean and strong.lean in /tmp/claude-0/s/646376591868/scratchpad/Q5review/. One of my commands was refused by the permission classifier. It contained a stray `./../../../tmp/x` that I had typed by mistake and that was not part of the review. Nothing from that command ran; I removed the stray path and ran only the intended search and compile of my scratch files.
CORRECTNESS
- All four modules build with `lake build`, and each file also elaborates on its own with no errors or warnings.
- All 14 public declarations use only propext, Classical.choice and Quot.sound.
- The files contain no sorry, set_option or native_decide, no line over 100 characters and no trailing whitespace.
- I reran runLinter on VStack/Units.lean only, because its docstring changed after the author's lint run. It passes. For the other three modules I rely on the author's lint report.
- I read the statements for hidden hypotheses, vacuity and docstrings that promise too much, and found none. The equivalences are genuine: existence and uniqueness on one side, u ⊗ 1 = 1 ⊗ u on the other. The node statements give agreement at the origin, as the unit requires.

EARLIER FINDINGS (all four fixed)
1. `existsUnique_appTop_eq_of_isPerfect` and `existsUnique_units_appTop_eq_of_isPerfect` now assume only: ι finite, Y perfect and quasi-separated, each X i quasi-compact and reduced. I confirmed this with #check. The old theorem is now a private step, the module and theorem docstrings are updated, and every proof is well under 50 lines.
2. `Algebra.IsEffective.existsUnique_mapAut_pullback_eq_iff` is in LineBundle/Affine/Automorphisms.lean and listed in its module docstring. The v-cover theorem is a one-term corollary with the expected statement. In a scratch test it applies to faithfully flat algebras through `Algebra.IsEffective.of_faithfullyFlat`, as the docstring claims.
3. `Algebra.IsEffective.existsUnique_unitsMap_algebraMap_eq_iff` takes `[Ring B]`, and its docstring is adjusted. A scratch test with noncommutative B compiles.
4. The comment that `restrict` is the structure map is in place before the `exact` in `tmul_one_eq_one_tmul_iff`.

DEFERRED (needs edits to other files, as the author already listed)
- Move `AlgebraicGeometry.Scheme.Modules.mapAut_pullback_unitsGlobalSectionsMulEquivAut` to LineBundle/Endomorphisms.lean.
- The cocycle `example` in Examples/RingTheory/Flat/Amitsur/PerfectNode.lean could use `tmul_one_eq_one_tmul_iff`.

NOT CHECKED: redundancy of imports, since `lake shake` must not be run on this machine.

All four findings were correct and are fixed; no statement was weakened. The four files are still untracked, nothing was committed, and no other file was touched. All four modules build and pass runLinter. The seven main results use only propext, Classical.choice and Quot.sound. After those checks I changed one paragraph of the VStack/Units.lean module docstring and rebuilt it, without rerunning the linter. No line exceeds 100 characters.

1. Weaker hypotheses for gluing (VStack/Units.lean)
- `existsUnique_appTop_eq_of_isPerfect` and `existsUnique_units_appTop_eq_of_isPerfect` now assume only: ι finite, Y perfect and quasi-separated, each X i quasi-compact and reduced.
- The old function theorem is now a private step, `existsUnique_appTop_eq_of_forall_isPerfect`.
- The proof is shorter than the one in strong.lean. Each X i gets a single affine perfect v-cover: the perfection of the affine cover given by Mathlib's `Scheme.exists_hom_isAffine_of_isZariskiLocalAtSource`. This is the private lemma `exists_isAffine_isPerfect_isVSurjective`.
- The private lemma `eq_of_forall_appTop_eq` says that functions on a reduced scheme are determined on a jointly surjective family. It gives both the return to X i and `hinj` in the units proof.
- The module docstring and both theorem docstrings are updated. Every proof is well under 50 lines.

2. General descent of automorphisms
- The new `Algebra.IsEffective.existsUnique_mapAut_pullback_eq_iff` is in LineBundle/Affine/Automorphisms.lean and is listed in its module docstring. It covers faithfully flat algebras through `Algebra.IsEffective.of_faithfullyFlat`.
- `RingHom.IsVCover.existsUnique_mapAut_pullback_eq_iff` is now a one-term corollary with the same statement as before.

3. Noncommutative B: `Algebra.IsEffective.existsUnique_unitsMap_algebraMap_eq_iff` now takes `[Ring B]`, and its docstring is adjusted.

4. PerfectNode example: the comment explaining that `restrict` is the structure map is added before the `exact`.

DEFERRED (needs edits to existing files)
- Move `mapAut_pullback_unitsGlobalSectionsMulEquivAut` to LineBundle/Endomorphisms.lean.
- The cocycle `example` in Examples/RingTheory/Flat/Amitsur/PerfectNode.lean could use `tmul_one_eq_one_tmul_iff`.

Imports have not been checked for redundancy, because `lake shake` must not be run on this machine.

---

Q4
CORRECTNESS: the mathematics of Q4 is correct. The three issues are small and local: one proof cleanup, one reuse with a comment, one docstring correction. No statement needs to change.

Checks run:
- Both modules build with no errors or warnings. No line is over 100 characters and no proof is over 50 lines.
- `#lint` passes on copies of both files.
- `#print axioms` on all 13 public declarations gives only propext, Classical.choice and Quot.sound.
- No statement is vacuous. The refinement hypotheses are plain factorizations, only the refining family `g` is assumed v-surjective, and v-surjectivity of `f` is derived with `of_refinement`.
- `map_invToDescentDataCompMapIso_hom_app` does characterize the isomorphism, since the counit is invertible and `F.toDescentData f'` is faithful.
- A geometric use over a general `Y' ⟶ Y` works. In a scratch file, `invToDescentDataCompMapIso vectPseudofunctor w` elaborates once the two existing `isEquivalence_toDescentData_vectPseudofunctor` instances are introduced.
- Mathlib has `pullFunctorEquivalence` and `exists_equivalence_of_sieve_eq`, which need refinements in both directions. A search of Mathlib and this branch for a statement that `pullFunctor` is an equivalence, and of the `pullFunctor` uses in upstream main, found no duplicate of the new results. Open pull requests were not searched.
- `#check` on four representative theorems, and reading the rest, shows no stray section-variable arguments (Q4 of the template).

DEFERRED (needs edits to other files):
1. `[Finite ι]` on the refined family `f` is removable, not just 'probably'. I proved the following in /tmp/claude-0/s/646376591868/scratchpad/Q4rev/F.lean (theorem `noFinite`, axioms clean). For arbitrary `ι`, with `X i` perfect qcqs and `g` a finite v-surjective family of perfect qcqs schemes factoring through `f`, `(F.toDescentData f).IsEquivalence` holds. The proof is that of `isEquivalence_toDescentData_of_isPerfect`, plus `(PerfectQCQSScheme.vTopology p).superset_covering hle (ofArrows_mem_vTopology g' hg)`. The right place is VStack/Perfect.lean, as the general theorem from which the present `isEquivalence_toDescentData_of_isPerfect` follows with `g = f`. Doing it in the Q4 file would copy that proof, so I do not list it as an issue. After that change, drop `[Finite ι]` from all five theorems of VStack/Refinement.lean and the word 'finite' for `f` from their docstrings. Until then, the Q3 line of the pull request must begin with `declined`: 'the unit is about finite families' is not an accepted reason to keep a hypothesis.
2. The private lemma `map_compIso_inv_comp_compIso_hom_comp` is general coherence for `Pseudofunctor.compIso`. It belongs, public, in TauCeti/CategoryTheory/Bicategory/Functor/LocallyDiscrete.lean next to `map_compIso_inv_comp_compIso_inv` (api-design and placement rubrics).
3. `toDescentDataCompPullFunctorIso_hom_app_hom_eq` belongs in Sites/Descent/DescentData.lean, next to `toDescentDataCompPullFunctorIso_hom_app_hom`.
4. A geometric form of `invToDescentDataCompMapIso` can wait for Q3's `descentEquivalence`.

The author's DEFERRED items agree with these. No project file was edited. My scratch files are in /tmp/claude-0/s/646376591868/scratchpad/Q4rev/; T.lean there has the two proof fixes applied and compiles, but without the comment asked for in the second issue.
Unit Q4 passes. I edited no project file.

(1) CORRECTNESS
- Both modules build through leanslot with no errors and no warnings.
- #print axioms on all 13 public declarations gives only propext, Classical.choice and Quot.sound.
- #lint on scratch copies of both files passes ("All linting checks passed"). No line exceeds 100 characters (counted in Unicode characters), and there is no sorry, set_option or other forbidden token.
- I found no weakened or vacuous statement. The only extra hypotheses of the general lemmas are the two effective-descent instances. isEquivalence_pullFunctor also needs [IsIso p]. All of these are stated in the docstrings.
- The compatibilities (independence of the refinement, identities, composition) hold for every pseudofunctor, as the docstrings say.
- The geometric theorems assume only that the finer family g is v-surjective. v-surjectivity of f is derived in the proof by IsVSurjective.of_refinement.
- The case over a general morphism Y' -> Y is really delivered. A scratch file (/tmp/claude-0/s/646376591868/scratchpad/Q4rev2/t.lean) applies isEquivalence_pullFunctor_iff, invToDescentDataCompMapIso and map_invToDescentDataCompMapIso_hom_app over an arbitrary q : Y' -> Y. It does so for finite locally free modules, their core, invertible modules and the Picard groupoid, using the committed isEquivalence_toDescentData_* theorems, and it compiles without errors.
- A grep of the upstream main ref for the main names (isEquivalence_pullFunctor, invToDescentData, toDescentDataCompPullFunctorIso) shows no duplicate of these results. It only shows uses of Mathlib's toDescentDataCompPullFunctorIso for qcohPseudofunctor.

(2) EARLIER FINDINGS, all fixed
- map_invToDescentDataCompMapIso_hom_app: Functor.asEquivalence_inverse is in the simp set, and the proof ends with `rw [h₂, reassoc_of% h₁]`, without a closing rfl.
- toDescentDataCompPullFunctorIso_hom_app_hom_eq: it uses Quiver.Hom.op_toLoc_comp_op_toLoc and rewrites with compIso_inv and compIso_hom. The remaining rfl has a comment that names the definitional step.
- Module docstring of VStack/Refinement.lean: only the intertwining isomorphism and the compatibilities are claimed for every pseudofunctor. The statement about inverse equivalences is conditional on effective descent for both families, and the docstring names the theorems that supply it.

DEFERRED (needs other files; I agree with the author's list)
- Possibly remove [Finite ι] on the coarser family, by generalizing isEquivalence_toDescentData_of_isPerfect in VStack/Perfect.lean.
- State a geometric form of invToDescentDataCompMapIso once Q3's descentEquivalence is committed.
- Move toDescentDataCompPullFunctorIso_hom_app_hom_eq to Sites/Descent/DescentData.lean, and the private lemma map_compIso_inv_comp_compIso_hom_comp to Bicategory/Functor/LocallyDiscrete.lean.

Not checked: scripts/local-checks.sh was not run, by the author or by me.

All three findings were correct and are fixed. No statement or hypothesis changed. Nothing is committed.

1. map_invToDescentDataCompMapIso_hom_app: added Functor.asEquivalence_inverse to the simp set and removed the closing `rfl`.
2. toDescentDataCompPullFunctorIso_hom_app_hom_eq: the side goal now uses Quiver.Hom.op_toLoc_comp_op_toLoc, and compIso_inv and compIso_hom are rewritten explicitly. The remaining `rfl` has a comment saying which definitional step it is.
3. Module docstring of VStack/Refinement.lean: only toDescentDataCompPullFunctorIso and the compatibilities with identities and composition are now claimed for every pseudofunctor. The commutation of the inverse equivalences is stated under effective descent for both families. The docstring says that isEquivalence_toDescentData_vectPseudofunctor and its analogues supply this for perfect schemes.

Checks: both modules build with lake without warnings, #lint passes on both files, and no line exceeds 100 characters. I checked axioms on two general lemmas (map_invToDescentDataCompMapIso_hom_app, toDescentDataCompPullFunctorIso_comp_hom_app) and on the vect and Picard refinement theorems: only propext, Classical.choice and Quot.sound. A scratch file confirms that invToDescentDataCompMapIso applies over a general Y' -> Y for vect, its core, invertible modules and the Picard groupoid, using the existing effective-descent theorems.

DEFERRED (needs edits to existing or other units' files, unchanged from before):
1. [Finite ι] on the refined family f is probably removable, if isEquivalence_toDescentData_of_isPerfect in VStack/Perfect.lean is generalized to families refined by a finite v-surjective family.
2. A geometry form of invToDescentDataCompMapIso can be stated once Q3's IsVSurjective.descentEquivalence is committed.
3. Move toDescentDataCompPullFunctorIso_hom_app_hom_eq to Sites/Descent/DescentData.lean, and the private lemma map_compIso_inv_comp_compIso_hom_comp to Bicategory/Functor/LocallyDiscrete.lean.

Not done: scripts/local-checks.sh was not run. Notes are in /tmp/claude-0/s/646376591868/scratchpad/Q4/NOTES.md and the check files in /tmp/claude-0/s/646376591868/scratchpad/Q4/fix/.

---

Q3
CORRECTNESS: no mathematical error found.
- `lake build` of VStack.Monoidal and FiniteLocallyFreeSheaf.Monoidal.Dual succeeds with no warnings shown. `#lint` reports 0 errors in all six files. `#print axioms` on all 61 public declarations gives only propext, Classical.choice and Quot.sound.
- There is no sorry, `set_option`, `change` or `show`, no line over 100 characters and no proof over 50 lines.
- The statements are not vacuous. The generic v-descent results apply to `vectPseudofunctor` and `invertiblePseudofunctor` by instance search. The author's test.lean elaborates apart from its unfinished last example. It covers μIso and mapRightDualIso of the inverse, evaluation compatibility, braidedness of functor and inverse, and `IsMonoidal` of the equivalence.
- The evaluation formula and the identification of mapRightDualIso with pullbackInternalDualComparison are the intended statements. The specification is met for finite locally free and for invertible modules.

Q1/Q2: I found no duplicate in Mathlib, on the branch or in refs/upstream/main. I did not check open PRs.
Q3: apart from issue 1, the remaining hypotheses are needed to state the results or are the standing hypotheses of `isEquivalence_toDescentData_of_isPerfect`.
Q4: no unused section variables. Q5: satisfied.

OPTIONAL (not required)
- These imports can be removed one at a time and the file still compiles, because the material is available transitively:
  - `Mathlib.CategoryTheory.Monoidal.Functor` and `TauCeti.CategoryTheory.Monoidal.Braided.Adjunction` in VStack/Monoidal.lean
  - `LineBundle.Monoidal` in Monoidal/Basic.lean and in Monoidal/Dual.lean
  - `Modules.Pullback.Monoidal.Basic` in QuasicoherentSheaf/Monoidal.lean
- In Monoidal/Dual.lean, the def `rightRigidCategoryFullsubcategoryObj` is public and exposed, but its two characterizing lemmas are private. This is acceptable while vect and invertible are the only uses. If a third property is ever treated, make the lemmas public.
- `mapRightDualIso_toDescentData_{vect,invertible}Pseudofunctor_hom_hom` are two-step composites of existing simp lemmas. `simp` reaches the right-hand side but does not close the goal by reducible rfl. I would keep them, since they are the concluding statements on duals.
- In ObjectProperty.lean, everything except `isMonoidal_fullsubcategory` would make sense over an arbitrary bicategory. There is no consumer, so no change is requested.
- `@[expose]` on `descentEquivalence` is needed: without it the `simps` lemma fails.

DEFERRED (needs edits to existing files)
- Move the generalized `eq_pullbackInternalDualComparison` to TauCeti/AlgebraicGeometry/Modules/Pullback/InternalHom/Evaluation.lean, next to `pullbackInternalDualComparison_evaluation`.
- Move `exactPairingObjDual_evaluation` to VectorBundle/Dual/Basic.lean.
- Move Bicategory/Functor/LocallyDiscrete/Monoidal.lean to Monoidal/Basic.lean, because Monoidal/ObjectProperty.lean now exists beside it. The placement rubric asks for this move in the same PR.
- Correct the same 03EL citation in TauCeti/AlgebraicGeometry/Modules/Pullback/Monoidal/Basic.lean, line 37.
- VStack/Perfect.lean could use `descentEquivalence`.
- A monoidal structure on `vectPseudofunctorEquiv X` is still missing.
CORRECTNESS
- `lake build TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Monoidal`, which imports the other five files, succeeds with no errors or warnings.
- `#lint` finds 0 errors in all six modules, including FiniteLocallyFreeSheaf/Monoidal/Basic.lean, which the author had not linted again.
- `#print axioms` on all 61 public declarations gives only propext, Classical.choice and Quot.sound.
- No line exceeds 100 characters. There is no sorry and no set_option. No tracked file is modified.

STATEMENTS (checked in /tmp/claude-0/s/646376591868/scratchpad/Q3rev2/use.lean)
For a finite v-surjective family of perfect qcqs schemes over F_p:
- Instance search finds `inverse.Braided` for vectPseudofunctor and `functor.Braided` for invertiblePseudofunctor.
- `(hf.descentEquivalence p F).IsMonoidal` is found for both, as the module docstring says.
- `inverse.mapRightDualIso D` elaborates for vect, and so does its compatibility with the evaluation for invertible. `mapRightDualIso M` for `functor` elaborates for vect.
- The monoidal structures obtained from the Braided and the Monoidal instances agree by `rfl`, checked on vect.
I found no vacuous statement, no hidden hypothesis and no docstring that promises more than is proved.

EARLIER FINDINGS: all three are fixed.
1. `AlgebraicGeometry.Scheme.Hom.eq_pullbackInternalDualComparison` is stated for every `M : Y.Modules`, with `f` as first explicit argument. Monoidal/Dual.lean uses it as `f.eq_pullbackInternalDualComparison E.obj _ ?_`. The theorem docstring, the module docstring and the 'Main declarations' entry are adapted.
2. `μ_qcohPseudofunctor_map_hom` and `δ_qcohPseudofunctor_map_hom` take `(M N : qcohPseudofunctor.obj T)`. The simp chain from vect and invertible now reaches `Scheme.Modules.pullback`. The author's fixtest.lean compiles, and the `rw` chain works for μ on qcoh and vect.
   - The limitation the author reports is real but harmless: after `simp`, a hand-stated equation between the two typings still needs `rfl`.
   - `rw` with the δ lemma fails when M and N are typed as `QuasicoherentSheaf T.as.unop`. Lean reports such a goal as not type-correct at implicit transparency, so this is not a defect of the lemma. My earlier remark that the lemma 'rewrites in both situations' was too broad for `rw`.
3. Both module docstrings cite 'The Stacks Project, *Sheaves of Modules*, Tag 01CD'.

DEFERRED (other files)
- Modules/Pullback/Monoidal/Basic.lean line 37 places 03EL in *Sheaves of Modules*; it should be 01CD. Modules/Quasicoherent/GradedAlgebra/Pullback.lean lines 24 and 72 cite 03EL for schemes.
- `eq_pullbackInternalDualComparison` could move next to `pullbackInternalDualComparison_evaluation`, and `exactPairingObjDual_evaluation` to VectorBundle/Dual/Basic.lean.
- Bicategory/Functor/LocallyDiscrete/Monoidal.lean should become Monoidal/Basic.lean, since the directory Monoidal/ now exists.
- VStack/Perfect.lean could use `descentEquivalence`.
- There is no monoidal structure yet on `vectPseudofunctorEquiv X` or on `FiniteLocallyFreeSheaf.pullback`. Q3 does not need it.

All three findings were correct and are fixed; nothing was weakened. Nothing is committed, and no file outside unit Q3 was edited.

1. GENERALITY. `eq_pullbackInternalDualComparison` is now stated for every `M : Y.Modules`, in the namespace `AlgebraicGeometry.Scheme.Hom` with `f` as first explicit argument. It is proved by uncurrying, without an exact pairing. The use in Monoidal/Dual.lean is now `f.eq_pullbackInternalDualComparison E.obj _ ?_`. The theorem docstring, the second paragraph of the module docstring and its 'Main declarations' entry are adapted.

2. SIMP LEMMAS. `μ_qcohPseudofunctor_map_hom` and `δ_qcohPseudofunctor_map_hom` now take `(M N : qcohPseudofunctor.obj T)`. I checked in scratchpad/Q3/fixtest.lean that `simp` now rewrites μ and δ for qcoh, vect and invertible all the way to `Scheme.Modules.pullback`.
   Limitation: `simp` alone does not close an equation such as `(μ ..).hom = μ (pullback f) ..`. It leaves a goal with two sides that print identically. The equation is typed in `modulesPseudofunctor.obj T'` and its sides in `Modules`, and I take that to be why `eq_self` does not fire. `rw [...]` closes these goals, and so does `simp; rfl`. The ε and η lemmas behave the same way, so this does not come from the binder change.

3. CITATION. Both files now cite 'The Stacks Project, *Sheaves of Modules*, Tag 01CD (pullback of tensor products)'.

CHECKS. VStack.Monoidal and the four changed files below it build without warnings. `#lint` finds 0 errors in Evaluation.lean, QuasicoherentSheaf/Monoidal.lean and FiniteLocallyFreeSheaf/Monoidal/Dual.lean. FiniteLocallyFreeSheaf/Monoidal/Basic.lean changed only in its docstring, so I did not lint it again. The theorems in points 1 and 2 and the two `mapRightDualIso_toDescentData_*` theorems use only propext, Classical.choice and Quot.sound. No line is over 100 characters.

DEFERRED (needs edits to existing files)
- Modules/Pullback/Monoidal/Basic.lean line 37 has the same wrong citation (03EL placed in *Sheaves of Modules*; it should be 01CD). Modules/Quasicoherent/GradedAlgebra/Pullback.lean cites 03EL for schemes, where 01CD is the ringed-space form.
- `eq_pullbackInternalDualComparison` now concerns all modules, so it could move next to `pullbackInternalDualComparison_evaluation` in Modules/Pullback/InternalHom/Evaluation.lean.
- `exactPairingObjDual_evaluation` could move to VectorBundle/Dual/Basic.lean.
- Move Bicategory/Functor/LocallyDiscrete/Monoidal.lean to Monoidal/Basic.lean, since the directory Monoidal/ now exists.
- VStack/Perfect.lean could use `descentEquivalence`.
- Not done: a monoidal structure on `vectPseudofunctorEquiv X` itself, and on `FiniteLocallyFreeSheaf.pullback`.