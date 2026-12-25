G5e (reviewer): Reviewed /home/user/TauCeti/TauCeti/AlgebraicGeometry/Descent/Perfection/Blowup/Basic.lean (3 public theorems, 1 private) against reuse, api-design, generality, placement, naming, documentation, attribution, proof-quality and Q1-Q5. No finding that a Tau Ceti reviewer would block on and that can be fixed in this file.

WHAT WAS CHECKED
- Test file: /tmp/claude-0/s/646376591868/scratchpad/G5e-review/A.lean, elaborated against the built olean with no errors. It has #check of all three theorems, #print axioms of the ring form (propext, Classical.choice, Quot.sound only), and two examples used below.
- Q1/Q2: I searched Mathlib, the working tree and refs/upstream/main for IsStackFor results on blowups or perfections, abstract blowup squares, toImage/ker.subschemeι identifications, iso-locus factorizations and affine Zariski covers in C_p. Nothing replaces any of the four declarations. Upstream main has no abstract blowup square or vectPseudofunctor material. I could NOT search open PRs (gh search is refused in this session), so the author must do that part of Q2 before filling in the PR block.
- Q4: #check shows no stray section binders. The ring form does not pick up S or [IsLocallyNoetherian S.obj].
- Q5: the longest proof is about 26 lines. There is no undocumented change/show; the inferInstanceAs uses only cross ObjectProperty.homMk.
- Names match the siblings (isStackFor_perfection_comp_vectPseudofunctor_...). The docstrings claim no more than is proved, and the degenerate cases in the module docstring are right. BS17 Theorem 4.1 is cited and no roadmap reference appears.

FOR THE Q3 LINE OF THE PR (not blocking)
1. In isStackFor_perfection_comp_vectPseudofunctor_blowupToBase_specMap, hI : (p : R ⧸ I) = 0 follows from hR. The statement also elaborates without it, with `(by simpa using congrArg (Ideal.Quotient.mk I) hR)` as the third argument of specMap (tested). I do not ask for the change: specMap takes both vanishing proofs, Scheme.Hom.perfection on main does the same, and every sibling and the consumer hypothesis hblowup of NoetherianInduction.lean use this shape. Proof irrelevance makes both forms interchangeable. Record it as `declined` with that reason, not as `kept`.
2. hJ, hA and IsLocallyNoetherian S.obj in the abstract blowup square theorem, and `ker = I` (rather than support I ⊆ range j) in the ideal sheaf form, have no counterexample: the full v-descent theorem (BS17 Theorem 4.1 (ii)) makes the statements true without them. They are inputs of the step that proves that theorem. The Q3 line must therefore begin `declined` and say this.

DEFERRED (needs other files or files on main)
- Morphisms/IsoLocus.lean (on main): add "if Set.range v ⊆ f.isoLocus then pullback.snd f v is an isomorphism", hence v factors through f. It is inlined at lines 122-129. IsoLocus.lean has preimage_isoLocus_le_of_isPullback and isPullback_of_isIso_of_range_subset_isoLocus, but not this form.
- Morphisms/AbstractBlowupSquare.lean: add a version of isAbstractBlowupSquare_blowup for an arbitrary closed immersion j with j.ker = I. This would absorb lines 181-194. The fact `inv j.toImage ≫ j = j.ker.subschemeι` is also proved inline in Blowup/CenterFiber.lean on upstream main (around line 169), so it deserves a named lemma.
- Sites/VTopology.lean: the object of C_p on a compact open W of S, with its inclusion, is built here (lines 154-158) and as the private opensObj/opensι in Descent/Perfection/Blowup/Local.lean. Make it one public definition, ideally with a lemma giving a Zariski covering by affine opens W s ≤ U s from a neighbourhood assignment U.
- Descent/PerfectionFppf.lean and Descent/PerfectionLimit.lean sit beside the directory Descent/Perfection/. By the placement rubric they should become Perfection/Fppf.lean and Perfection/Limit.lean.

---

E2d (reviewer): All five files were read in full against the reuse, api-design, generality, placement, naming, documentation, attribution and proof-quality rubrics and Q1-Q5. The five issues are local. The replacements for the reuse, proof-quality and import issues were compiled; the namespace rename was not.

No other blocking finding:
- I found no Mathlib or upstream/main duplicate of the main theorems. Upstream LineBundle/GeometricPushout.lean covers only uniqueness for invertible sheaves on geometric pushouts. GluingPair.lean and Descent/QuasicoherentSheaf/Fpqc.lean (`nonempty_iso_of_pair`) treat fpqc covers only.
- Every proof is at most 50 lines, and I found no unused section variable.
- References are present, and the names of the two perfection theorems match the siblings in Descent/Perfection.

Q3 notes for the PR body:
- **Counterexamples for kept hypotheses.**
  - Perfection theorem, surjectivity of g₁: take R = D x k, B₂ = k, and D ⟶ B₁ a proper localization. The pair is then not surjective on Spec.
  - Perfection theorem, `ker g₁ * ker g₂ ≤ nilradical R`: without it the pair need not cover Spec R.
  - `exists_iso_pullback_specMap_of_isPullback`, `hq`: the rings k = k[x] ∩ k[1/x] inside k[x,1/x] with O(1).
  - `exists_iso_pullback_of_bijective_lift`, quasi-coherence of M or N: a nonzero module with zero global sections.
- **`declined` line 1.** `vectPseudofunctor_isStackFor_pairArrows_specMap` is true with only one of q₁, q₂ surjective. For q₁ surjective, A₁ ⊗_A A₁ ⟶ A₁ x (Q ⊗_{A₂} Q) is injective. The two-surjection form is the stated topic (two closed subschemes) and is all the consumer needs; the prover already recorded this.
- **`declined` line 2.** In `existsUnique_pullback_map_eq_of_isPullback`, `[M.IsQuasicoherent]` is not needed mathematically. Since N is flat, N ⟶ π₁_*π₁^*N x π₂_*π₂^*N ⟶ σ_*σ^*N is exact on sheaves, and Hom(M, -) with the adjunctions gives the result for any M. For the same reason N flat and quasi-coherent would suffice instead of finite locally free. Removing these needs a new proof, or an edit to RingTheory/Patching/PatchedModule.lean. It is not needed for section 2.1.

DEFERRED (edits to other files or to files on main):
- Algebra/Category/Ring/Pullback.lean should receive, as public lemmas, `isPullback_of_bijective_pullbackLift` (private in Perfection/ClosedPair.lean) and `existsUnique_of_isPullback` (private in Affine/Patching.lean). It should also receive the surjectivity of the projections of a pullback square along a surjection, now inlined twice as hπ₁ and hπ₂ in FiniteLocallyFreeSheaf/ClosedPair.lean. All three are general CommRingCat facts hidden as private or inline steps.
- `exists_surjective_comp_eq_quotientMk` (Perfection/ClosedPair.lean) mentions only Mathlib types and belongs with the ring quotient lemmas.
- The comparison of `vectPseudofunctor.mapComp'` and of its canonical descent datum with those of `qcohPseudofunctor` belongs in Descent/FiniteLocallyFreeSheaf/Pseudofunctor.lean, public. This covers `vectPseudofunctor_toDescentData_obj_hom_hom` and `vectPseudofunctor_toDescentData_obj_hom_comp_iff`.
- `IsStackFor.singleton_of_isIso` in Sites/VTopologyAffine.lean (branch file) is now implied by `isStackFor_ofArrows_iff_of_iso`, without its prestack and covering hypotheses. Replace its use at line 293 and delete it, and delete `IsStackFor.of_pullback_of_isIso` if it is then unused.
- `pullback_hom_ext_of_pullbackSectionsLE_top` in Descent/QuasicoherentSheaf/Sections.lean is a fact about Modules/Pullback. Moving it would remove the import of a Descent file from Modules/Pullback/BalancedExtension.lean and VectorBundle/Affine/Patching.lean.

---

T6b (reviewer): I reviewed /home/user/TauCeti/TauCeti/AlgebraicGeometry/Descent/Perfection/Noetherian.lean, which contains one theorem and no private helpers. The file elaborates with no warnings (exit 0). The theorem's axioms are propext, Classical.choice and Quot.sound only. I found nothing to block on.

RUBRICS
- reuse: The proof only applies existing lemmas. These are the abstract dévissage, `_ofArrows_of_flat`, `_quotientMk`, `_blowupToBase_specMap`, and the prestack instance from Prestack.lean.
- api-design: One public theorem, which the passage to all v-covers uses. No definitions and no exposed bodies.
- generality: The three dévissage hypotheses are discharged by more general lemmas: flatness without finite presentation, `I * J` nilpotent, and an arbitrary ideal of a Noetherian ring. Nothing extra leaks into the statement.
- placement: `Descent/Perfection/` is the right directory. The public imports are what the statement needs, and the proof-only imports are private.
- naming: Accurate, see optional point 1.
- documentation: The module docstring matches the statement and the cited lemmas. The remark on approximation agrees with `RingHom.IsVCover.ind_finitePresentation` and `exists_isColimit_finiteType_of_finitePresentation`. There is no roadmap or process text.
- attribution: Bhatt-Scholze is cited, and no roadmap is credited.
- proof-quality: An 8-line term proof with no `change` or `show`. `hIJ.trans_le bot_le` is a proper step.

CHECKS FOR THE PR DESCRIPTION
- Q1: Mathlib has no v-topology or vector-bundle pseudofunctor on perfections, so there is no duplicate.
- Q2: No duplicate in the working tree. On refs/upstream/main, `vectPseudofunctor` and `QCQSCharPScheme` do not occur; only the ring-level `IsVCover` material exists there. I did not search open PRs.
- Q3:
  - `hA` and `hB` are needed to state `specMap`. `hB` follows from `hA` along φ, but it is an argument of `specMap`, as in the sibling files.
  - `hφ` is necessary: for `A ⟶ 0` with `A` nonzero the statement is false.
  - `[IsNoetherianRing A]` and `hft` are not necessary mathematically, since Bhatt-Scholze Theorem 4.1 holds without them. No counterexample exists, so the Q3 line must say `declined`, not `checked`. The reason to give is that this is the Noetherian finite type step from which the general case is deduced by a limit argument.
- Q4: The only section variables are `p` and `[Fact p.Prime]`, and both are used.
- Q5: Satisfied.

OPTIONAL, NOT BLOCKING
1. The name does not say which presieve is meant. Compare `isPrestackFor_perfection_comp_vectPseudofunctor_specMap`, `..._singleton_of_isLimit` and `isStackFor_singleton_specMap_of_isNoetherianRing_of_finiteType`. `isStackFor_perfection_comp_vectPseudofunctor_singleton_specMap_of_finiteType` would be more uniform. The current form has a precedent in `..._of_isAbstractBlowupSquare`, so I do not request the change. If it is renamed, do it before dependent files use the name.
2. The reference could say Theorem 4.1 (ii), the effective descent part, since Prestack.lean cites Theorem 4.1 (i).

DEFERRED (edits to other files)
- `Descent/PerfectionFppf.lean` and `Descent/PerfectionLimit.lean` now sit beside the directory `Descent/Perfection/`. Under the placement rubric they should become `Descent/Perfection/Fppf.lean` and `Descent/Perfection/Limit.lean`, with imports and docstring module references updated.
- Once effective descent for arbitrary affine v-covers is proved, this theorem is a special case of it. Decide then whether it stays public as an intermediate result, and add a pointer to the general theorem in this module docstring.

---

L3b (reviewer): Reviewed /home/user/TauCeti/TauCeti/AlgebraicGeometry/Descent/Perfection/VStack/Basic.lean: 129 lines, 3 declarations (one private theorem, one theorem, one instance). I found nothing that a Tau Ceti reviewer would block.

CHECKS RUN
- `lake build` of the module succeeds. The main instance depends only on propext, Classical.choice and Quot.sound.
- `inferInstance` finds the main theorem when only the prime p is given.
- No line exceeds 100 characters.

Q1/Q2 AND REUSE
- Mathlib has no v-topology on qcqs F_p-schemes.
- refs/upstream/main has no vTopology, vPrecoverage or stack statement for Vect. Only VCover.lean and ArcCover.lean mention IsVCover there.
- On this branch no declaration duplicates one of these three. The nearest names are `..._specMap` in ClosedPair.lean (closed pairs) and `..._of_finiteType` in Noetherian.lean (the case used as input here).
- The proofs only assemble existing API: isStack_vTopology_iff, the singleton_of_isLimit theorem, specCone/specNatTrans/isLimitSpecCone, and the two presentation theorems. The two limit arguments share their engine; what remains is different data, not a copied block.

Q3 AND GENERALITY
- hB follows mathematically from hA and φ. It is needed to state the theorem, because `specMap φ hA hB` takes it, and the siblings use the same signature.
- hφ cannot be dropped: F_p → 0 is a counterexample.
- `Fact p.Prime` is needed for `perfection`.
- The main instance has no extra hypotheses.

Q4: the `variable` line {A B} is picked up only by the two theorems whose statements use it. The `#check` of the instance shows only p and Fact.

Q5 AND PROOF QUALITY: the longest proof is under 20 lines. There is no `change` or `show` and no undocumented definitional equality.

API: the surface is minimal. The private step is a strict special case of the public affine theorem, so hiding it is right. The Zariski half is found by instance, and the prestack instance follows the same form.

NAMING: consistent with `_of_finiteType` in Noetherian.lean and `isPrestack_perfection_comp_vectPseudofunctor_vTopology` in Prestack.lean.

PLACEMENT AND IMPORTS
- A directory holding only Basic.lean has many precedents on the branch, and `VStack/` fits the planned corollaries. If none are coming, `Descent/Perfection/VStack.lean` would be simpler; this is not a finding.
- Public imports are limited to what the statements need.

OPTIONAL WORDING, NOT REQUIRED
(a) BS17 Theorem 4.1 (ii) is stated for perfect schemes. The module docstring could say that this is its form on C_p, obtained by composing with perfection. Prestack.lean uses the same convention, so it is consistent as it stands.
(b) The private docstring says how its case is proved, after the colon. It could stop at 'the case of a v-cover of finite presentation'.
(c) `Opposite` in the `open` line looks unneeded, since only the `.op` and `.unop` projections occur. I did not test removing it.

DEFERRED (edits to other files)
- ClosedPair.lean: `isStackFor_perfection_comp_vectPseudofunctor_specMap` concerns a pair of closed immersions. The name now reads like the general affine statement proved here, so a name mentioning the pair would describe it better (the prover's notes say the same).
- PR description: include the completed 'Quality pass' block and one 'Roadmap:' line.

---

L4a (reviewer): Only the private general helper needs a change; the fix is tested. No other blocking finding. I compiled the file as it stands. It has no errors, and `exists_iso_descentData_vectPseudofunctor_perfection_map` uses only propext, Classical.choice and Quot.sound.

**Reuse, Q1, Q2**
- I searched Mathlib, TauCeti and refs/upstream/main for `core.IsStack`, `core_isStack`, `isStack_core`, `toDescentData ... IsEquivalence`, `∃! _ : _ ≅ _` and `mapIso _ ≪≫ _ = _`. There are no duplicates.
- `isStack_core_perfection_comp_vectPseudofunctor_vTopology` is proved by `inferInstance`, from `Pseudofunctor.core_isStack` and the instance in `VStack/Basic.lean`. I accept it as the named headline result (the gVect v-stack), but the PR's Q2 line should say so. It is rightly a `theorem`: a second instance would be redundant.
- The two descent theorems reuse `isStackFor_ofArrows_iff`, `isStackFor_toPseudofunctor_comp_ofArrows_iff` and `ofArrows_mem_vTopology`.

**Generality, Q3 (for the quality-pass note)**
- `[Fact p.Prime]` is needed to state the results, through `perfection p`.
- `hf` is kept. The empty family over a nonempty Y gives the terminal category of descent data, while Vect(Y^perf) is not terminal.
- `[Finite ι]` is kept. Take Y = Spec C(S, F_p) with S a Cantor set, and the family of all its points. Any map from Spec of a valuation ring to Y is constant, so the family is v-surjective in the sense of `IsVSurjective`. Descent data then allow arbitrary, non-locally-constant ranks, so the functor is not essentially surjective.
- Stating the results for finite families is the natural level. I checked that a single cover `g : X ⟶ Y` follows directly by applying the theorem to `fun _ : Unit ↦ g`.

**Q4, Q5**
- No unused section variables. All proofs are a few lines long, with no `change` or `show`.

**Naming, documentation, attribution**
- Names follow `VStack/Basic.lean` and describe the conclusions.
- Docstrings are accurate, including the remark that the test objects are arbitrary schemes over Y^perf. They contain no roadmap or process text.
- BS17 Theorem 4.1 (ii) is cited in the module docstring, in the same form as in `Basic.lean`.

**DEFERRED (edits to other files, or optional)**
1. The two unfolded theorems, `isEquivalence_toDescentData_...` and `exists_iso_descentData_...`, concern `Vect` and do not mention the core. Their natural home is `VStack/Basic.lean`, next to the stack instance they unfold, or a sibling file such as `VStack/Cover.lean`. If they stay here, the module title could cover both consequences, for example 'Consequences of v-descent for vector bundles on perfections'. The module docstring already describes both, so this is not blocking.
2. If a second user of the preimage lemma appears (for an equivalence, an object with its isomorphism is unique up to a unique isomorphism), add it as a public lemma in the `CategoryTheory.Functor` namespace in `TauCeti/CategoryTheory/Functor/Basic.lean`. That file exists on main.

---

L4c (reviewer): One finding, a docstring fix in FinitePresentationH.lean. No blocking or request-changes finding on reuse, api-design, generality, placement, naming, attribution or proof-quality.

**What I checked**
- **Q1, Mathlib duplicates:** no declaration of the form LocallyOfFinitePresentation ⊓ QuasiCompact ⊓ QuasiSeparated in Mathlib, and no category of finitely presented schemes over a base. The three MorphismProperty instances are built from Mathlib's `.inf` and cancellation lemmas and are not found by inference.
- **Q2, Tau Ceti duplicates:** nothing on HEAD or refs/upstream/main.
  - `Scheme.FiniteType` and `finiteTypeHTopology` have different objects and generators. `Scheme.FinitePresentation` mirrors the layout of Morphisms/FiniteType/Over.lean.
  - For open PRs I could only run title and body searches, not read diffs. The one related hit is #67195, a v-topology for a functor to TopCat. It is about topological spaces and does not overlap.
- **Q3, hypotheses:** nothing removable, apart from the optional weakening below. `[Finite ι]` in `ofArrows_mem_finitePresentationHPrecoverage_iff` is needed: an infinite family containing a finite v-surjective one is fine, but an infinite v-surjective family need not be covering. `[Fact p.Prime]` is needed to state the perfection functor.
- **Q4 and Q5:** no unused binders; every proof is under 12 lines; no line exceeds 100 characters; no `change` or `show`.
- **Docstring claims tested in Lean:**
  - `T.FinitePresentation` has pullbacks and the forgetful functor preserves them, both by inference.
  - `finitePresentationHPrecoverage` has the `HasIsos`, base change, composition and `Small` instances by inference.
- **`have :=` in `isStack_finitePresentationForget_comp_core_vectPseudofunctor`:** it is needed with the current private imports.
- **`@[expose]` on `finitePresentationForget`:** it is needed, because the statement of `finitePresentationForget_map_hom` typechecks only by unfolding it.

**Optional, not blocking**
1. **Cancellation instance in Over.lean (lines 56-61).** The same proof gives the stronger `HasOfPostcompProperty (@LocallyOfFinitePresentation ⊓ @QuasiCompact ⊓ @QuasiSeparated) (@LocallyOfFiniteType ⊓ @QuasiSeparated)`; I compiled it. The present form is the one Mathlib's pullback instance needs, so it can stay. If the stronger one is added, derive the present one with `.of_le`.
2. **Family-level criterion for the topology.** `Sieve.ofArrows X f ∈ S.finitePresentationHTopology Y ↔ IsVSurjective fun i ↦ (f i).left` for finite ι would parallel `ofArrows_mem_vTopology` and `ofArrows_mem_finiteTypeHTopology_iff`. It is what a user applies the stack theorem with. I compiled a proof in /tmp/claude-0/s/646376591868/scratchpad/L4c-guidelines/d.lean. The existing `mem_finitePresentationHTopology_iff` already characterizes the topology, so this is a convenience.
3. **The parameter p.** The h-topology does not depend on p. The file handles this by allowing p = 0, which covers every quasi-compact quasi-separated base, and says so. That is acceptable given the design of `QCQSCharPScheme`.

**DEFERRED (needs edits to other files)**
- **CategoryTheory/Sites/Descent/CompFunctor.lean:** add the general lemma that if q preserves pullbacks and F is a stack for `J.toGrothendieck`, then the restriction of F along q is a stack for `(J.comap q).toGrothendieck`. `isStack_finitePresentationForget_comp` then becomes a special case. NOTES.md already records this.
- **Sites/VTopology.lean, VTopologyAffine.lean, VTopologyBlowupSquare.lean:** these flat siblings share a stem and should become a directory Sites/VTopology/. NOTES.md already records this.
- **Sites/H.lean and Sites/FinitePresentationH.lean:** a later PR could group the two h-sites in one directory and prove that they agree over a Noetherian base.

---

L4b (reviewer): Review of L4b, all three files read in full. Apart from the two issues, every rubric and check passes.

REUSE, Q1, Q2
- `Pseudofunctor.ObjectProperty.ιOfLE` is not in the pinned Mathlib. Its Pseudofunctor ObjectProperty file has only `ι`, and `ιOfLE` exists only for plain categories. It is not in Tau Ceti or refs/upstream/main either (searched ιOfLE, fullsubcategory, isEquivalence_toDescentData_of_essImage).
- No upstream result covers detection of invertibility from faithful Vect descent, or the clopen statement (searched invertiblePseudofunctor with IsStackFor/toDescentData, faithful_toDescentData, Clopens, rank_eq_one).
- A REST title/body search of the open PRs showed nothing that looks overlapping. I judged only by titles.

Q3
- `Faithful` in `isInvertible_iff_forall_pullback_of_faithful_toDescentData` cannot be dropped: for the empty family and E = O^2 on a nonempty Y, the right side is vacuous and the left side is false.
- `[Finite ι]` in `isEquivalence_toDescentData_invertiblePseudofunctor_perfection_map` should be needed. For the infinite family of all local rings of a curve, compatible local lattices need not come from a finitely generated module. This is an argument, not a formalised counterexample.

Q4, Q5: every section variable is used, and no proof is near 50 lines.

API AND PLACEMENT
- `@[expose]` on `ιOfLE` is justified. Without it the public simps lemma for `app` fails to compile (tested), and Mathlib's `ι` is exposed in the same way.
- `TauCeti/CategoryTheory/Bicategory/Functor/Cat/ObjectProperty.lean` mirrors Mathlib's path.

NON-BLOCKING
- The Bhatt-Scholze entry in VStack/Invertible.lean cites Theorem 4.1 (ii), which is about vector bundles. "Theorem 4.1 (ii), for vector bundles and Witt vectors of length one" would avoid reading it as a statement on invertible modules.
- `isInvertible_iff_forall_pullback_of_faithful_toDescentData` leaves out the `vectPseudofunctor` suffix that `exists_mem_of_faithful_toDescentData_vectPseudofunctor` carries. Adding it would make the names uniform.

DEFERRED (needs edits to other files or to files on main)
- TauCeti/CategoryTheory/Sites/Descent/Core.lean: extract from `core_isStack` the presieve-level lemma `F.IsStackFor R → F.core.IsStackFor R`. The last four lines of the Picard instance (`let G`, `asEquivalence.core`, `isEquivalence_core_toDescentData`) copy that proof and would become one application. The shorter route through definitional equality of `(q.comp F).core` and `q.comp F.core` does not work: `rfl`, `exact` and `inferInstanceAs` all time out.
- Descent/Perfection/VStack/Core.lean: the three-line proof of `isEquivalence_toDescentData_vectPseudofunctor_perfection_map` is repeated for invertible modules. State it once for any pseudofunctor F on schemes whose restriction along `perfection` is a stack for `vTopology`, then specialise. The same applies to the per-datum statement `exists_iso_descentData_...`.
- FiniteLocallyFreeSheaf/Fpqc.lean and Pseudofunctor.lean: the fpqc stack property of `invertiblePseudofunctor` now follows from that of `vectPseudofunctor` by `isStackFor_invertiblePseudofunctor_of_vectPseudofunctor`. The two `*_isEquivalence_toDescentData` proofs also share one pattern, which matches the IsLocal TODO in Mathlib's Pseudofunctor ObjectProperty file.
- The fact that `SheafOfModules.isInvertible X` implies `Scheme.Modules.isFiniteLocallyFree X` has no `≤` lemma that I could find. It is recovered inline through `InvertibleSheaf.toFiniteLocallyFree` and `.property`. A named lemma next to `toFiniteLocallyFree` would serve this file and VectorBundle/Rank.lean.

---

L4d (reviewer): Four findings, all in CategoricalPullback.lean. AbstractBlowup.lean has no blocking finding.

CHECKS
- Q1 (Mathlib duplicates): none found.
  - `toCategoricalPullback` correctly reuses `CatCommSqOver.toFunctorToCategoricalPullback`.
  - `pullCategoricalPullback` can also be built from Mathlib's `CatCommSqOver.transform` applied to a `CatCospanTransform`. I tested this in /tmp/claude-0/s/646376591868/scratchpad/L4d-guidelines/B.lean. The definition elaborates, but its simps lemmas then produce opaque `CatCommSq.iso ...` terms, and `pullCategoricalPullback_obj_iso_hom_eq` no longer goes through. The explicit definition is therefore justified and I do not request a change.
- Q2 (Tau Ceti duplicates):
  - refs/upstream/main has no `Descent/Square`, `Descent/Pair` or abstract blowup material, and no `toCategoricalPullback` for pseudofunctors.
  - I searched for `toCategoricalPullback`, `toFunctorToCategoricalPullback`, 'gluing triple', `CatCospanTransform`, `mapCategoricalPullback`, and 'abstract blowup'. The hits for `toFunctorToCategoricalPullback` are in ModuleCat/FiniteProjective/Patching.lean, FrobeniusModuleCat/ExtendScalars/Model/Basic.lean and Pullback/Categorical/Monoidal.lean, which cover different objects.
  - I did not check open PRs.
- Q3 (hypotheses), judged from the statements:
  - `IsPullback a b f j`, `hR` and `[Mono j]` are needed. For `Mono j`, take `X` strict initial with `F(X)` trivial: triples are then `F(Z)`, while descent data still carry a transition over `Z ×_Y Z`.
  - I found no removable hypothesis in AbstractBlowup.lean. `[Fact p.Prime]` appears only on the two perfection theorems.
- Q4: I found no stray section variables.
- Q5: no proof is near 50 lines.
- In the core theorem, the `have := isStack_core_...` line is needed. Removing it makes instance synthesis fail, because `Descent/Core` is not imported there.
- Generality, naming and attribution are fine.

OPTIONAL (not blocking)
- AbstractBlowup.lean, References: the sibling files qualify Theorem 4.1 (ii) with 'for Witt vectors of length one'. Adding the same words here would be consistent.
- `toCategoricalPullbackCompPullIso` has only `hom` component lemmas. Add the `inv` ones when a consumer needs them.

DEFERRED (needs edits to other files)
- The general theorem `IsAbstractBlowupSquare.isEquivalence_toCategoricalPullback`, for any v-stack, and `isPullback_qcqsCharPScheme` do not involve perfections or vector bundles. Their natural home is TauCeti/AlgebraicGeometry/Sites/VTopologyBlowupSquare.lean, or a file beside it. AbstractBlowup.lean would then keep only the two `Vect(U^perf)` statements.
- `Square.lean` now sits next to `Square/CategoricalPullback.lean`. Under the placement convention it would become `Square/Basic.lean`, although `Banding.lean` with `Banding/` is an existing precedent for the current layout.
- The module docstring of `Square.lean` should point to the categorical version in `Square/CategoricalPullback.lean`.
- Compatibility of the equivalence with tensor products and duals needs a monoidal structure on the fibres of `vectPseudofunctor`. refs/upstream/main has Limits/Shapes/Pullback/Categorical/Monoidal.lean for the target side.
- The versions for invertible modules and Picard groupoids belong with VStack/Invertible.lean. They follow from `isEquivalence_toCategoricalPullback` and the stack instances there.