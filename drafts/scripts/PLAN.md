# BS17 cleanup plan (branch bs17/vdescent-sync, HEAD b04c5244ac, base 4bb088f3a)

Paths are relative to /home/user/TauCeti; `AG/` = TauCeti/AlgebraicGeometry/, `DS/` = TauCeti/CategoryTheory/Sites/Descent/,
`RT/` = TauCeti/RingTheory/. `CL` = /tmp/claude-0/s/646376591868/scratchpad/cleanup. Line numbers are those of HEAD b04c5244ac.

## Rules for every batch
- Files that exist at 4bb088f3a are NOT edited, except by additions to the six the branch already modifies:
  AG/VectorBundle/Limit.lean, DS/DescentData.lean, DS/IsStack.lean, RT/Ideal/Quotient/Pullback.lean, RT/Perfect/Colimit.lean,
  RT/Pullback.lean. The branch's own additions in those six may be changed, the older lines may not.
  Check: `git cat-file -e 4bb088f3a:<path>` succeeds exactly for the frozen files.
- Statements and full names of the theorems in AG/Descent/Perfection/VStack/ stay as they are (moving two of them, D13, keeps both).
- A public declaration is deleted only where the item names the declaration (at least as strong) that replaces it.
- After a deletion or move, fix module docstrings that name it (`grep -rn <name> TauCeti`).
- Tools: `python3 CL/plan_len.py | sort -rn` lists proofs of 45 lines or more in the branch files; `CL/plan_use.txt` lists every
  declaration with its uses at HEAD; `python3 CL/plan_use.py` regenerates it.
- "Compiled" below means that a reviewer compiled the replacement against the branch, in the file named.
- Concurrency: a second workflow (/tmp/claude-0/s/646376591868/scratchpad/next.js, since 24 Dec 06:35) adds NEW files to the same
  tree: DS/Restriction.lean, DS/GluingMorphisms.lean, AG/Sites/VTopology/Perfect.lean, AG/Descent/Perfection/VStack/Perfect.lean, later
  units N2, N3 (RT/Perfect, TauCeti/Examples). Untracked files are its drafts: never edit, delete, commit or revert them; "clean tree"
  means your own edits only. Its files import AG/Sites/VTopology, DS/{Core,CompFunctor,IsoInvariance,IsPrestack}, VStack/{Basic,Invertible}
  and use `isStackFor_ofArrows_iff_of_iso`, `isStackFor_toPseudofunctor_comp_(ofArrows_)iff`: keep these names. Run `git log` before
  starting; files it has committed since count as branch modules (update their imports and uses, rebuild them). For an untracked file that
  imports a moved path, leave it and write the old and new path into your notes; its author looks in git log.
- Fragile text: no `change`/`show` without a one-line reason (rubric proof-quality), lines at most 100 characters.

--------------------------------------------------------------------------------------------------------------------------------
## Batch 1: proofs over 50 lines (Q5)
Measured with plan_len.py over all 76 changed files: exactly ten are over 50 lines; FractionAlgebra
`exists_mem_fractionLocus_of_isEffectiveCartier` is exactly 50 and passes. No newer unit has one.

A1 DS/PreDescentData.lean:713 `exists_toDescentData_obj_iso_of_cones` (114). Its about 50 lines of hypotheses are the same as the
   `variable` block of DS/CofilteredLimit.lean:80-131. Move `section Limit` (`exists_pullHom_eq_of_cone` and this theorem) into
   CofilteredLimit.lean under that block, so that they are stated once. No cycle: CofilteredLimit imports PreDescentData and
   Shapes/Pullback/Cone only. Keep name and argument order (or adapt the one external call, LimitObject.lean:410-444, which then
   imports CofilteredLimit). `hobj` must not be picked up by the theorem. Split at the four comments of the proof:
   (1) private: the α a b come from a family `hom` at one stage j over j₀, with
       `pullHom (hom a b) ((cP a b).π.app j) .. = α a b` (choose, wideCospan, hu₁ hu₂ e₁ e₂ hhom);
   (2) private: `hcomm`, the base change of `hom` to the cone points is intertwined with DE, hence `IsCocycleOver hPj hom wc`;
   (3) `IsCocycleOver.exists_stage`: laws that hold over the cone points hold over some v : k ⟶ j (uses heqX, heqZ, hZ, hz..);
   (4) the theorem glues at k and composes the four isomorphisms.
A2 AG/Blowup/FrobeniusTrivialization.lean:471 `exists_pullbackFreeHom_perfection_eq` (87). It also re-derives public statements of
   AG/VectorBundle/Perfection.lean, which nobody imports: `sqF` = `commSq_iterateFrobenius` (:606), `sqπ` =
   `commSq_perfection_fromPerfectionStage` (:612), lines 496-499 = `exists_pullback_fromPerfectionStage_iso` (:503). Import that file
   (no cycle: it imports PerfectionLimit, LimitObject) and use the three; use `commSq_iterateFrobenius` at line 440 too. Private
   lemmas: (1) lines 495-525, from E', φ' to stages l ≤ m, a bundle E₀, θ and an isomorphism β with `hβ`;
   (2) lines 537-553, if σ restricts to the Frobenius pullback of ψ, its pullback to the perfection restricts to that of ψ.
A3 AG/Frobenius/PerfectUniversalHomeomorphism.lean:126 `PerfectRing.surjective_algebraMap_of_finite_of_comap_injective` (76):
   (1) public: for A perfect, C reduced, the conductor is radical in A and its image is radical in C (hIrad, hJrad);
   (2) private: `hloc`; (3) a general lemma on common denominators: for C finite over A, R ≤ C a submodule and 𝔭 prime, if every c
   has u ∉ 𝔭 with u • c ∈ R, then one u works for all c. Look first in Mathlib and TauCeti (Submodule/ChainDenominator.lean) for (3).
A4 AG/VectorBundle/LimitObject.lean:374 `exists_pullback_obj_iso_of_finiteLocallyFree` (71): extract the application of
   `exists_toDescentData_obj_iso_of_cones` (lines 405-444) with hV₂, hV₃, hcov, heff as a private lemma: input an affine open cover
   V of D.obj i₀, a descent datum DE for `fun a ↦ opensConeι c (V a)`, N a on the stage i₀ and e a; output k, M with
   `Nonempty (toDescentData.obj .. ≅ DE)`. Then prove the pseudofunctor form `exists_iso_map_obj_of_vectPseudofunctor` first, moved
   here from AG/Descent/PerfectionLimit.lean:112 under the same name, and derive the sheaf form from it: today the proof makes
   `Φ : Ev ≅ map.obj M`, converts it to sheaves, and PerfectionLimit converts it back.
A5 AG/Limits/Affine/VCoverStage.lean:559 `exists_stage_forall_hasValuativeLift_of_isNoetherianRing` (68): make lines 567-579 a public
   theorem: for R Noetherian and S of finite type there is U with `IsOpen[patchTopology R] U` and, for all V, φ,
   `comap φ (ofValuationRing V) ∈ U ↔ (algebraMap R S).HasValuativeLift φ`. Make closedness and transition compatibility of `K i`
   private lemmas.
A6 same file:473 `HasValuativeLift.exists_isOpen_patchTopology` (62): two private lemmas, the common denominator over R (hc, lines
   489-504) and the last step (lines 527-540: a φ' that kills ker φ, with φ' b ≠ 0 and φ' b ∣ φ' (a x), lifts along S).
A7 TauCeti/Algebra/Category/ModuleCat/FiniteProjective/Colimit.lean:56 `exists_finiteProjective_model` (56): private lemma 1, a finite
   projective module is `(Fin n → R) ⧸ range r` for an idempotent r; private lemma 2, an idempotent matrix over the colimit lifts
   to an idempotent matrix at a stage. Remove or explain the four `change` (lines 90, 95, 100, 106).
A8 RT/Valuation/FinitePresentation.lean:135 `MvPolynomial.fg_ker_of_isTorsionFree_of_valuationRing` (55): extract `hpiece` (161-176).
   Also delete the duplicated comment line "`p` is the image of its homogenization".
A9 same file:71 `Ideal.IsHomogeneous.fg_of_fg_map_quotient` (52): extract `key` (103-125).
A10 AG/Blowup/VCoverRefinement.lean:146 `exists_blowup_flat_refinement_of_isVCover` (52): extract `key` (175-196): for an open U of Y
   with g : U ⟶ Spec D over Spec A, a faithfully flat finitely presented D-algebra C and f : B →+* C over A, every y ∈ U has a flat,
   locally finitely presented w : W ⟶ Y, W affine, with W ⟶ Spec B over Spec A and y ∈ range w.

--------------------------------------------------------------------------------------------------------------------------------
## Batch 2: reuse and duplicated code
B1 AG/Blowup/FractionAlgebra.lean:170-186 `Hom.baseToFunctionField`, `_def`, `_apply` = main's `Scheme.baseRingToFunctionField`
   (AG/Scheme/BaseAlgebra.lean:90, :98, :107). Compiled: CL/RevA.lean. Delete the three; restate `_mem_range`, `_injective` and
   `fractionRingToFunctionField` for `Scheme.baseRingToFunctionField A X` with `letI : X.Over (Spec (.of A)) := ⟨f⟩` (or a section
   variable `[X.Over (Spec (.of A))]`). Only this file uses them; its one consumer is VCoverRefinement
   (`exists_ideal_iSup_opens_blowup_eq_top_and_hom_Spec_away`, statement unchanged).
B2 same file:99, :113 `IsLocalRing.isUnit_of_valuation_eq_one`, `IsLocalRing.dvd_of_span_eq_span_singleton_of_div_mem`: drop
   `hi : Injective i`; second lemma with `hib : i b ≠ 0` instead of `hb0`. Compiled: CL/RevC.lean (A1, A2). Replace the `change` at :391
   by `ValuationSubring.mem_comap`. Make `Ideal.prod_span_insert_ne_bot` (:138, used only here) private.
B3 RT/RingHom/VCoverEqualizer.lean:103 `IsIntegral.of_forall_mem_valuationSubring_residueField`: 3-line proof from
   `TauCeti.isIntegral_of_forall_isMinimalPrime` (RT/IntegralClosure/Quotient.lean) and
   `ValuationSubring.isIntegral_iff_forall_algebraMap_mem`. Compiled: CL/rev_frob_ring/T2.lean, s2.
B4 AG/Frobenius/PerfectUniversalHomeomorphism.lean:219 `PerfectRing.perfectField_residueField` from
   `Ideal.IsRadical.perfectRing_quotient` and `IsLocalization.perfectRing`. Compiled: T2.lean, s1. In
   `IsUniversalHomeomorphism.bijective_of_perfectRing` (:283) use `isReduced_of_perfectRing` (RT/Perfect/Basic.lean:189), not compiled.
B5 AG/Frobenius/PerfectionFlat.lean:141, :159 `IsVSurjective.perfection`, `.of_perfection` from `comp`, `pullback_snd`,
   `of_refinement`. Compiled: CL/rev_frob_ring/T1.lean, t1, t2.
B6 RT/Valuation/FppfModel.lean:272 `Algebra.TensorProduct.exists_ringHom_comp_eq_of_flat` with `RingHom.codRestrictOfInjective`
   (TauCeti/Algebra/Ring/Hom.lean:396). Compiled: T2.lean, t5. The four `change` (:154, :209, :356, :401) and the
   `simp [e₀]`/`rfl` of VCoverStage.lean:392: replace by rewrites (`AlgHom.comp_apply`, `RingHom.comp_apply`, `Subalgebra.coe_mul`,
   `IsScalarTower.algebraMap_apply`, `RingEquiv.apply_symm_apply`) or give the reason in one line.
B7 RT/Perfect/VCoverDescent.lean:182 `existsUnique_mk_flip_one_comp_eq` with `LinearMap.codRestrictOfInjective`. Compiled: T2.lean, t3.
   :107 `equalizer_includeLeft_includeRight_eq_bot` has no use and is Mathlib's `Algebra.IsEffective.eqLocus_includeLeft_includeRight`
   applied to `isEffective_of_perfectRing`: delete.
B8 AG/Limits/Affine/VCoverStage.lean:247, :273, :580, :665: `htt`, `hid` are `DirectedSystem.ringHom_comp`, `ringHom_self`
   (TauCeti/Algebra/Colimit/DirectLimit.lean:171-175).
B9 RT/Valuation/SubringCompact.lean: the unit family `G` is never used (only call: VCoverRefinement.lean:103-105 passes ∅ and `simp`).
   Drop it: names `exists_finset_forall_exists_subset`, `exists_finset_subtype_forall_exists_subset`; delete the private
   `valuation_valuationSubring_eq_one_iff`. No loss: a unit condition on g is `g, g⁻¹ ∈ V`, so it goes into F. Say this in the docstring.
B10 Free neighbourhoods. AG/VectorBundle/LimitObject.lean:160 `exists_isAffineOpen_mem_pullback_iso_free` moves to
   AG/VectorBundle/LocalTrivialization.lean with the 4-line proof T1 of CL/RevD.lean; IsoLocus.lean:216
   `exists_opens_iso_free_and_iso_free` gets the proof T2 (its local `key` rebuilds `pullbackIsoFreeOfCompEq`,
   AG/Modules/Pullback/Free.lean:49); `hfree` in FrobeniusTrivialization.lean:403-408 uses `pullbackIsoFreeOfCompEq` with
   `inclusion_subschemeι hle`. (LocalTrivialization does not import LimitObject or IsoLocus; no cycle.)
B11 Free neighbourhoods on perfections. AG/Descent/Perfection/Blowup/Local.lean:135
   `Scheme.Modules.exists_mem_pullback_perfection_iso_free_of_isBasis` is a near copy of LocalTrivialization.lean:66 and :83. In
   LocalTrivialization state the version for a basis B of S and an inducing j without perfection, derive the version on perfections,
   and get the two `basicOpen` lemmas as corollaries; delete the copy in Local.lean.
B12 FrobeniusTrivialization.lean:95-115: `pullbackObjFreeIso_eq` is unused, delete. `pullbackObjFreeIso`, private `freeι`,
   `freeι_hom_ext`, `freeι_pullbackObjFreeIso_inv` rename `SheafOfModules.pullbackObjFreeIso`, `ιFree`, `free_obj_hom_ext`,
   `ιFree_pullbackObjFreeIso_inv`. Main notes (VectorBundle/FiniteLocallyFree.lean, `ιFree_pullbackObjFreeIso_inv`) that Mathlib's
   composites are not reducibly composites in `X.Modules`, so `rw` fails. Use the existing lemmas where the proofs still go through;
   where the retyping is needed keep `pullbackObjFreeIso` and state this reason in its docstring.
B13 AG/Cohomology/AmpleUniform.lean:210 `exists_forall_subsingleton_cohomology_one_tensor_pow` is :180 at q = 1, one use
   (FrobeniusTrivialization.lean:399): delete, pass `1 Nat.one_pos`.
B14 IsoLocus.lean:301 `exists_opens_forall_isIso_pullback_map_iff`: unused weakening of :293, delete. Add
   `Hom.isoLocus_eq_top_iff : σ.isoLocus = ⊤ ↔ IsIso σ` (compiled: CL/RevE.lean; twin of Morphisms/IsoLocus.lean:165) and use it in
   `isIso_of_isIso_pullback_map_of_surjective` (FrobeniusTrivialization.lean:317).
B15 Isomorphism invariance. AG/Sites/VTopologyAffine.lean:82-156 is pure descent theory. Move to DS/IsoInvariance.lean: add
   `isPrestackFor_ofArrows_iff_of_iso` (from A3 of CL/revsites/A.lean, both directions), `IsPrestackFor.singleton_of_isIso`, and
   `IsStackFor.singleton_of_isIso` WITHOUT J, `[F.IsPrestack J]`, `hg` (A1). Delete the private `ofArrows_eq_top_of_isIso`,
   `generate_singleton_pullback_of_isIso`, and the two `of_pullback_of_isIso` (used only here; A2 shows the stack one without a
   topology, the prestack one follows the same way). Callers: VTopologyAffine :187, :293, Perfection/Prestack.lean:129 (add an import).
B16 One edit of DS/DescentData.lean (additions only, one rebuild), which then imports TauCeti's IsPrestack.lean (no cycle):
   - public in namespace LocallyDiscreteOpToCat: `map_comp_pullHom` (private Square.lean:472), `pullHom_eq_pullHom_iff`,
     `map_eq_map_of_comp`, `pullHom_congr` (PreDescentData.lean:78-113); state `map_eq_map_of_comp` for all `φ ψ : M ⟶ N` over Y
     (compiled: CL/revsites/E.lean, D1);
   - public in namespace DescentData: `comm_of_eq`, `comm_symm`, `comm_trans`, `comm_of_comp`, `comm_of_mem` (private in
     Square.lean:440-520, for any family); `isIso_of_isIso_hom` and `essImage_toDescentData_pullFunctor_obj_of_hom`
     (EssImageOfHom.lean, a file that then disappears; its references go into DescentData's docstring);
   Then: `baseChangeHom_comm_of_isPullback` (PreDescentData.lean:539) ends with `map_comp_pullHom` (E2), `compHom_comm`
   (CompFunctor.lean:249) shrinks to 6 lines (E3), `pullHom_congr_left` (Square.lean:134) is deleted (E1),
   VectorBundle/Perfection.lean gets the import it needs.
   The final step of `essImage_..._of_hom` and of Section.lean:78-81 (`pullFunctorCompIso ≪≫ pullFunctorIso`) becomes one lemma.
B17 DS/HomOfSquare.lean (one theorem, only rephrases `comm_of_isPullback_of_square`) moves into DS/Square.lean after that lemma, same
   name; delete the file, fix the import in Blowup/Local.lean, merge the references section into Square.lean.
B18 DS/CofilteredLimit.lean:292 `isStackFor_singleton_of_conePullback`: no use (plan_use.txt); it is the one-member case of
   `isStackFor_ofArrows_of_conePullback`, and PerfectionLimit.lean:283-288 repeats its PUnit reduction. Delete it and point the
   docstrings of CofilteredLimit.lean:58, CharPSpec.lean:24 and VCover/Presentation.lean to the family version.
B19 AG/Frobenius/PerfectionLimit.lean:137 `isAffineHom_frobeniusTower_map` (`:= inferInstance`), :427-449 `perfectionIsoOfIsLimit` and
   its two lemmas (= `IsLimit.conePointUniqueUpToIso` and its lemmas): no use, delete.
B20 AG/Descent/PerfectionFppf.lean:184, :192 `isStackFor_perfection_comp_bot`, `_ofArrows_sigmaι`: no use, and they ask for an fpqc stack
   where a Zariski stack suffices: they are `isStackFor_perfection_comp_of_mem_zariskiPrecoverage F` at `bot_mem_zariskiPrecoverage S`
   and `ofArrows_sigmaι_mem_zariskiPrecoverage X` (compiled: CL/revsites/B.lean). Delete.
B21 AG/Morphisms/AbstractBlowupSquare.lean:221, 226, 274, 283, 289, 294: `range_union_range`, `surjective_coprodDesc`,
   `mem_range_diagonal_or_mem_range_fst`, `isPullback_pullbackMap`, `isClosedImmersion_pullbackMap`,
   `mem_range_diagonal_or_mem_range_pullbackMap`: no use outside the file; consequences of `mem_range_or_mem_range`, of the
   `_of_isPullback` versions at `.of_hasPullback`, and of Mathlib's `IsPullback.pullback_map`. Delete.
B23 Only if DS/Restriction.lean is committed: the proof of `isStack_perfection_comp_picardGroupoidPseudofunctor_vTopology`
   (VStack/Invertible.lean:75) copies `core_isStack`; use its `isStack_toPseudofunctor_comp_core` or `IsStackFor.core`. Likewise
   `isStack_finitePresentationForget_comp` (FinitelyPresented.lean:55) can use `isStack_toPseudofunctor_comp` if that is shorter.
B22 VStack: the 3-line proof of `isEquivalence_toDescentData_vectPseudofunctor_perfection_map` (Core.lean:77) is repeated for invertible
   modules (Invertible.lean:90). State it once in Core.lean for any pseudofunctor F on schemes with
   `[((perfection p).op.toPseudofunctor.comp F).IsStack (vTopology p)]`, and specialise twice; both statements stay unchanged.

--------------------------------------------------------------------------------------------------------------------------------
## Batch 3: public API, hypotheses, naming, documentation
C1 AG/Sites/VTopology.lean gets the general C_p infrastructure hidden elsewhere, public:
   - `opensObj`, `opensι`, `exists_comp_opensι_eq`, the Mono instance, and `restrictHom` with its lemma if it does not need more
     imports (private in Perfection/Blowup/Local.lean:170-218); use `opensObj`/`opensι` in Perfection/Blowup/Basic.lean:154-158;
     expose bodies only as far as the consumers need;
   - instances for `(perfection p)`: CompactSpace, QuasiSeparatedSpace, open immersions (PerfectionFppf.lean:95-113) and
     `isAffineHom_perfection_map` (PerfectionLimit.lean:142), as far as VTopology's imports allow. The Flat instance stays in
     PerfectionFppf (needs PerfectionFlat). PerfectionLimit then no longer needs to import PerfectionFppf;
   - `isAffineHom_comp_perfection_map`, `compactSpace_comp_perfection_obj`, `quasiSeparatedSpace_comp_perfection_obj`,
     `isAffineHom_pullback_map_hom` (PerfectionLimit.lean:128-160) go to AG/Frobenius/Perfection/Cofiltered.lean beside
     `isAffineHom_comp_ι_map`. The last one uses `isAffineHom_of_isPullback`, which goes with it (final home: see P4).
C2 AG/Sites/VTopologyBlowupSquare.lean:62 private `ofArrows_pairArrows_mem_vTopology_of_universallyClosed` is general: make it public,
   and use it in NoetherianInduction.lean:158-168, which inlines it. Either put it in VTopology.lean (add the import
   DS/Pair.lean) or import VTopologyBlowupSquare in NoetherianInduction.
C3 `IsVSurjective.reindex`, `isVSurjective_iff_isVCover_appTop` (VTopology.lean:123, :134) move to AG/Morphisms/VSurjective.lean;
   `reindex` by `of_refinement` (compiled: CL/revsites/A.lean, C1).
C4 private `quasiSeparatedSpace_sigma` (VTopology.lean:109) is topology: public instance in a new file under TauCeti/Topology/ (no such
   result exists in Mathlib or TauCeti; look at the present layout, e.g. TauCeti/Topology/QuasiSeparated.lean).
C5 AG/VectorBundle/Limit.lean:87 `exists_pullback_map_eq_of_finiteLocallyFree_of_pullback_map_eq`: only `[CompactSpace (D.obj i)]` is needed.
   Compiled: CL/RevB.lean (use `omit [∀ i, CompactSpace (D.obj i)] in`; the older theorem :42 and the `variable` line stay). Weaken in the
   same way `exists_map_eq_of_vectPseudofunctor` (LimitObject.lean:194) and `exists_modulesPullHom_eq_of_modulesPullHom_eq`
   (VectorBundle/Perfection.lean:354).
C6 IsoLocus.lean:65 `isUnit_iff_basicOpen_eq_top`: state it for `s : Γ(X, U)`, `IsUnit s ↔ X.basicOpen s = U` (compiled: RevD.lean, T3),
   name `isUnit_iff_basicOpen_eq`.
C7 RT/Valuation/FinitePresentation.lean:55 `Submodule.inf_smul_sup_le_smul_of_disjoint`: `[Ring R]` (compiled: T2.lean, t6).
C8 PerfectUniversalHomeomorphism.lean:382 `Scheme.Hom.isIso_perfection_iff`: `@[simp]`, as its siblings in Frobenius/Perfection.lean:889-937.
   Run the simpNF linter on it.
C9 AG/Descent/Perfection/ClosedPair.lean:121 `isStackFor_perfection_comp_vectPseudofunctor_specMap` is about a pair of closed immersions,
   but reads like the affine v-cover theorem: rename `isStackFor_perfection_comp_vectPseudofunctor_pairArrows_specMap` (pattern of
   `vectPseudofunctor_isStackFor_pairArrows_specMap`). Uses: only this file and docstrings.
C10 AG/Descent/FiniteLocallyFreeSheaf/Pseudofunctor.lean:68, :78 `isFiniteLocallyFree_pullback_comp(_iff)`: facts on `M : A.Modules`; rename
   to `_root_.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_pullback_comp(_iff)` in place (final home: P4).
C11 same directory, ClosedPair.lean:60-110: `vectPseudofunctor_mapComp'_{hom,inv}_toNatTrans_app_hom`,
   `vectPseudofunctor_toDescentData_obj_hom_hom`, `.._obj_hom_comp_iff` are private general API: move to Pseudofunctor.lean, public.
C12 AG/Descent/Perfection/Blowup/Local.lean:112 `IsAbstractBlowupSquare.exists_restrict_comap` moves to
   AG/Morphisms/AbstractBlowupSquare.lean beside `restrict`. There add the blowup square for any closed immersion j with
   `j.ker = I` (now inline in Perfection/Blowup/Basic.lean:181-194), and use it.
C13 Attribution and docs:
   - Pseudofunctor.lean follows Descent/FiniteLocallyFreeSheaf/{Basic,Fpqc}.lean (Axel Delaval, Jie Xu, Shitan Xu): 37 of 39 lines of
     `isFiniteLocallyFree_spec_of_mem_fpqcTopology` and 211 of 353 lines of the file agree after renaming. Say so in the module
     docstring and add the three names to its `Authors:` line;
   - `## References` (Bhatt-Scholze, Projectivity of the Witt vector affine Grassmannian, Invent. Math. 209 (2017)) in DS/Square.lean
     (Section 2; done if B17 merged it), FrobeniusTrivialization.lean and AmpleUniform.lean (Section 4, as in
     RelativeFrobeniusTrivialization.lean:50-53);
   - VectorBundle/Perfection.lean:97-102: delete "they are only used in this file";
   - DS/Square.lean docstring: point to DS/Square/CategoricalPullback.lean; AbstractBlowup.lean and Invertible.lean in VStack: say
     "for Witt vectors of length one" beside Theorem 4.1 (ii), and in Invertible.lean "for vector bundles" (docstrings only).

--------------------------------------------------------------------------------------------------------------------------------
## Batch 4: file moves and splits (git mv, imports, docstrings, no forwarding modules)
None of the new paths exists at the base or on refs/upstream/main (checked with CL/up_files.txt). The new imports of batches 1-3 make no
cycle (checked with CL/cyc.py). AG/Sites/VTopology/Perfect.lean of unit N1 already lies in the directory of D6.
D1 Descent/PerfectionFppf → Descent/Perfection/Fppf; D2 Descent/PerfectionLimit → Descent/Perfection/Limit;
D3 Frobenius/PerfectionLimit → Frobenius/Perfection/Limit; D4 Frobenius/PerfectionFlat → Frobenius/Perfection/Flat;
D5 Frobenius/PerfectUniversalHomeomorphism → Frobenius/Perfect/UniversalHomeomorphism;
D6 Sites/VTopology, VTopologyAffine, VTopologyBlowupSquare → Sites/VTopology/{Basic,Affine,BlowupSquare};
D7 VectorBundle/LimitObject → VectorBundle/Limit/Object (Limit.lean itself is a base file: P1);   (all of D1-D7 under AG/)
D8 RT/Perfect/ColimitFlat → RT/Perfect/Colimit/Flat; D9 RT/RingHom/VCoverEqualizer → RT/RingHom/VCover/Equalizer;
D10 RT/Valuation/SubringCompact → RT/Valuation/ValuationSubring/Compact; D11 DS/Square → DS/Square/Basic.
D12 Split AG/Limits/Affine/VCoverStage.lean (739 lines, no scheme in it):
   - AG/AdicSpace/ValuationSpectrum/PatchTopology.lean: `isClopen_patchTopology_setOf_vle`, `t2Space_patchTopology`,
     `continuous_patchTopology_comap`, `exists_forall_comap_mem_of_isClosed_patchTopology`;
   - AG/AdicSpace/ValuationSpectrum/OfValuationRing.lean: `ofValuationRing`, `vle_ofValuationRing`, `comap_subtype_valuationSubring`,
     `vle_one_comap_ofValuationRing`, `exists_comap_ofValuationRing_eq`;
   - RT/RingHom/VCover/ValuativeLift.lean: `HasValuativeLift` and its API, up to `isVCover_iff_forall_hasValuativeLift`;
   - RT/RingHom/VCover/Stage.lean: the open lifting locus and the descent to a stage.
   Distribute the module docstring and references. Then in ValuationSubring/Compact.lean use the sets {v | vle x 1} through
   `isClopen_patchTopology_setOf_vle` and delete the private `mem_valuationSubring_iff_mem_basicOpen` bridge.
D13 `IsAbstractBlowupSquare.isPullback_qcqsCharPScheme` and `.isEquivalence_toCategoricalPullback`
   (Descent/Perfection/VStack/AbstractBlowup.lean:75, :83; any v-stack, no perfection) → new AG/Sites/VTopology/CategoricalPullback.lean,
   names and statements unchanged; AbstractBlowup.lean keeps the two Vect(U^perf) theorems and imports it publicly.
D14 General part of FrobeniusTrivialization.lean (no blowup, ample divisor or Frobenius):
   `pullbackObjFreeIso`, `pullbackFreeHom` and its API with the two private pasting lemmas and
   `exists_pullbackFreeHom_eq_of_surjective_pullbackSections` (:89-283) → AG/VectorBundle/Free/Pullback.lean;
   `Hom.isIso_pullback_map_of_range_comp_subset_fiberSubsetOpen`, `mem_fiberSubsetOpen_isoLocus_of_isIso_pullback_map`,
   `isIso_of_isIso_pullback_map_of_surjective` (:290-323) → AG/VectorBundle/IsoLocus.lean;
   `IsLimit.exists_pullbackFreeHom_eq_of_finiteLocallyFree` (:337) → AG/VectorBundle/Limit/Object.lean.
D15 AG/Blowup/VCoverRefinement.lean:81 `RingHom.IsVCover.exists_fin_subalgebra_fg_faithfullyFlat_finitePresentation` (rings only)
   → RT/RingHom/VCover/FaithfullyFlatModel.lean.
D16 RT/Perfect/ColimitFlat.lean: `RingHom.IsVCover.of_isPRadical`, `.of_comp_isPRadical` → RT/RingHom/VCover/IsPRadical.lean;
   `ColimitPerfection.mk_eq_mk_of_le`, `.exists_forall_eq_mk` → RT/Perfect/Colimit.lean (addition).
D17 `namespace PerfectRing` of PerfectUniversalHomeomorphism.lean → RT/Perfect/UniversalHomeomorphism.lean, with a ring form of
   `IsUniversalHomeomorphism.bijective_of_perfectRing` (φ integral, `g ↦ g.comp φ` injective into fields, comap surjective), from which
   the Spec form and VCoverDescent.lean:74-91 follow, so that VCoverDescent loses its AlgebraicGeometry import. The ring form needs
   that the injectivity passes to the subalgebra A[b] (extend two maps A[b] → K to B after enlarging K, B being integral over A[b]).
   If that is not short, move only the PerfectRing section, keep the Spec proof, and say so.
D18 RT/Valuation/FinitePresentation.lean: `Ideal.IsHomogeneous.fg_of_fg_map_quotient` with its private lemma
   → RT/GradedAlgebra/Homogeneous/FiniteGeneration.lean.
README links to update (roadmap/README.md): [flat] D1, [limit] D2, [square] D11, [stage] D12 (→ RT/RingHom/VCover/Stage.lean).
TauCeti.lean is an empty umbrella; nothing to update there.

--------------------------------------------------------------------------------------------------------------------------------
## Postponed to the pull requests (edits of main's files, or need the newer upstream main)
P1 Directory moves of base files, each in the PR that adds the first sibling: Frobenius/Perfection.lean → Perfection/Basic,
   Frobenius/Perfect.lean → Perfect/Basic, VectorBundle/Limit.lean → Limit/Basic (importer LineBundle/Limit.lean),
   Limits/Affine/VCover.lean → VCover/Basic, RT/RingHom/VCover.lean → VCover/Basic, RT/Perfect/Colimit.lean → Colimit/Basic,
   RT/Valuation/ValuationSubring.lean → ValuationSubring/Basic (already has a directory on main).
P2 Prerequisite refactor PRs of main:
   a. DS/IsStack.lean `private namespace Comp` (:106-597, about 490 lines) is a special case of DS/LocalEssImage.lean. Extract the step
      without `hv` and prove `IsStackFor.comp` from it; compiled: CL/revsites/G.lean (G1, G2). Upstream changed one line of IsStack.lean.
   b. `IsVCover f := ∀ V φ, f.HasValuativeLift φ` in RT/RingHom/VCover.lean; restate `TauCeti.exists_lift_iff_exists_isPrime_le`; get
      base change, `comp`, `of_comp` from single-map lemmas; `isVCover_iff_forall_hasValuativeLift` becomes the unfolding lemma.
   c. fpqc locality once for a property of modules, giving Fpqc.lean, Basic.lean (invertible) and Pseudofunctor.lean (finite locally
      free); compiled: CL/revsites/F.lean, F1, F2 (tidy its two cover universes). The stack step likewise; with
      `isStackFor_invertiblePseudofunctor_of_vectPseudofunctor` the invertible stack follows from Vect.
   d. AG/Sites/Big/FaithfullyFlat.lean: the criterion `isSheafFor_bigPresheaf_singleton_of_injective_of_exact` replaces its private
      Amitsur lemma; files /tmp/claude-0/s/646376591868/scratchpad/M3/patches/{FaithfullyFlat,PerfectVCover}.lean, `apply.sh ff`
      (steps `vc` and `iso` of apply.sh are already in the tree: the files are identical). Optional step `sieve` is void after B15.
   e. LineBundle/Limit.lean:153-190 `InvertibleSheaf.exists_pullback_map_eq_of_isLimit` as a 5-line corollary of C5 (compiled: RevB.lean).
   f. `RingHom.IsVCover.exists_isLimit_spec_finitePresentation` (Limits/Affine/VCover.lean:36-51) from `ind_finitePresentation`;
      tested version /tmp/claude-0/s/646376591868/scratchpad/L3a/VCover_refactor.lean.
   g. DS/Core.lean: `core_isStack` from the presieve-level `IsStackFor.core`, which the new DS/Restriction.lean proves (unit N1) and which
      belongs in Core.lean.
   h. DS/DescentData.lean, older lines: `descentData_isGroupoid` by `isIso_of_isIso_hom`, `homMkOfIsPullback` by `map_comp_pullHom`;
      Discrete/TwoFiberProduct.lean:375-380 likewise; DS/Pair.lean:241-300 `comm_of_isPullback_of_pair` by `comm_of_eq`, `comm_symm`.
   i. Blowup/Modification.lean:95-102: the lemma "a proper closed support has empty interior", shared with
      `isDominant_blowupToBase_of_support_ne_top`; move that and `isDominant_blowupToBase` (FractionAlgebra.lean:440-455) there.
   j. IdealSheaf/Sequence.lean:242 uses the quasi-coherence instance once it is there (P4).
P3 After syncing with upstream main (c3f54c2e8b):
   - AG/VectorBundle/Affine/Pullback.lean is on main, byte-identical, and has no importer on the branch: it drops out of the diff.
   - AG/Descent/QuasicoherentSheaf/Sections.lean: use main's `sectionsFunctor_map_top_bijective`: M3/patches/Sections.rebased.lean, `apply.sh rebase`;
     then `pullback_hom_ext_of_pullbackSectionsLE_top` → Modules/Pullback/GlobalSections.lean, which frees BalancedExtension.lean and
     Affine/Patching.lean from a Descent import.
   - Flat models: main has RT/Flat/Models.lean (`Module.Flat.exists_subalgebra_fg_of_finitePresentation`); put
     `exists_subalgebra_fg_flat_finitePresentation_of_isPrime` and `exists_finiteType_int_flat_finitePresentation_of_isPrime` there and
     check whether main's theorem shortens FppfModel.lean.
   - main's Modules/Pullback/{Congr,Coherence}.lean, VectorBundle/{Functoriality,OpenHom,Transport}.lean and
     DS/PullHomMapObj.lean are new: search them again (Q2) for the pasting lemmas of FrobeniusTrivialization.lean:196-230,
     `pullbackMapOfCommSq` and `pullbackFreeHom`. RT/TensorProduct/Maps.lean adds `rTensor_comp`,
     `Subalgebra.rTensor_val_comp_rTensor_inclusion`, which shorten AdjoinFinset/BaseChange.lean.
P4 Final homes in base files (declaration → file):
   - `map_comp_pullHom`, `pullHom_congr`, `pullHom_eq_pullHom_iff`, `map_eq_map_of_comp` → DS/IsPrestack.lean;
   - private `modulesPullHom_*` (VectorBundle/Perfection.lean:108-183) and `modulesPullIso`, public →
     Descent/QuasicoherentSheaf/PullHom.lean (changed upstream);
   - `opensDiagramHomOfLE`, `opensConeι`, `opensConeHomOfLE`, their lemmas, `exists_lift_opensDiagram`, `isPullback_homOfLE_of_inf_le`,
     `exists_lift_of_inf_le` (LimitObject.lean:127-304), public → Limits/Affine/OpensDiagram.lean, whose private
     `compactSpace_opensDiagram_obj`, `quasiSeparatedSpace_opensDiagram_obj` (:118, :125) become public and replace the copies in
     LimitObject.lean:323, :340-344;
   - `isAffineHom_of_isPullback` → Morphisms/Affine/BaseChange.lean (or Separated.lean);
     `Scheme.ofArrows_mem_fpqcTopology_of_finite` → Sites/Fpqc.lean; `Scheme.exists_isAffine_flat_comp_eq_of_isAffineHom` → Morphisms/Flat;
   - `iterateFrobenius_preimage`, `iterateFrobenius_appLE_apply` → Frobenius/Iterate.lean; `IsPerfect.isIso_iterateFrobenius` →
     Frobenius/Perfection.lean (first file with both imports);
   - `isFiniteLocallyFree_pullback_comp(_iff)` → VectorBundle/FiniteLocallyFree.lean; `isUnit_iff_basicOpen_eq` → ResidueField.lean;
   - from AmpleUniform.lean: `subsingleton_cohomology_biproduct` → Cohomology/Biproduct.lean, `subsingleton_cohomology_tensor_free` →
     Cohomology/DimensionShifting.lean, the two `pushforwardSubscheme` instances → IdealSheaf/Sequence.lean,
     `nonempty_sheaf_pow_iso_tensorPow` → beside `LineBundleClass.mk_toInvertibleSheaf_pow`;
   - from FractionAlgebra.lean: the `IsLocalRing.*` lemmas → RT/Valuation/LocalSubring.lean, `isOpen_setOf_mem_range_algebraMap_stalk` →
     Modules/RationalFunctions.lean, the new facts on `baseRingToFunctionField` → Scheme/BaseAlgebra.lean,
     `stalkIdeal_comap_ofIdealTop_map_ΓSpecIso_inv` → IdealSheaf/Stalk.lean, `isEffectiveCartier_comap_ofIdealTop_of_prod` →
     EffectiveCartierDivisor/Basic.lean, `support_ofIdealTop_map_ΓSpecIso_inv_ne_top` → IdealSheaf/OfIdealTop.lean;
   - from FppfModel.lean: `exists_notMem_flat_localizationAway`, `exists_algHom_flat_finitePresentation_comap_eq` → RT/Flat/Locus.lean; the
     open-image and faithful flatness lemmas → RT/Flat/FaithfullyFlat/; `Subalgebra.exists_fg_forall_algebraMap_mem`,
     `Algebra.TensorProduct.exists_ringHom_comp_eq_of_flat` → the Subalgebra and TensorProduct files;
   - from VCoverEqualizer: `Algebra.TensorProduct.apply_eq_apply_of_tmul_one_eq_one_tmul` → RT/TensorProduct/Maps.lean,
     `RingHom.exists_field_comp_eq_comp_of_ker_eq` → RT/Spectrum/Prime/TensorProduct.lean, the integrality criterion →
     RT/Valuation/ValuationSubring.lean;
   - `Submodule.inf_smul_sup_le_smul_of_disjoint` → TauCeti/Algebra/Module/Submodule/;
   - `isPullback_of_bijective_pullbackLift` (Perfection/ClosedPair.lean), `existsUnique_of_isPullback` (Affine/Patching.lean), surjectivity of
     the projections of a pullback square along a surjection (hπ₁, hπ₂ in FiniteLocallyFreeSheaf/ClosedPair.lean:220-222), public →
     TauCeti/Algebra/Category/Ring/Pullback.lean; `exists_surjective_comp_eq_quotientMk` → the ring quotient lemmas;
   - `isPushout_algebraMap_tensorProduct_map` (AdjoinFinset/BaseChange.lean) → RT/TensorProduct/BaseChange/Algebra.lean;
     `ind_finitePresentation` → Limits/Affine/VCover.lean;
   - Morphisms/IsoLocus.lean: "if range v ⊆ f.isoLocus then `pullback.snd f v` is an isomorphism", now inline in
     Perfection/Blowup/Basic.lean:122-129.
P5 Decisions for the pull requests:
   - Namespace: `IsVSurjective`, `IsAbstractBlowupSquare`, `QCQSCharPScheme` live in Mathlib's `AlgebraicGeometry`; main mostly uses
     `TauCeti.AlgebraicGeometry` for its own notions (IsModification, IsAlteration, IsUniversalHomeomorphism), but also has
     `AlgebraicGeometry.FamilyOfCurves` and `RelativeDimensionLE`. Renaming changes the name of the main theorem and touches all files; decide
     once, before the first PR.
   - TauCeti/Algebra/Category/ModuleCat/FiniteProjective/Colimit.lean has no importer and no roadmap entry: leave it out of the PRs
     unless a target needs it.
   - Stacks tag of the object part (LimitObject.lean:373): 01ZR (1) follows main's LineBundle/Limit.lean:402; Lemma 32.10.3 (0B8W) may be the
     right tag for both. The Stacks site could not be reached; check there and change both together. Same for tag 053E.
   - PR bodies: `Roadmap: PerfectSchemeVDescent`, quality pass. Q2 on open PRs was not possible here (GitHub search refused).
     Q3 lines beginning `declined`: `hA'` in `IsVCover.of_comp_isPRadical`; invertibility of τ in `exists_hom_of_isPullback_of_square`;
     `[IsLocallyNoetherian S.obj]`, hJ, hA and `ker = I` in Perfection/Blowup; `hI` in `.._blowupToBase_specMap`; Noetherian and finite type
     in Perfection/Noetherian.lean; one surjection too many in `vectPseudofunctor_isStackFor_pairArrows_specMap`;
     `[M.IsQuasicoherent]` in `existsUnique_pullback_map_eq_of_isPullback`. Reasons in deferred8.md and deferred9.md.
   - One topic per PR; CharPSpec.lean goes with its consumer VStack/Basic.lean. Perfection/UniversalHomeomorphism.lean
     proves a special case of the main theorem and has no importer (roadmap entry [uh]): say in the PR why it stays.

## Dropped (checked, wrong, already done, or cosmetic)
- M3 patches `vc` and `iso`: already in the tree (0 differing lines).
- "Reuse `isIso_of_isIso_hom` in Pseudofunctor files", abbreviation for `(perfection p).op.toPseudofunctor.comp vectPseudofunctor`,
  `inv` lemmas for `toCategoricalPullbackCompPullIso`, suffixes `Hom`/`NatTrans`, `f`/`fc` explicit, unneeded `open Opposite`,
  `_singleton_` in the name of the Noetherian theorem, `HasOfPostcompProperty` strengthening in FinitePresentation/Over.lean, affine diagonal
  instead of separated in `isAffineHom_of_isPullback`, criterion for `finitePresentationHTopology`: optional, no consumer.
- Moving the two unfolded theorems of VStack/Core.lean to Basic.lean: the reviewer calls it non-blocking, and Core's docstring covers them.
- General stack lemma for a comap precoverage in CompFunctor.lean: now `isStack_toPseudofunctor_comp` of DS/Restriction.lean, see B23.
- 0B8W as an error of the branch: it follows main's convention, see P5.

--------------------------------------------------------------------------------------------------------------------------------
## For the pull requests (added by the tidy unit, HEAD ff52286f40)
Edits of files that main has and the branch does not modify, or that need more than additions:
- Bicategory/Functor/Core.lean: final home of `Pseudofunctor.comp_core` (now in DS/Restriction.lean, its only user).
- DS/IsPrestack.lean: final home of `IsPrestackFor.existsUnique_map_eq_ofArrows(_pullback)` (now at the end of DS/DescentData.lean),
  next to `IsPrestackFor.existsUnique_map_eq`.
- DS/Core.lean: instance `core_isPrestack` (F a prestack implies F.core a prestack); it shortens the non-core half of
  Examples/AlgebraicGeometry/Descent/VectorBundleDualNumber.lean.
- Bicategory/Functor/LocallyDiscrete.lean: public home of the private `map_compIso_inv_comp_compIso_hom_comp` (DS/Refinement.lean), next to
  `map_compIso_inv_comp_compIso_inv`; then `toDescentDataCompPullFunctorIso_hom_app_hom_eq` can go to DS/DescentData.lean.
- Monoidal/Rigid/Functor.lean: the two exact-pairing lemmas of Monoidal/TensorHom.lean.
- Limits/Shapes/Pullback/Categorical/Monoidal.lean (upstream main only): use the public lemmas of Monoidal/TensorHom.lean, delete the
  private copies; likewise the special cases in Monoidal/Free/{DualitySignature,TensorSignature}/Basic.lean.
- AG/Descent/QuasicoherentSheaf/PullHom.lean: derive `Scheme.Modules.pullHom_δ_comp_tensorHom_comp_μ` from the general
  `LocallyDiscreteOpToCat.pullHom_δ_comp_tensorHom_comp_μ` (modulesPseudofunctor is monoidal now) or remove it.
- AG/Modules/Pullback/InternalHom/Evaluation.lean: `Scheme.Hom.eq_pullbackInternalDualComparison`; AG/VectorBundle/Dual/Basic.lean:
  `exactPairingObjDual_evaluation` (both now in AG/VectorBundle/Dual/Evaluation.lean).
- AG/LineBundle/Endomorphisms.lean or Pullback.lean: `mapAut_pullback_unitsGlobalSectionsMulEquivAut` (now in the branch file
  AG/LineBundle/Automorphisms.lean, which is not restricted to affine schemes any more). `qcohSmul_injective` of LineBundle/Cocycle.lean and
  `bijective_homMk_qcohSmul` (AG/Descent/FiniteLocallyFreeSheaf/Invertible.lean) belong together after QuasicoherentSheaf/PullHom.lean.
- RT/RingHom/VCover.lean: `RingHom.IsVCover.injective` (now in VCover/Equalizer.lean); new lemma "surjective with kernel in the nilradical is a
  v-cover", from which `DualNumber.isVCover_fstHom` follows.
- AG/VectorBundle/Rank.lean: `rank_eq_of_iso` for isomorphisms in `FiniteLocallyFreeSheaf X`; removes `ι.mapIso` in both FixedRank.lean files.
- A Morphisms file: "functions on a reduced scheme agree if they agree on a jointly surjective family", private
  `eq_of_forall_appTop_eq` in VStack/Units.lean.
- Citations: Modules/Pullback/Monoidal/Basic.lean:37 places tag 03EL in *Sheaves of Modules*; it should be 01CD. Check
  Modules/Quasicoherent/GradedAlgebra/Pullback.lean as well.
Q3 lines: `[Finite ι]` for the refined family in VStack/Refinement.lean is gone. `hA : (p : A) = 0` in the exactness statements of
RT/Perfect/VCoverDescent.lean stays `declined`: removing it needs a new proof (seminormality), and residue fields need not be perfect then.
`QuasiSeparatedSpace (X i)` in VStack/Perfect.lean stays: for a general F nothing is known off qcqs schemes.
Skipped as cosmetic: `isStack_finitePresentationForget_comp` through `isStack_toPseudofunctor_comp` (it is two lines already), redundant
imports of the Monoidal files, monoidal structure on `vectPseudofunctorEquiv X` (no consumer).
