
## R0 (files in the tree)
* `TauCeti/Algebra/Category/Ring/PerfAlg.lean`: `PerfAlg`, `Fp`, instances `PerfectRing A.obj p`, `IsReduced A.obj`,
  `PerfAlg.natCast_eq_zero`, `isPerfectFpAlgebra_pi`, `PerfAlg.eq_of_forall_isField`. Import this for `PerfAlg`/`Fp`.
* `TauCeti/RingTheory/Perfect/PointModule/{Basic,Pow,VCover}.lean`: all of section R0. Unchanged names unless listed here.
  Bodies are not exposed: use the lemmas (`restrict_eq_map` relates `restrict` to `PresheafOfModules.map`).
* `eq_of_forall_perfectField` -> `PointModule.IsCartesian.eq_of_forall_isField (hM : M.IsCartesian) [Module.Flat A.obj (M.value x)]`.
  For a bundle: `have := hM.projective x; hM.isCartesian.eq_of_forall_isField h`.
* `IsVectorBundle.existsUnique_restrict_eq` -> `IsCartesian.existsUnique_restrict_eq hM x f hf s hs`, again with `[Module.Flat ..]`.
* `IsVectorBundle.pow_ne_zero hM hK ha m` -> `PointModule.pow_ne_zero hK ha m` (no bundle hypothesis needed).
* `PointModule.pow_smul` -> `PointModule.smul_pow`; new `PointModule.zero_pow (hm : m ≠ 0)` (replaces `pow_eq_zero_of_eq_zero` of P7b),
  `PointModule.pow_zero`, `PointModule.pow_succ`. For `a ⊗ₜ b ≠ 0` over a field: `let := hA.toField` and the existing
  `TauCeti.tmul_ne_zero ha hb` (LinearAlgebra/TensorProduct/Separation.lean).
* `appAt_tensorPowMap_pow`, `appAt_tensorPowMulIso_hom_pow`, `appAt_pullbackTensorPowIso_hom_pow` are simp lemmas.
* `IsVectorBundle.tensorPow` is now for every rank (`r ^ m`); for lines use `IsVectorBundle.tensorPow_of_rank_one`
  (the old statement). Also `IsVectorBundle.tensorObj` (rank `r * r'`), `isVectorBundle_unit`, `IsCartesian.tensorObj`.
* `nonempty_pullback_iso_of_iso j e ι L D h` -> `nonempty_pullback_comp_iso η h` for maps, not isomorphisms (applies to `(j ≪≫ e).hom`
  up to `rfl`).
* `pullbackTensorPowIso η M m` is an abbreviation of `(pullback η).mapTensorPowIso M m` (`pullbackMonoidal` is the monoidal
  structure), so naturality and composition come from `TensorPow/MonoidalFunctor.lean`.
* `appAt_injective` of P7b: use `(bijective_appAt_hom φ x).injective`.
* New: `mkSection` (section from compatible values) with `eval_mkSection`, `sections_ext`, `restrict_eval`, `appAt_restrict`, `restrict_restrict`,
  `restrict_id`, `restrict_smul`, `restrict_pullback`, `appAt_pullback_map`, `appAt_pullbackComp_hom_app`/`_inv_app`, `restrict_unit`, `restrict_tmul`.
* Proving or using `IsCartesian`: `isCartesian_iff`, `isIso_homEquiv_symm_restrict_iff` (the condition for one map is `IsBaseChange`),
  `IsCartesian.isBaseChange`.
* Helpers elsewhere: `CategoryTheory/Monoidal/TensorPow/Mul.lean` (`tensorPowMulIso_zero`, `_succ`, `_succ_hom`),
  `RingTheory/Flat/Reduced/PrimeDetection.lean`, `RingTheory/RingHom/VCover/FiniteFamily.lean`.

## D1a (files in the tree)
* Files `RingTheory/Filtration/DeterminantLine/Adic/{Graded,Adapted,Basic}.lean`; import `...Adic.Basic` for everything. Helpers:
  `LinearAlgebra/LinearIndependent/Sigma.lean` (`linearIndependent_sigma_of_mkQ`), `LinearAlgebra/ExteriorAlgebra/WedgeKer.lean`
  (`ExteriorAlgebra.wedgeKer`), `LinearAlgebra/Matrix/Determinant/WeightTriangular.lean`.
* Namespaces: `TauCeti.AdicGraded`, `AdicDet`, `Filtration.adicSymbol`, `Filtration.adicDetCongr` -> `Ideal.AdicGraded I M`, `Ideal.AdicDet I M`,
  `Ideal.adicSymbol I m` (now an `A`-linear map), `Ideal.adicDetCongr I e`; `TauCeti.Filtration.*` -> `Ideal.Filtration.*`;
  `DemazureFiltration.detLineAdicEquiv` -> `Ideal.DemazureFiltration.detLineAdicEquiv` (abbrev).
* `AdicDet I M` is `TauCeti.detLine (A ⧸ I) (I.AdicGraded M)`, `adicDetCongr I e` is `(I.adicGradedCongr e).detLineCongr`: use the `detLineCongr` API
  (`LinearEquiv.coe_detLineCongr`, `LinearMap.detLineMap`).
* `AdaptedFamily F h`: fields unchanged; new `Y.symbol`, `Y.wedge`, `Y.symbolProd`, `Y.basis hh a`, `Y.symbolBasis h₀ hh`, `Y.map e hG`,
  `adicSymbolSpan_le`, `linearIndependent_mkQ_symbol`.
* `nonempty_adaptedFamily h₀`: `F` implicit, the condition `F.N h = ⊥` is not needed and was dropped.
* `Ideal.adicGradedCongr_refl`, `_symm`, `_trans` are simp lemmas, so `adicDetCongr` simplifies through `Ideal.adicDetCongr_refl`, `Ideal.adicDetCongr_trans` and `LinearEquiv.detLineCongr_symm`.
* `coe_detLineAdicEquiv_tprod h₀ hh Y hx`: `F`, `x` implicit; short form `coe_detLineAdicEquiv_tprod_wedge`.
* `detLineAdicEquiv_refine F G ..` -> `detLineAdicEquiv_detLineRefineOfEqZero hF₀ hFh hs h₀ hFG x` (same statement, `F G` implicit).
* `detLineAdicEquiv_congr e F G hF₀ hFh hG₀ hGh hG x` -> `detLineAdicEquiv_detLineCongr e hF₀ hFh hG x` (simp; the conditions on `G` follow from `hG`).
* To prove that two linear maps out of `F.detLine h` agree: `detLine_linearMap_ext (Y.wedge_ne_zero hh) _`.
* Also `Ideal.adicGradedMap I f` for any linear `f`, `Ideal.adicComponent`, `Ideal.adicSymbolSpan I P` (span of the symbols of a submodule).

## R1 (file in the tree)
* `TauCeti/RingTheory/RingHom/VCover/ValuationRing.lean`: `TauCeti.exists_isVCover_pi_valuationRing A hA` (`p` implicit): same conclusion,
  the hypothesis `[PerfectRing A p]` is not needed and was dropped.
* New: `RingHom.IsVCover.pi_residuePlace A` (any commutative ring): the v-cover to the product over `ResiduePlace (RingHom.id A)`
  (primes `j.prime` with a valuation subring `j.valuationSubring` of the residue field containing the image), if the factors are needed.

## A3 (files in the tree)
* `TauCeti/RingTheory/WittVector/DemazureFiltration/ValuationRing.lean` (namespace `TauCeti.WittVector`, not `TauCeti`):
  * `existsUnique_demazureFiltration_pi_valuationRing halg hQ htors F`: as in Stmts83, but `V`, `K` are implicit and `[CharP (K i) p]`, `[PerfectRing (K i) p]`
    are dropped; universes `V K : ι → Type w`, `Q` free. `F i` is compared with `G.baseChange (𝕎 (K i)) lTensor_subtype_span_p_injective_of_isReduced`.
  * `mem_demazureFiltration_N_iff_forall_fractionRing K halg G j x`: `K` explicit, `V` implicit, `hQ` and `htors` dropped (they follow from `G`);
    `V i` any perfect rings with total fraction rings `K i` (no domain or valuation ring).
  * New `mem_demazureFiltration_N_iff_of_injective hR hf halg G j x`: for `R` perfect with `p = 0` and any jointly injective `f i : R →+* K i`, `K i` reduced.
  * New `mem_span_p_of_forall_mem_map hR hf halg ha`: `p`-divisibility in `W(R)` is detected by the `W(K i)`.
* `injective_lTensor_span_natCast_wittVector` is deleted: use `TauCeti.WittVector.lTensor_subtype_span_p_injective_of_isReduced`.
* General forms: `Ideal.Filtration.mem_N_iff_forall_one_tmul_mem_baseChange` (`RingTheory/Filtration/BaseChange/Detection.lean`), arguments `hI hB h₀ j hgr x`, for every
  filtration with `N 0 = ⊤` and `hgr : ∀ k < j, Module.Projective (A ⧸ I) ((A ⧸ I) ⊗[A] F.GradedPiece k)` (`fun _ _ ↦ inferInstance` if
  `F.HasFiniteProjectiveGradedPieces`), so also for the coarse filtration of D2b; `Ideal.DemazureFiltration.existsUnique_forall_baseChange_eq`
  (`RingTheory/Filtration/Demazure/ValuationRing.lean`); `Module.Grassmannian.existsUnique_forall_baseChange_eq` for a product of rings and
  `..._of_valuationRing` (`RingTheory/Grassmannian/ProductRing.lean`); `TauCeti.Module.IsFPD.eq_zero_of_forall_one_tmul_eq_zero`
  (`Algebra/Module/PseudoCoherent/IsogenyCokernel/Detection.lean`): an isogeny cokernel `Q` embeds into `∏ B i ⊗ Q`.

## L0 (files in the tree)
* `WG/TypeUnion.lean` (all of section L0) and `Algebra/Order/BigOperators/Majorization/SumMin.lean` (generic facts on families).
* `TypeLE ν μ` is replaced by the existing `TauCeti.Majorizes ν μ` (same relation, same argument order; `Algebra/Order/BigOperators/Majorization.lean`).
  `TypeLE.refl`, `.trans` -> `Majorizes.refl`, `.trans`; equality of totals is `h.sum`; the definition of `TypeLE` is
  `majorizes_iff_forall_sum_min_le : Majorizes a b ↔ ∑ a = ∑ b ∧ ∀ c, ∑ min c (b i) ≤ ∑ min c (a i)` (SumMin.lean, import it for proofs).
  To get `TypeLE ν μ` from a lattice of type `ν`: `hasQuotientTypeLE_iff_sum_min_le hΛ f` and this lemma.
* `TypeLE.antisymm_of_antitone hμ hν h h'` -> `Majorizes.eq_of_antitone h h' hμ hν` (`h : Majorizes μ ν`, `h' : Majorizes ν μ`; SumMin.lean).
* `lowerTypes S`: body not exposed, use the simp lemma `mem_lowerTypes`; `lowerTypes_lowerTypes`, `wittTypeSubfunctor_lowerTypes` are simp;
  `finite_lowerTypes` as stated.
* `wittTypeSubfunctor`: body not exposed, use `mem_wittTypeSubfunctor`. New: `mem_wittTypeSubfunctor_iff_exists_hasQuotientTypeLE hK`
  (points over a perfect field `⟨.of K, hK⟩`), `wittTypeSubfunctor_mono (h : S ⊆ T)`, `wittTypeSubfunctor_le_of_forall_exists_majorizes`.
* `mem_wittTypeSubfunctor_of_isVCover f hf h`: `[Finite κ]` dropped (any `κ : Type`). It follows from the new
  `mem_wittTypeSubfunctor_of_injective f (hf : Function.Injective (RingHom.pi fun k ↦ (f k).hom.hom)) h` (any jointly injective family, `κ : Type*`),
  which replaces the earlier `mem_wittTypeSubfunctor_of_forall_mem_range_comap`.
* New: `exists_ideal_map_mem_wittTypeSubfunctor_iff S Λ : ∃ I, ∀ {B} (f : A ⟶ B), map f Λ ∈ Gr_S(B) ↔ I ≤ RingHom.ker f.hom.hom` (`Gr_S` is closed, any `S`).
* `hasQuotientTypeLE_awayNatCastBaseChange_map_iff φ μ Λ`: now for any `[Fintype ι]`, `μ : ι → ℕ`, and fields in any universes.
* New: `hasQuotientTypeLE_awayNatCastBaseChange_iff_of_ker_eq h μ Λ` (the bound depends only on the kernel of `A → K`), for any commutative ring `A`,
  any `[Fintype ι]` and any universes.
* `WittLattice n A`, `perfectSchubertFunctor p n μ` as stated (abbreviations, `WG/TypeUnion.lean`).

## P6a (file in the tree)
* `TauCeti/AlgebraicGeometry/LineBundle/Perfection/AugmentedBaseLocus.lean`, namespace `TauCeti.AlgebraicGeometry.LineBundleClass`; in both theorems
  `f` and `hB` are explicit (in this order), `hX`, `i`, `l` implicit.
* `isSemiample_pullback_perfection_iff f hX hB i hl` -> `isSemiample_pullback_perfection_iff_of_augmentedBaseLocus_subset f hB hl`, same statement.
* `eventually_exists_pullbackSections_perfection_eq` -> stronger `IsSemiample.surjective_pullbackSections_perfection_of_augmentedBaseLocus_subset
  f hB (h : l.IsSemiample) hl hm (hM : mk M = l ^ m) : Function.Surjective ((i.perfection p hB hX).pullbackSections M.obj ⊤)`: every section on `B^perf`
  extends itself, without a `p`-power (roots are unique on perfect schemes). For `tensorPow L.obj m` take `hM := mk_objTensorPow L m`.
  The old statement, derived from it for all `e` in 5 lines: `paper/u/P6a/Eventually.lean`. Step (E) of P7a can use surjectivity directly.
* Also: `isSemiample_pullback_fromPerfection_iff` (simp), `augmentedBaseLocus_eq_preimage_of_pullback_fromPerfection_eq_pow`,
  `extendsSectionsUpToPowers_fromPerfection`.

## A4 (files in the tree)
* `TauCeti/RingTheory/Filtration/Demazure/Incidence.lean`, namespace `Ideal.DemazureFiltration`.
* `nonempty_demazureFiltration_sub_one_iff f hsum hϖ P hP hlen` -> `nonempty_sub_one_iff_of_linearEquiv hϖ hP f hsum hlen` (`P` implicit), with the
  condition in the equivalent shorter form `∀ k, ∑ j, min k (μ j - 1) + #{l | 0 < ν l} ≤ ∑ l, min (k + 1) (ν l) + (same length as before)`
  (cast to `ℕ∞` in the same way), so `a k = ∑ min k (μ - 1) + #{0 < ν} - ∑ min (k + 1) ν` in A5. The old form is derived from it in `paper/u/A4/Check.lean`.
* New `nonempty_sub_one_iff_of_length_eq hϖ hP hM hlen`: the same without `ν`, for any `M` with `length M = ∑ μ`; `#{0 < ν}` and `∑ min (k + 1) ν` are replaced by
  the lengths of `M ⧸ 𝔪 M` and `M ⧸ 𝔪 ^ (k + 1) M`.
* New `nonempty_iff_sum_min_le_length`: `Nonempty (𝔪.DemazureFiltration μ M) ↔ length M = ∑ μ ∧ ∀ k, ∑ min k μ ≤ length (M ⧸ 𝔪 ^ k M)`.
* `RingTheory/Length/ScalarMultiple.lean`: `TauCeti.length_quotient_smul_top_add_length_quotient a (h : K ≤ P)` (length of `P ⧸ a P`).

## A5 (file in the tree)
* `TauCeti/LinearAlgebra/FiniteDimensional/Pencil.lean`: `exists_pencil` -> `Submodule.exists_pencil_le_finrank_inf_baseChange hC hFF' hF'F hF hF'`.
  More general: `[FiniteDimensional K V]` and `hCtop` dropped; any index type with `hC : IsChain (· ≤ ·) (Set.range C)` (for a monotone `C` pass
  `hC.isChain_range`; for an antitone one also a chain); `a` implicit; `L` any division ring over `K`; `hdim`, `hne` replaced by
  `hFF' : ¬ F ≤ F'` and `hF'F : ¬ F' ≤ F` (from the old ones: `fun h ↦ hne (Submodule.eq_of_le_of_finrank_eq h hdim)` and
  `fun h ↦ hne (Submodule.eq_of_le_of_finrank_eq h hdim.symm).symm`).
  The conclusion gives `F ⊓ F' < (H ⊔ K ∙ y) ⊓ F'`; the inequality of dimensions is `Submodule.finrank_lt_finrank_of_lt` of it.
  The derivation of the old statement is checked in `paper/u/A5/Check.lean`.

## D1b (files in the tree)
* `RingTheory/Filtration/Quotient.lean`, `RingTheory/Filtration/DeterminantLine/Quotient.lean`, `RingTheory/Filtration/DeterminantLine/Adic/{BaseChange,Quotient}.lean`.
* `adicDetBaseChange hJ e` (semilinear) -> `Ideal.adicDetBaseChangeEquiv hJ e : (A' ⧸ J) ⊗[A ⧸ I] I.AdicDet M ≃ₗ[A' ⧸ J] J.AdicDet M'`
  (needs `[I.IsMaximal] [Nontrivial (A' ⧸ J)]`); the old map is `fun x ↦ adicDetBaseChangeEquiv hJ e (1 ⊗ₜ x)`.
  `adicDetBaseChange_injective` -> `Ideal.adicDetBaseChangeEquiv_one_tmul_injective hJ e`. Value in the exterior algebra: `Ideal.coe_adicDetBaseChangeEquiv_tmul`.
  Also `Ideal.adicGradedBaseChangeEquiv hJ e` with its value on symbols (any ideal `I`).
* `detLineAdicEquiv_baseChange` -> `Ideal.Filtration.detLineAdicEquiv_baseChange hJ e hG hF₀ hFh x`: right-hand side `adicDetBaseChangeEquiv hJ e (1 ⊗ₜ κ_F x)`;
  `F`, `G` implicit; the conditions on `G` and `hinj` follow (flatness) and were dropped. For Demazure filtrations it applies by `exact` with `hJ := rfl`,
  `e := .refl A' (A' ⊗[A] M)` (give `(I := I) (M := M)`; checked in `paper/u/D1b/lint.lean`).
* `quotient F P` -> `Ideal.Filtration.quotient` (`F.quotient P`); `hasFiniteProjectiveGradedPieces_quotient F hP` -> `Ideal.Filtration.HasFiniteProjectiveGradedPieces.quotient hP`.
* `reducedSubquotientMkQ` -> isomorphism `F.reducedSubquotientQuotientEquiv a (hP : P ≤ F.N b)`.
* `detLineQuotientEquiv F hP` -> `Ideal.Filtration.detLineQuotientEquiv (hP : P ≤ F.N h)` (from `hP : F.N h = P` use `hP.ge`); `detLineQuotientEquiv_tprod` is a simp lemma,
  factors `(F.reducedSubquotientQuotientEquiv i _).projectiveDeterminantCongr (x i)` (the old form is derived in `paper/u/D1b/chk.lean`).
* `detLineAdicEquiv_detLineSuccEquiv_eq` -> `Ideal.Filtration.detLineAdicEquiv_detLineSuccEquiv_eq hF₀ hG₀ hF hG hF' hG' hxy u`: same, with `F G x y` implicit and `hF.ge`, `hG.ge` in `hxy`.
* New: `ExteriorAlgebra.baseChangeEquiv_tmul_ιMulti` (simp; `LinearAlgebra/ExteriorAlgebra/BaseChange/IotaMulti.lean`), `Ideal.adicGradedMap_surjective`, `Ideal.ker_adicGradedMap hf` (kernel of the graded map of a surjective `f` is `I.adicSymbolSpan f.ker`) and its case `Ideal.ker_adicGradedMap_mkQ` (gr of `M ⧸ P` is gr of `M` modulo the symbols of `P`).

## N1a (files in the tree)
* `AlgebraicGeometry/Frobenius/Perfect/Points.lean` (`perfectPoints`, `perfectPointsMap`, `bijective_perfectPointsMap`),
  `.../Perfect/PointModule/{Basic,Sections,Pullback,FullyFaithful}.lean`. General helpers: `RingTheory/Perfect/PointModule/Hom.lean`,
  `AlgebraicGeometry/Modules/Sections/AffineGluing.lean`, `.../Modules/Pullback/OpenImmersion.lean`, `.../Sites/Big/Pullback.lean`.
* No quasi-coherence hypothesis anywhere (sections, full faithfulness): drop `[E.IsQuasicoherent]` when applying these with `@`.
* `pointModuleFunctor p Y`, `pointModuleValue`, `pointModuleFunctorPullbackIso` do not need `p` prime. The body of `pointModuleFunctor` is not
  exposed: compute with `pointModuleValue` and the lemmas `smul_pointModuleValue`/`pointModuleValue_smul`, `restrict_pointModuleValue`
  (via `Scheme.Modules.bigSectionsRestrictLE`), `restrict_pointModuleValue_pullbackSectionsLE`, `appAt_pointModuleFunctor_map`.
* `pointModuleValue E x` is now an additive equivalence `Γ(x^* E, ⊤) ≃+ value x` (applied as before; `.surjective`, `.injective` available).
* Explicit arguments: `E.eval_pointModuleSectionsEquiv_symm s x`, `g.appAt_pointModuleFunctorPullbackIso_hom E y a`,
  `g.appAt_pointModuleFunctorPullbackIso_hom_eval E y s`.
* `bijective_map_pointModuleFunctor E E'` -> `(pointModuleFunctorFullyFaithful p Y).map_bijective E E'`; `Full` and `Faithful` instances.
* `perfectPointsToOver` is private.
* New: `perfectSections p Y V : PerfAlg p` (the ring `Γ(Y, V)`), `exists_specMap_comp_fromSpec_eq` (a point landing in an affine open `V` factors through
  `hV.fromSpec`), `exists_specMap_eq_fromSpec`, instance `(Spec A.obj).IsPerfect p`.
* New: `existsUnique_pointModuleValue_pullbackSectionsLE_eq` (sections over an open `U` = compatible families at the points landing in `U`),
  `eq_of_forall_pointModuleValue_pullbackSectionsLE_eq`, `pointModuleFunctor_value_ext` (separatedness on an open cover of `Spec A`),
  `appAt_pointModuleFunctorPullbackIso_hom_pullbackSectionsLE`.
* To construct morphisms of point modules from their components: `PointModule.homMk`, `PointModule.isoMk`, `PointModule.hom_ext` (`appAt_homMk`,
  `appAt_isoMk_hom`, `appAt_isoMk_inv`).
* Elements `restrict f h a` have the type of a restriction of scalars, so `rw` on such goals can fail: chain equations with `.trans`/`congrArg`.
* **Namespaces (final names, after review)**: the names above live in `TauCeti`, except
  - `AlgebraicGeometry.Scheme.Modules`: `pointModuleValue`, `smul_pointModuleValue`, `pointModuleValue_smul`, `restrict_pointModuleValue`,
    `restrict_pointModuleValue_pullbackSectionsLE`, `pointModuleSectionsEquiv`, `eval_pointModuleSectionsEquiv_symm`,
    `pointModuleValue_pullbackSections_pointModuleSectionsEquiv`. Write `E.pointModuleValue x`, `E.pointModuleSectionsEquiv (p := p)`.
  - `AlgebraicGeometry.Scheme.Modules.Hom`: `appAt_pointModuleFunctor_map` (`φ.appAt_pointModuleFunctor_map x a`).
  - `AlgebraicGeometry.Scheme.Hom`: `appAt_pointModuleFunctorPullbackIso_hom`, `..._hom_pullbackSectionsLE`, `..._hom_eval`.
  - `AlgebraicGeometry.IsAffineOpen`: `exists_specMap_comp_fromSpec_eq` (`hV.exists_... x hx`), `exists_specMap_eq_fromSpec`
    (`hW.exists_specMap_eq_fromSpec`; the ring `A` is now implicit).
  - `isPerfect_Spec_obj` -> `TauCeti.PerfAlg.isPerfect_Spec`; `specMap_comp_app` is private (use `η.naturality_apply f x`).

## G1 (files in the tree)
* `TauCeti/AlgebraicGeometry/Grassmannian/Relative/Ample.lean`: `isRelativelyAmple_grassmannianDetClass E k` ->
  `AlgebraicGeometry.Scheme.Modules.isRelativelyAmple_det_grassmannianUniversalQuotient E k`. The definition `grassmannianDetClass` was dropped: write
  `LineBundleClass.mk (grassmannianUniversalQuotient E k).det` (its body), otherwise the same statement.
* New `isRelativelyVeryAmple_det_grassmannianUniversalQuotient E k`: relatively very ample for every quasi-coherent `E` (no finiteness).
* New instance `AlgebraicGeometry.Scheme.Modules.isFiniteType_exteriorPower` (`Modules/ExteriorPower/FiniteType.lean`): `⋀ⁿ M` is of finite type for every
  `M` of finite type (no quasi-coherence).
* New `TauCeti/Algebra/Category/ModuleCat/Sheaf/ExteriorPower/Mul/Epi.lean`: `ModuleCat.exteriorPower.mul_surjective`, `ModuleCat.exteriorPower.epi_mul`,
  `PresheafOfModulesOfCommRing.epi_exteriorPowerMul`, `SheafOfModules.epi_exteriorPowerMul` (exterior multiplication is an epimorphism).

## L1 (files in the tree)
* General part, for lattices `ProjectiveLattice B K V` and an element `π : B` (namespace `TauCeti.ProjectiveLattice`, files `Algebra/Module/ProjectiveLattice/{Modification,DemazureChain/Basic}.lean`):
  * `IsModification r Λ Λ'` -> `IsModification (p : 𝕎 A.obj) r Λ Λ'` (same fields); `IsDemazureChain μ c` -> `IsDemazureChain (p : 𝕎 A.obj) μ c` (abbreviation of `∀ i, IsModification ..`).
    For lattices written `(perfectWittLatticeFunctor p n).map f Λ` give the type: `(show WittLattice n B from ..)`, otherwise elaboration fails.
  * `IsModification.map f` -> `h.awayNatCastBaseChange _ (map_natCast _ p)`; the same for chains: `IsDemazureChain.awayNatCastBaseChange`.
  * `demazureChainEquiv μ h` -> `demazureChainEquiv (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A.obj)) μ h`, any lattices with `π` invertible in `K`, any finite index type of `μ`.
    `mk_mem_demazureChainEquiv_N_iff hπ h c i x` (simp); new `coe_mem_demazureChainEquiv_symm_apply_iff hπ h F i x` (simp).
  * New: `isModification_zero_iff` (rank 0 iff equal; simp), `IsDemazureChain.antitone`, `.eq_of_sup_le (hi : univ.sup μ ≤ i) : c i = c (univ.sup μ)`, `.apply_sup_le i : c (univ.sup μ) ≤ c i`.
  * New, for `modificationEquiv` of L2: `exists_isModification_toSubmodule_eq hπ hP h hrank`: a submodule `P` with `π Λ ⊆ P ⊆ Λ` and `Λ ⧸ P` projective of rank `r` over `B ⧸ (π)` is a
    lattice, and a modification of `Λ`. It rests on `TauCeti.Module.IsFPD.quotient_span_singleton_tensor` (`Algebra/Module/PseudoCoherent/RegularElement.lean`).
* `WG/Resolution/Basic.lean`: `demazureResolution p n μ` is an abbreviation (points are chains, use `c.val`, `c.property`). `demazureResolutionStep μ i` (listed in L2) is already here, with
  `demazureResolutionStep_app_apply` (simp), and `demazureResolutionEnd μ` is an abbreviation of `demazureResolutionStep μ (univ.sup μ)`. L2 must not define the step again.
* **After review**: `WG/Resolution/Filtration.lean` and `ProjectiveLattice/DemazureChain.lean` no longer exist. The general part is
  `ProjectiveLattice/DemazureChain/{Basic,BaseChange}.lean` (import `TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.BaseChange` for the next item).
* `DemazureChain/BaseChange.lean`, namespace `TauCeti.ProjectiveLattice` (was `TauCeti.AffineGrassmannian`), for any ring map `f : B →+* B'` and lattices in `B[1/n]^ι`:
  * `IsRelQuotientBaseChange f e` -> `IsRelQuotientBaseChange (WittVector.map f.hom.hom) e`; body not exposed: use `isRelQuotientBaseChange_iff`; `IsRelQuotientBaseChange.eq` is uniqueness of `e`.
  * `exists_isRelQuotientBaseChange halg h h₀ h₁` (`f` implicit); hypotheses written with `(perfectWittLatticeFunctor p n).map f` are accepted unchanged.
  * `map_baseChange_demazureChainEquiv_N hπ hπ' h h' he c c' hc i`: takes the two invertibility proofs of `demazureChainEquiv` (`_ _` when the goal is known); `halg` is not needed
    and was dropped; `μ`, `f`, `e` implicit.
* `demazureResolutionEnd_mem c` (`μ` implicit, namespace `TauCeti.AffineGrassmannian`) is now in `WG/Resolution/Basic.lean`.

## E1a (file in the tree)
* `WG/Resolution/Local.lean`: `exists_isVCover_and_isDemazureChain h`: `S` is now any `Set (Fin n → ℕ)` (for a `Finset` pass `(S := (S : Set _))`; the hypothesis and the
  index type `↥S` agree definitionally, checked in `paper/u/E1a/Check.lean`), and `hle : Λ ≤ Λ₀` is dropped (it follows from `h`). `IsDemazureChain μ c` is
  `IsDemazureChain (p : 𝕎 _) μ c` as in L1. For descent along the family (R0) take `S` finite.
* New, for `Λ₀` the standard lattice: `exists_isVCover_and_demazureResolutionEnd_eq (h : Λ ∈ Gr_S(A))`: a v-cover `A → ∏ μ : S, B μ` and points `c` of
  `demazureResolution p n μ` over `B μ` with `(demazureResolutionEnd μ).app _ c = map (f μ) Λ` (for D3, E2).
* New: `mem_wittTypeSubfunctor_iff_exists_demazureResolutionEnd_eq (hK : IsField K.obj)`: `Λ ∈ Gr_S(K)` iff `Λ` is the last lattice of a point of the resolution of some `μ ∈ S`.

## D2a (files in the tree)
* `RingTheory/WittVector/DeterminantLine/Canonical.lean`, namespace `TauCeti.WittVector` (not `TauCeti`): `IsCanonicalDetLineEquiv hI F G e` and all of section D2 except
  `existsUnique_isCanonicalDetLineEquiv` (D2b). Any `Q : Type*`, any finite index types of `μ`, `ν`.
* Algebra structures `W(A) → W(B)` are instances with a hypothesis `halg : algebraMap _ _ = WittVector.map f` (as in A3), not `letI`; with
  `let := (WittVector.map f).toAlgebra` pass `rfl`. The injectivity `hB : Injective (I.subtype.lTensor (𝕎 B))` is an explicit argument of the base change statements.
* Body of `IsCanonicalDetLineEquiv` not exposed: `isCanonicalDetLineEquiv_iff hI`, by `F.detLineBaseChangeAdicEquiv hK (1 ⊗ₜ x)`; this is
  `(F.baseChange (𝕎 K) hK).detLineAdicEquiv (F.detLineBaseChangeEquiv (𝕎 K) hK (1 ⊗ₜ x))` by `Ideal.DemazureFiltration.detLineAdicEquiv_detLineBaseChangeEquiv`
  (the form of Stmts83 is derived in `paper/u/D2a/lint.lean`).
* `isMaximal_map_span_natCast hI K` -> `isMaximal_map_of_eq_span_p hI K`; `injective_lTensor_of_eq_span hI hS` -> `lTensor_subtype_injective_of_eq_span_p hI S`
  (`[IsReduced S]` instead of perfect; get it from `isReduced_of_perfectRing_of_natCast_eq_zero`).
* `IsCanonicalDetLineEquiv.eq hA he he'` as stated. New: `.refl hI F`, `.symm`, `.trans` (compose in D2b with these).
* `IsCanonicalDetLineEquiv.baseChange he halg hB`: same isomorphism as in Stmts83, for any `B` with `hB` (no `PerfectRing`, no `p = 0`).
  General form `.of_forall_detLineBaseChangeEquiv halg hB hF' hG' he'`: any filtrations `F'`, `G'` of `Q' ≃ 𝕎 B ⊗ Q` for an ideal `J` with `hJ : J = span {p}` whose steps are
  the base changes; use it for `wittDetLineMap_restrict` (D3) and for quotients.
* `exists_isCanonicalDetLineEquiv_of_refines hI F G H h₀ hh hF hG` (CHANGED in the repair round): no indexing functions `s`, `t`. Hypotheses `h₀ : H.N 0 = ⊤`, `hh : H.N h = ⊥`,
  `hF : ∀ i < h, ∃ j, H.N i = F.N j`, `hG : ∀ i < h, ∃ j, H.N i = G.N j`. From the Stmts83 form: `hF := fun i hi ↦ ⟨s i, hF i hi.le⟩`; no monotonicity is needed.
  `[H.HasFiniteProjectiveGradedPieces]` dropped (it follows).
* `exists_isCanonicalDetLineEquiv_of_isVCover hA hI F G hf halg hinj h`: `hB : p = 0` dropped, `hinj` new (see above), `[∀ k, PerfectRing (B k) p]` dropped (repair round): any rings `B k`.
* Generic part: `Filtration/DeterminantLine/Adic/Algebra.lean`: `Ideal.Filtration.detLineBaseChangeAdicEquiv hI h₀ hh : (A' ⧸ I A') ⊗ F.detLine h ≃ AdicDet (A' ⊗ M)` for every filtration with
  finite projective graded pieces and every `A'` with `I A'` maximal, its values under refinement, change of rings (`exists_adicDet_semilinearMap`), isomorphisms
  (`Ideal.Filtration.detLineAdicEquiv_detLineBaseChangeEquiv`). `Filtration/BaseChange/Defs.lean`: `Ideal.Filtration.baseChange F A'` (simp `baseChange_N`),
  `hasFiniteProjectiveGradedPieces_baseChange`, `HasFiniteProjectiveGradedPieces.lTensor_subtype_N_injective`.
* `exists_adicDet_semilinearMap`: the bounds `G.N 0 = ⊤`, `G.N h = ⊥` are no longer hypotheses.
* `RingTheory/Flat/Reduced/PerfectField.lean`: `Module.Flat.eq_of_forall_perfectField_one_tmul_eq` (perfect fields detect elements of flat modules over reduced rings).
* `RingTheory/RingHom/VCover/PerfectRefinement.lean`: `RingHom.IsVCover.exists_perfectRing_isPRadical p hf hB` (a finite v-covering family is refined by perfect rings `C k`,
  `B k → C k` `p`-radical).
* `RingTheory/RingHom/VCover/PerfectField.lean`:
  `RingHom.IsVCover.existsUnique_forall_tmul_one_eq_of_perfectField` (v-descent of elements for reduced `B k`, compatibility checked at perfect fields),
  `RingHom.exists_perfectField_comp_eq p hf φ` (`hf`: surjective on spectra, from `IsVCover.comap_surjective`; `A → K` extends to some `B k → L` after `K → L`).
* Lean quirk: in a `variable` command write `WittVector p A`; a local notation `𝕎 A` there silently becomes `sorry`.

## N1b (files in the tree)
* `AlgebraicGeometry/Frobenius/Perfect/PointModule/Gluing.lean`: `TauCeti.exists_pointModuleFunctor_iso M hM`, as stated.
* `.../PointModule/VectorBundle.lean`: `TauCeti.isVectorBundle_pointModuleFunctor E hE`, as stated (`p` need not be prime), and new
  `isCartesian_pointModuleFunctor E` for every quasi-coherent `E`. Neither needs `Y` perfect.
* Same `Gluing.lean`, new: `TauCeti.exists_isQuasicoherent_pointModuleFunctor_iso hM`: every Cartesian module on `perfectPoints p Y` is the module of points of a
  quasi-coherent sheaf.
* `.../PointModule/AffineOpens.lean` (revised, no flatness anywhere): `perfectSectionsMap p (h : V ≤ U)` (restriction of sections as a map of perfect rings),
  `map_perfectSectionsMap_fromSpec`, `PointModule.IsCartesian.exists_isQuasicoherent_linearEquiv hM` (quasi-coherent `E` with `Γ(E, V)` = value of `M` at `V`),
  `IsCartesian.isDescentFamily_of_iSup_eq_top` (elements descend along affine open covers of `Spec B`), `IsCartesian.existsUnique_hom_of_affineOpens hθ hN hM` and
  `IsCartesian.hom_ext_of_affineOpens hN hM h` (morphisms of Cartesian modules are compatible families of linear maps between the values at the affine opens).
  `isVCovering_fromSpec` is REMOVED (its only use was the old proof, which needed flat values).
* `RingTheory/Perfect/PointModule/HomGluing.lean` (any functor `F`; revised): `PointModule.IsDescentFamily M y f` (elements of `M` descend along `f k : B ⟶ C k`,
  universally), `IsCartesian.existsUnique_hom_of_isDescentFamily hN hx θ hθ` (gluing of morphisms, `M` arbitrary, compatibility over all perfect rings),
  `IsCartesian.isDescentFamily_of_isVCover hM y f hf` (`M` flat). For flat `M` as before: `PointModule.IsVCovering x` (`isVCovering_iff`),
  `IsCartesian.hom_ext_of_isVCovering hN hx hM h`, `IsCartesian.existsUnique_hom_of_isVCovering hN hx hM θ hθ` (compatibility checked over perfect fields only; useful for
  R2). Also `IsCartesian.existsUnique_linearMap` (universal property of the transition maps), `IsCartesian.existsUnique_linearMap_restrict`,
  `IsCartesian.exists_linearMap_restrict_comp`, `restrict_restrict_of_comp_eq`, `restrict_restrict_eq_of_comp_eq`.
* `AlgebraicGeometry/Modules/Quasicoherent/AffineOpens.lean`: `Scheme.Modules.exists_isQuasicoherent_restrictAffineOpens_iso N hN`: a presheaf of modules on the affine
  opens whose restrictions to basic opens are localizations is the restriction of a quasi-coherent sheaf (any scheme).

## L2 (files in the tree)
* `WG/Reduction.lean` (not `WG/Resolution/`: the reduction lives on `Gr`) and `WG/Resolution/Graded.lean`. Names as in Stmts83 unless listed here.
* `restrict_latticeReductionMk f h x`: now for any `h : map f Λ = Λ'` (use `rfl` for the old form); simp. `latticeReductionMk_eq_zero_iff` is simp.
* `modificationEquiv r Λ` with `IsModification (p : 𝕎 A.obj) r Λ Λ'`; `latticeReductionMk_mem_modificationEquiv_iff Λ' x` (`r`, `Λ` implicit; simp);
  new `coe_mem_modificationEquiv_symm_apply_iff N x` (simp).
* `toSubmodule_modificationEquiv_map f r Λ Λ'` -> `toSubmodule_modificationEquiv_eq_span f h Λ' M' h'` for any `h : map f Λ = M`, `h' : map f Λ' = M'`
  (old form: `toSubmodule_modificationEquiv_eq_span f rfl Λ' _ rfl`; checked in `paper/u/L2/Check.lean`).
* `demazureGradedMk μ i` -> `demazureGradedMk p μ i`. `demazureGradedMk_app_surjective_and_ker` is split: `appAt_demazureGradedMk_surjective i c`, and the kernel is stated for the
  new projection from the lattice, `demazureGradedLatticeMk i c : (c.val i).toSubmodule →ₛₗ[constantCoeff] (demazureGraded p μ i).value c`, with
  `demazureGradedLatticeMk_surjective`, `demazureGradedLatticeMk_eq_zero_iff i c x : .. = 0 ↔ x ∈ c.val (i + 1)`, `restrict_demazureGradedLatticeMk i f h x` (coordinatewise map).
  Reason: `(demazureResolutionStep μ i).app A c` is equal to `c.val i`, but not by definition outside `Resolution/Basic.lean`. The two are related by
  `appAt_demazureGradedMk_latticeReductionMk i c x`, for every `x` in the lattice `(demazureResolutionStep μ i).app A c` (CHANGED in the repair round: no `hx`, the
  right side is `demazureGradedLatticeMk i c ⟨x, _⟩`). For sections of the graded pieces (G4) use the class of `p ^ i e_j` under `demazureGradedLatticeMk i c`.
* `demazureGraded`, `demazureGradedDet` (abbreviation), `isVectorBundle_demazureGraded μ i` as stated. `nonempty_wittDemazureFunctor_equiv` (optional) was not done.
* General helpers: `Algebra/Module/ProjectiveLattice/Rank.lean` (`Λ.rankAtStalk_toSubmodule S q`: a lattice in a free `V` has rank `finrank K V` at every prime);
  `Algebra/Module/ProjectiveLattice/Reduction.lean` (`ProjectiveLattice.modificationEquiv hC hπC hπ r Λ` for any model `C` of `B ⧸ (π)`, `isModification_iff_of_surjective`);
  `Algebra/Category/ModuleCat/Presheaf/Quotient.lean` (`PresheafOfModules.Submodule.quotient`, `.mkQ`, and since the repair round `.ι_mkQ`,
  `.desc φ hφ`, `.mkQ_desc`, `.desc_app_mkQ_app`, `Epi N.mkQ`);
  `RingTheory/Perfect/PointModule/Quotient.lean` (`PointModule.mkSubmodule`, `IsCartesian.isVectorBundle_of_surjective hM φ hφ N hN`: quotients which are vector
  bundles; CHANGED in the repair round: no spanning hypothesis `hker`; `IsCartesian.of_surjective` was deleted, it had no use).

## N1c (files in the tree)
* `.../Perfect/PointModule/Tensor/{Basic,Pow}.lean` (not `Tensor.lean`, `TensorPow.lean`) and `.../PointModule/ExteriorPower.lean`. All statements of Stmts83 are derived in
  `paper/u/N1c/Check.lean`. `[Fact p.Prime]` was dropped everywhere except in `.._hom_eval`.
* `pointModuleTensorIso p E E'`, `pointModuleTensorPowIso p E m` and their naturality as stated. `pointModuleTensorPowIso_pullback E g m`: `E` comes first, before `g`.
  The naturality, pullback and `tensorPowMulIso` lemmas have `_assoc` forms.
* `appAt_pointModuleTensorPowIso_hom E m x a` -> `E.appAt_pointModuleTensorPowIso_hom m x a` (simp), `appAt_pointModuleTensorPowIso_hom_eval E m s x` ->
  `E.appAt_pointModuleTensorPowIso_hom_eval m x s` (namespace `AlgebraicGeometry.Scheme.Modules`).
* `nonempty_pointModuleFunctor_exteriorPower_iso E r` -> data `pointModuleExteriorPowerIso p E r` (use `⟨_⟩`), with values on wedges `E.appAt_pointModuleExteriorPowerIso_hom r x a`.
* New: `pointModuleFunctor p Y` is lax monoidal (`pointModuleFunctorLaxMonoidal`; values `appAt_pointModuleFunctor_ε`, `E.appAt_pointModuleFunctor_μ_tmul E' x a b`), its unit map is an
  isomorphism, its tensor maps are for quasi-coherent modules; the isomorphisms are the inverses (`pointModuleTensorIso_inv`, `pointModuleTensorPowIso_inv`);
  `E.appAt_pointModuleTensorIso_hom E' x a b`; the pullback isomorphism is monoidal (`isMonoidal_pointModuleFunctorPullbackIso_hom`).
* General helpers: `CategoryTheory/Monoidal/TensorPow/LaxMonoidalFunctor.lean` (`F.tensorPowComparison X n : (F X)^n ⟶ F (X^n)` for lax monoidal `F`; naturality, composites, monoidal
  transformations, sums and products of exponents); `RingTheory/Perfect/PointModule/Elementwise.lean` (`PointModule.appAt_comp`, `isIso_iff_bijective_appAt`, `tensor_hom_ext`,
  `tensor_tensor_hom_ext`, `appAt_whiskerLeft_tmul`, `appAt_whiskerRight_tmul`, `appAt_tensorHom_tmul`, `appAt_associator_hom_tmul`); `Sites/Big/{Tensor,ExteriorPower}.lean` (products and
  wedges of sections commute with `bigSectionsRestrictLE`).

## D2b (files in the tree)
* `RingTheory/WittVector/DeterminantLine/Existence.lean`: `TauCeti.WittVector.existsUnique_isCanonicalDetLineEquiv hA hI F G`, statement as in Stmts83
  (namespace `TauCeti.WittVector`; any `Q : Type*`, any finite index types of `μ`, `ν`). The file re-exports `...DeterminantLine.Canonical`.
* The proof does not use quotients by the bottom line (`Filtration.quotient`, `detLineSuccEquiv` of D1b are not needed here).
* New: `RingTheory/Filtration/Demazure/CompleteFlag.lean`: complete flags are `I.DemazureFiltration (fun _ : Unit ↦ d) M`, `I` maximal:
  `Ideal.DemazureFiltration.isCovByChain`, `.exists_of_isCovByChain`, `.exists_completeFlag_forall_N_eq` (refinement; step `i` of `F` is step
  `∑ j, min i (μ j)` of the flag), `.reflTransGen_completeFlag` (families of flags are connected by changes of one step `j`, the same for all members).
* New: `Order/ModularLattice/CovByChain.lean`: `TauCeti.IsCovByChain f n a b` (saturated chains), `.reflTransGen` (semimodular lattices). Also
  `CovBy.covBy_sup_of_ne : a ⋖ b → a ⋖ c → b ≠ c → b ⋖ b ⊔ c` (weakly upper modular lattices).

## G4 (files in the tree)
* `WG/Resolution/PluckerSections.lean`: `HasExactType μ Λ` as stated (unfold with `hasExactType_iff`; `HasExactType.le_standard`), for lattices over any perfect ring.
* `exists_section_demazureGradedDet μ hK c hc` -> `exists_section_demazureGradedDet hK c hc` (`μ` implicit). `eq_of_hasExactType μ hK h hc` -> `eq_of_hasExactType h hc`
  (`μ` implicit, `hK : IsField` dropped: true over any perfect ring).
* New there: `pow_smul_mem_of_mem_standard i c hx`, `demazureGradedSection p μ i j` (section of `demazureGraded p μ i` given by `p ^ i e_j`), `eval_demazureGradedSection` (simp),
  `hasExactType_iff_forall_span_eq_top c` (exact type iff the `p ^ i e_j` generate all graded pieces, for `[IsLocalRing A.obj]`; no `hK` since the repair round).
* New general files: `RingTheory/Perfect/PointModule/ExteriorPower.lean` (`PointModule.sectionWedge s`, `eval_sectionWedge`, simp);
  `LinearAlgebra/ExteriorPower/Spanning.lean` (`exteriorPower.exists_ιMulti_comp_ne_zero_iff hV v`: some n-fold wedge of `v` is nonzero iff `v` spans);
  `Algebra/Module/ProjectiveLattice/DemazureChain/ExactType.lean` (`IsDemazureChain.pow_smul_mem`, `.eq_of_nonempty_linearEquiv`, `.nonempty_linearEquiv_iff hc`: for `[IsLocalRing B]`
  and any `π`; the discrete valuation ring and `Irreducible π` hypotheses were dropped in the repair round);
  `RingTheory/Filtration/Demazure/Principal.lean` (`Ideal.DemazureFiltration.N_eq_span_singleton_pow_smul_top`: over any ring, a Demazure filtration of `∏ j, A ⧸ (π) ^ μ j` is adic;
  `.nonempty_linearEquiv_of_forall_N_eq F hF`: the converse over a local ring).

## E1b (files in the tree)
* `WG/Resolution/NaturalFunction.lean`: `natural_function_on_chains_eq hK μ Λ₀ Λ s hs φ c c' h₀ hc h₁ h₀' hc' h₁'` ->
  `TauCeti.AffineGrassmannian.apply_eq_of_isDemazureChain hs φ h₀ hc h₁ h₀' hc' h₁'`. More general: `hK` is dropped, and `Λ₀`, `Λ` are lattices over any `A : PerfAlg p`.
  `μ`, `Λ₀`, `Λ`, `s`, `c`, `c'` are implicit; `IsDemazureChain μ c` is `IsDemazureChain (p : 𝕎 T.obj) μ c`. The old statement is derived in `paper/u/E1b/Check.lean`.
* `WG/Resolution/FirstStep.lean`: `apply_eq_of_exists_isDemazureChain_sub_one hs φ h₀ h h' hc hc'`: a natural function on the possible second lattices of chains of type `μ` from
  `Λ₀` to `Λ` is constant (the pencil step of the proof).
* General helpers: `RingTheory/Grassmannian/Pencil.lean` (`Module.Grassmannian.apply_baseChange_eq_of_le_finrank_inf`: natural functions on the points over perfect rings of an incidence
  locus are constant); `RingTheory/Filtration/Demazure/FirstStep.lean` (`Ideal.DemazureFiltration.le_comap_and_nonempty_sub_one_iff`: A4 with dimensions of subspaces of the reduction);
  `Algebra/Module/ProjectiveLattice/DemazureChain/Cons.lean` (`isDemazureChain_casesOn_iff`: the sequence `Λ, c 0, c 1, …` is a chain of type `μ` iff `c 0` is a modification of `Λ` and `c`
  has type `μ - 1`; `IsDemazureChain.tail`, `IsDemazureChain.apply_sup_sub_one_add_one`: chain and tail have the same last lattice);
  `RingTheory/Length/BaseChange.lean` (`IsLocalRing.length_baseChange_quotient_pow_smul_top`; for `(I • N).baseChange S` use main's `Submodule.baseChange_smul`, `Submodule.baseChange_pow_smul_top`);
  `RingTheory/Length/Semilinear.lean` (`LinearMap.length_quotient_comap_ker`, `LinearMap.length_map_eq_length_quotient_add`, `LinearMap.length_comap_quotient_comap`);
  `RingTheory/Perfect/PointModule/BaseChange.lean` (`PointModule.IsCartesian.baseChangeEquiv : B ⊗[A] M_x ≃ₗ[B] M_y`, `baseChangeEquiv_tmul`, `restrict_baseChangeEquiv`: naturality in `B`);
  `LinearAlgebra/Span/Exchange.lean` (`Submodule.mem_sup_span_singleton_exchange`), `LinearAlgebra/Dimension/Quotient.lean` (`Submodule.finrank_quotient_lt_finrank_quotient_of_lt`).

## G2 (files in the tree)
* `AlgebraicGeometry/Grassmannian/Perfect/Projective.lean`: `exists_projective_model_of_quotients` ->
  `TauCeti.PointModule.IsUniversalQuotient.exists_isProjectiveOver_iso_perfectPoints R hq hM e`, with
  * `hq : PointModule.IsUniversalQuotient q r` for the old `hN`, `hq`, `huniv`: `⟨hN, hq _, huniv _⟩` (fields `isVectorBundle`, `surjective`, `existsUnique`, stated as in Stmts83);
  * any base ring `R` (take `R := Fp.{u} p`); `X`, `hX`, `π`, `N`, `q` implicit;
  * a stronger end: `X'`, `e'`, `g`, `P` do not depend on `a`: `∀ a, a.IsAmple → ∃ j, 0 < j ∧ (pullback g a ^ j * mk P).IsAmple`.
  The old statement is derived in `paper/u/G2/Check.lean`.
* `RingTheory/Perfect/PointModule/UniversalQuotient.lean`: `PointModule.IsUniversalQuotient`; `IsUniversalQuotient.exists_iso h h' hM' e α` (two universal quotients over isomorphic
  data are isomorphic, with `N ≅ N'`); `PointModule.IsCartesian.ker_appAt_eq_span_image hM hQ φ f h hφ`.
* `RingTheory/Perfect/PointModule/PullbackExteriorPower.lean`: `PointModule.pullbackExteriorPowerIso η M n : η^* ⋀ⁿ M ≅ ⋀ⁿ η^* M`, identity on wedges
  (`appAt_pullbackExteriorPowerIso_hom_mk`, `_inv_mk`, simp). Use it in G3 and D3 for the graded determinants.
* `AlgebraicGeometry/Grassmannian/Perfect/Functor.lean`: `pointModuleGrassmannianQuotientπ p E k` and `isUniversalQuotient_pointModuleGrassmannianQuotientπ p E k` (any scheme `X`, `E` quasi-coherent):
  the points of `G(k, E)` on perfect rings are the rank `k` quotients of the module of points.
  Values: `AlgebraicGeometry.Scheme.Modules.appAt_pointModuleGrassmannianQuotientπ`, i.e. `E.appAt_pointModuleGrassmannianQuotientπ y a`.
* `AlgebraicGeometry/Grassmannian/Relative/AffinePoints.lean`: `g.existsUnique_ker_appₗ_grassmannianClassifiedQuotientπ_eq E P`: morphisms `T ⟶ G(k, E)` over `g`, `T` affine, are the
  points of the Grassmannian of `Γ(g^* E, ⊤)`.
* `AlgebraicGeometry/Frobenius/Perfection/Points.lean`: instances `isIso_perfectPointsMap_fromPerfection`, `isIso_perfectPointsMap_fromPerfectionStage` (`X^perf` and `X` have the same points
  on perfect rings), `perfectPointsMap_comp`.

## P7c (DRAFT in paper/u/P7c/draft, not in the tree; no statement of Stmts83 changes)
* `exists_finite_family_separating` is proved as stated (`Majorizes` for `TypeLE`), with stubs for D3, P5, G3, P7a, P7b. It uses G3 directly: only `X`, `hX`, `e`.
* Reusable, complete and without stubs: `PointModule.tensorSection s t : (M ⊗ N).sections` with `eval_tensorSection` (product of sections, e.g. `v ^ j * b` in P7a, step (V));
  `PointModule.eval_tmul_eval_comm_of_tensorPow_iso` (separated in one degree implies separated in every positive multiple, no generation needed; covers the "common degree" steps of P7b);
  `hasNoetherianCover_prod_wittTypeSubfunctor hS`. Whoever needs one of these earlier may put the draft file into the tree at the place named in paper/u/P7c/NOTES.md.

## P5 (DRAFT, not in the tree: `paper/u/P5/src/P5x/`; planned places in `paper/u/P5/NOTES.md`)
* `existsUnique_section_insert hS μ m s t hst` -> `existsUnique_section_insert s t hst` (`μ`, `m`, `S` implicit): `hS : S.Finite` is not needed; `hst` is asked over perfect fields only,
  `∀ K (_ : IsField K.obj) c Λ h, ..` (from the old form: `fun K _ ↦ hst K`). Same conclusion. Checked in `paper/u/P5/src/P5x/Check.lean`, with the consequence
  `eval w Λ = eval t ⟨Λ.val, hΛ⟩` for `Λ` in `Gr_S` that (E) of P7a uses.
* REQUEST to D3: export `demazureResolutionToEffective_ι μ : demazureResolutionToEffective μ ≫ Subfunctor.ι _ = demazureResolutionEnd μ` (`Subfunctor.lift_ι _ _`); keep `wittTypeι` and `schubertDetPow`
  as abbreviations (`wittTypeι` a `Subfunctor.homOfLe`).
* New, independent of D3: `existsUnique_section_wittTypeSubfunctor_insert` (the same for any Cartesian module with flat values on any functor of lattices), `restrict_eval_eq_restrict_eval_of_demazureResolution`
  (sections over the resolution are constant on its fibres), `PointModule.IsCartesian.existsUnique_section_of_isVCovering` (gluing of sections, `RingTheory/Perfect/PointModule/SectionGluing.lean`),
  `PointModule.IsCartesian.exists_natural_dual` (`.../PointModule/Dual.lean`).

## P8a (draft finished in paper/u/P8a, not yet in the tree; needs only R0, N1a, N1b, so it can be committed before D3)
* `exists_hom_perfectPoints_projectiveSpace` -> `TauCeti.PointModule.IsVectorBundle.exists_hom_perfectPoints_proj_isAmple hM s hs`, for any functor `F`, line bundle `M` on `F`
  and sections `s : I → M.sections`, `[Finite I]`, `I : Type u`; file `AlgebraicGeometry/Frobenius/Perfect/PointModule/ProjectiveSpace.lean`, not `WG/Projective/Map.lean`.
  For `Gr_S`: `hM := (isVectorBundle_wittDetLine.tensorPow_of_rank_one m).pullback _`, `I := ULift (Fin N)`, sections `fun i ↦ s i.down`
  (the form of Stmts83 is derived in `paper/u/P8a/src/P8a/Check.lean`). The criterion for `Φ x = Φ x'` now holds over every `A : PerfAlg p`, not only over fields.
* New, over any base ring `R`: `IsVectorBundle.existsUnique_hom_perfectPoints_proj` (universal property: unique `Φ` with `Φ^* O(1) ≅ M`, coordinates to `s i`),
  `PointModule.app_eq_app_iff_tmul_eval_eq`, `pointModuleCoordinate R p i`.
* New helpers: `PointModule.IsCartesian.span_range_eq_top_of_forall_isField` (Nakayama at perfect fields), `PointModule.IsVectorBundle.invertible`,
  `PointModule.IsVectorBundle.span_range_eval_eq_top` (`RingTheory/Perfect/PointModule/Span.lean`); `Module.Invertible.exists_linearEquiv_apply_eq_iff_tmul_eq`
  (`RingTheory/PicardGroup/Proportional.lean`); `existsUnique_specHom_proj_of_span_eq_top` (`LineBundle/ProjectiveMap/AffinePoints.lean`).

## P6b (file in the tree)
File `TauCeti/AlgebraicGeometry/Frobenius/Perfect/PointModule/Ample.lean` (not `LineBundle/Perfection/Separation.lean`: no perfection occurs). `Y` is any scheme.
* `exists_section_ne_zero_of_isAmple hL hK x` -> `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.exists_pointModule_eval_ne_zero`, for values in any `A : PerfAlg p` with `[Nontrivial A.obj]`
  instead of `hK`: use `have := hK.nontrivial; hL.exists_pointModule_eval_ne_zero x`.
* `exists_sections_separating_of_isAmple hL hK hxy` -> `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.exists_pointModule_eval_tmul_ne`: the call is `hL.exists_pointModule_eval_tmul_ne hxy`.
  `hK` is dropped: the statement holds for points with values in any `A : PerfAlg p` (with `[Fact p.Prime]`).
  Points are written `x : Spec K.obj ⟶ Y`; elements of `(perfectPoints p Y).obj K` can be passed as they are (`u/P6b/Check.lean`).

## P8b (draft finished in paper/u/P8b, not in the tree)
* `HasAmpleModel.insert hS hmod hμ hμS` as in Stmts83 (`Majorizes` for `TypeLE`). It uses `hasAmpleModel_iff` (in the draft of P7a; P7a must export it).
* Three general files, complete, using only committed inputs, which can go in now: `AlgebraicGeometry/Frobenius/Perfect/VCover.lean` (`AlgebraicGeometry.isVSurjective_specMap_iff_isVCover_pi`: finite families of
  spectra, also for R2; `IsVSurjective.hom_ext_of_isReduced`; `IsVSurjective.exists_isVCover_comp_eq`: points over perfect rings lift along v-surjective families after a finite v-cover by perfect rings),
  `AlgebraicGeometry/Frobenius/Perfect/ClosedImage.lean` (`TauCeti.exists_iso_perfectPoints_of_universallyClosed`), `.../Perfect/PointModule/Representability.lean`
  (`PointModule.IsVectorBundle.exists_isAmple_pullback_iso`, `PointModule.IsVectorBundle.exists_isProjectiveOver_iso_perfectPoints`: when a functor with a line bundle is the perfection of a projective scheme).
* New `exists_isProjectiveOver_cover_wittTypeSubfunctor p S` (draft `paper/u/P8b/src/P8b/Cover.lean`, place `WG/Resolution/Cover.lean`, needs only G3): `Gr_S` is covered at field points by perfections of projective schemes.
  P7c should use it in `hasNoetherianCover_prod_wittTypeSubfunctor`, which repeats the construction.
* New `existsUnique_wittTypeSubfunctor_map_eq_of_isVCover f hf Λ h`: W3 for the points of `Gr_S` (now in the draft Step.lean; W3 may take it into its file).

## G3 (files in the tree)
* `WG/Resolution/Projective.lean`: `exists_projective_model_demazureResolution p μ` -> `exists_isProjectiveOver_iso_demazureResolution p μ`, statement exactly as in Stmts83
  (checked in `paper/u/G3/TreeCheck.lean`).
* `WG/Resolution/Truncation.lean`: `demazureResolutionTruncation μ k : T_μ ⟶ T_{fun j ↦ min (μ j) k}` (`demazureResolutionTruncation_app_apply_coe`, simp: `i`-th lattice is `c.val (min i k)`),
  `nonempty_pullback_demazureGraded_iso μ (hi : i < k)`, `nonempty_pullback_demazureGradedDet_iso μ (hi : i < k)`,
  `exists_isUniversalQuotient_demazureGraded μ k (hμ : univ.sup μ ≤ k + 1)`.
* `Algebra/Module/ProjectiveLattice/DemazureChain/Snoc.lean`: `IsDemazureChain.truncate`, `IsDemazureChain.snoc`.
* `Algebra/Module/LinearMap/Semilinear/Surjective.lean`: `LinearMap.exists_apply_apply_eq_of_ker_le`, `LinearMap.exists_linearEquiv_apply_eq_of_ker_eq` (semilinear over a surjective ring map).
