/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module



public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RealizationPushforward
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FiberwiseRealizations
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyColimit
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CoCartesianArrows
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.EquivalentEdges
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Arrow
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.ColimitEdges

/-!
# CoCartesian edges and realizations

Let `T : X ⟶ X'` be a map between coCartesian fibrations over a map `S ⟶ S'`, which preserves
geometric realizations in the fibres. If the image of a coCartesian edge starting at each term of a
simplicial object is coCartesian, then so is the image of a coCartesian edge starting at its
colimit.

## Main results

* `SSet.IsColimitCocone.isCoCartesian_of_forall`: a colimit of coCartesian edges is coCartesian.
* `SSet.HasFiberwiseRealizations.isCoCartesian_map_of_isColimitCocone`: the criterion for the
  preservation of coCartesian edges.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.3.1.9.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial Opposite

namespace SSet

variable {K X S : SSet.{u}}

/-- **Colimits of coCartesian edges.** Let `m` be a cocone of arrows of `X`, whose sources and
targets form colimit cocones in `X` and in `S`. If the arrows of the diagram are coCartesian, then
the arrow at the cone point is coCartesian. -/
theorem IsColimitCocone.isCoCartesian_of_forall [S.Quasicategory] {p : X ⟶ S} [InnerFibration p]
    {m : join K Δ[0] ⟶ (ihom Δ[1]).obj X} (hm : ∀ s, IsColimitCocone (m ≫ evalAt s X))
    (hmp : ∀ s, IsColimitCocone (m ≫ evalAt s X ≫ p))
    (h : ∀ k : K _⦋0⦌,
      (Edge.mk' (yonedaEquiv (ihomObj₀Equiv _ _ (m.app _ ((join.inl _ _).app _ k))))).IsCoCartesian
        p) :
    (Edge.mk' (yonedaEquiv (ihomObj₀Equiv _ _ (yonedaEquiv (join.inr _ _ ≫ m))))).IsCoCartesian
      p := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  have hr : IsColimitCocone (m ≫ arrowRestriction p) :=
    .of_isPullback (IsPullback.of_hasPullback _ _)
      (by rw [Category.assoc, arrowRestriction_fst]; exact hm _)
      (isColimitCocone_of_forall_evalAt _ fun s ↦ by
        rw [Category.assoc, Category.assoc, arrowRestriction_snd_assoc, ihom_map_evalAt]
        exact hmp s)
      (by rw [Category.assoc, arrowRestriction_fst_assoc]; exact hmp _)
  exact (isInitialVertexOver_arrowRestriction_iff _).1
    ((isColimitCocone_of_forall_evalAt _ hm).isInitialVertexOver (p := arrowRestriction p) hr
      fun k ↦ (isInitialVertexOver_arrowRestriction_iff _).2 (h k))

/-- The edge of a point of the quasicategory of coCartesian arrows. -/
private lemma exists_edge_coCartesianArrows (p : X ⟶ S) {s t : S _⦋0⦌} (e : Edge s t)
    (A : (coCartesianArrows p e : SSet) _⦋0⦌) :
    ∃ (y : X _⦋0⦌) (a : Edge ((coCartesianArrows.source p e).app _ A).val y),
      a.IsCoCartesian p ∧ p.app _ a.edge = e.edge ∧ ∀ {Y : SSet.{u}} (T : X ⟶ Y),
        (Edge.mk' (yonedaEquiv (ihomObj₀Equiv _ _
          ((coCartesianArrows.toArrow p e T).app _ A)))).edge = T.app _ a.edge := by
  let α : Δ[1] ⟶ X := CartesianMonoidalCategory.lift (𝟙 _) (const A) ≫
    coCartesianLifts.universal p (yonedaEquiv.symm e.edge)
  let e₀₁ : Edge (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (yonedaEquiv (𝟙 Δ[1])) (by ext a; fin_cases a; rfl) (by ext a; fin_cases a; rfl)
  have hα : (e₀₁.map α).edge = yonedaEquiv α := by
    rw [Edge.map_edge]
    exact (yonedaEquiv_comp _ _).symm.trans (by rw [Category.id_comp])
  refine ⟨_, (e₀₁.map α).ofEq (coCartesianArrows.source_app_coe p e A).symm rfl,
    (coCartesianLifts.isCoCartesian_universal A e₀₁).of_edge_eq (Edge.ofEq_edge _ _ _).symm, ?_,
    fun T ↦ ?_⟩
  · refine (congrArg _ ((Edge.ofEq_edge (e₀₁.map α) _ _).trans hα)).trans ?_
    rw [← yonedaEquiv_comp, Category.assoc, coCartesianLifts.universal_comp,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp, Equiv.apply_symm_apply]
  · refine .trans ?_ (congrArg _ ((Edge.ofEq_edge (e₀₁.map α) _ _).trans hα)).symm
    rw [Edge.mk'_edge, coCartesianArrows.toArrow_app, Equiv.apply_symm_apply, yonedaEquiv_comp]

/-- **Preservation of coCartesian edges, by realizations.** Let `T : X ⟶ X'` be a map over
`b : S ⟶ S'` which preserves realizations in the fibres, and `φ` a realization in a fibre of
`p : X ⟶ S`. If `T` preserves the coCartesian edges which start at the terms of `φ`, then it
preserves the coCartesian edges which start at its colimit. -/
theorem HasFiberwiseRealizations.isCoCartesian_map_of_isColimitCocone {X' S' : SSet.{u}}
    [S.Quasicategory] [S'.Quasicategory] {p : X ⟶ S} {p' : X' ⟶ S'} [CoCartesianFibration p]
    [InnerFibration p'] (hp : HasFiberwiseRealizations p) {T : X ⟶ X'} {b : S ⟶ S'}
    (hT : T ≫ p' = p ≫ b)
    (hr : ∀ (s : S _⦋0⦌) (φ : join simplicialShape.{u} Δ[0] ⟶ X), φ ≫ p = const s →
      IsColimitCocone φ → IsColimitCocone (φ ≫ T))
    {φ : join simplicialShape.{u} Δ[0] ⟶ X} (hφ : IsColimitCocone φ) {s : S _⦋0⦌}
    (hφp : φ ≫ p = const s)
    (h : ∀ (k : simplicialShape.{u} _⦋0⦌) ⦃y : X _⦋0⦌⦄
      (f : Edge (φ.app _ ((join.inl _ _).app _ k)) y),
      f.IsCoCartesian p → (f.map T).IsCoCartesian p')
    {y : X _⦋0⦌} (f : Edge (yonedaEquiv (join.inr _ _ ≫ φ)) y) (hf : f.IsCoCartesian p) :
    (f.map T).IsCoCartesian p' := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  have : X'.Quasicategory := quasicategory_of_innerFibration p'
  have hx : p.app _ (yonedaEquiv (join.inr _ _ ≫ φ)) = s := by
    rw [← yonedaEquiv_comp, Category.assoc, hφp, comp_const, yonedaEquiv_const]
  let e : Edge s (p.app _ y) := (f.map p).ofEq hx rfl
  have hee : e.edge = p.app _ f.edge := Edge.ofEq_edge (f.map p) hx rfl
  let φ₀ := fiber.lift φ p s hφp
  have hφ₀ : φ₀ ≫ (fiber p s).ι = φ := fiber.lift_ι _ _ _ _
  have sq : CommSq (Limits.initial.to _) (Limits.initial.to _) (coCartesianArrows.source p e) φ₀ :=
    ⟨Limits.initialIsInitial.hom_ext _ _⟩
  have hsr := coCartesianArrows.rlp_source p e
  have := hsr _ (MorphismProperty.monomorphisms.infer_property (Limits.initial.to
    (join simplicialShape.{u} Δ[0])))
  let ψ := sq.lift
  have hψ : ψ ≫ coCartesianArrows.source p e = φ₀ := sq.fac_right
  let F : (⟨coCartesianArrows p e, inferInstance⟩ : QCat.{u}) ⟶ ⟨fiber p s, inferInstance⟩ :=
    ObjectProperty.homMk (coCartesianArrows.source p e)
  have hF : QCat.IsCategoricalEquivalence F := .of_rlp_monomorphisms hsr
  have hψ' : IsColimitCocone ψ := (hF.isColimitCocone_comp_iff ψ).1
    (hψ.symm ▸ isColimitCocone_of_comp_fiber_ι (by rwa [hφ₀]))
  have hψ₁ : IsColimitCocone (ψ ≫ coCartesianArrows.target p e ≫ (fiber p _).ι) :=
    hp.isColimitCocone_comp_eval hψ' _ e.yonedaEquiv_symm_edge_app_one
  let m := ψ ≫ coCartesianArrows.toArrow p e T
  have hm₀ : m ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) X' = φ ≫ T := by
    rw [Category.assoc, coCartesianArrows.toArrow_evalAt_zero, reassoc_of% hψ, reassoc_of% hφ₀]
  have hm₁ : m ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) X' =
      (ψ ≫ coCartesianArrows.target p e ≫ (fiber p _).ι) ≫ T := by
    rw [Category.assoc, coCartesianArrows.toArrow_evalAt_one, Category.assoc, Category.assoc]
  have hψs (x : (join simplicialShape.{u} Δ[0]) _⦋0⦌) : ((coCartesianArrows.source p e).app _ (ψ.app _ x)).val = φ.app _ x := by
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hψ _) x
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hφ₀ _) x
    exact (congrArg Subtype.val h₁).trans h₂
  have hmc := IsColimitCocone.isCoCartesian_of_forall (p := p') (m := m) (fun s' ↦ by
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s'
      fin_cases j
      · exact hm₀ ▸ hr s φ hφp hφ
      · exact hm₁ ▸ hr (p.app _ y) _ (by
          rw [Category.assoc, Category.assoc, fiber.ι_comp, comp_const, comp_const]) hψ₁)
    (fun s' ↦ by
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s'
      fin_cases j
      · have h₀ : m ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) X' ≫ p' = const (b.app _ s) := by
          rw [reassoc_of% hm₀, hT, reassoc_of% hφp, const_comp]
        refine (congrArg IsColimitCocone h₀).mpr ?_
        exact simplicialShape.isColimitCocone_const _
      · have h₁ : m ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) X' ≫ p' =
            const (b.app _ (p.app _ y)) := by
          rw [reassoc_of% hm₁, hT, fiber.ι_comp_assoc, const_comp, comp_const, comp_const]
        refine (congrArg IsColimitCocone h₁).mpr ?_
        exact simplicialShape.isColimitCocone_const _)
    fun k ↦ by
      obtain ⟨y', a, ha, -, h'⟩ := exists_edge_coCartesianArrows p e
        (ψ.app _ ((join.inl _ _).app _ k))
      refine (h k (a.ofEq (hψs _) rfl) (ha.of_edge_eq (Edge.ofEq_edge _ _ _).symm)).of_edge_eq ?_
      exact (congrArg _ (Edge.ofEq_edge a (hψs _) rfl)).trans (h' T).symm
  obtain ⟨y', a, ha, hae, h'⟩ := exists_edge_coCartesianArrows p e
    (yonedaEquiv (join.inr _ _ ≫ ψ))
  have ha₀ : ((coCartesianArrows.source p e).app _ (yonedaEquiv (join.inr _ _ ≫ ψ))).val =
      yonedaEquiv (join.inr _ _ ≫ φ) := hψs _
  let a' := a.ofEq ha₀ rfl
  have ha'₀ : a'.edge = a.edge := Edge.ofEq_edge a ha₀ rfl
  have ha' : a'.IsCoCartesian p := ha.of_edge_eq ha'₀.symm
  have haT : (a'.map T).IsCoCartesian p' := by
    refine hmc.of_edge_eq ?_
    exact (h' T).trans (congrArg _ ha'₀).symm
  -- Two coCartesian edges with the same source and the same image are equivalent.
  have ha'e : p.app _ f.edge = p.app _ a'.edge :=
    hee.symm.trans (hae.symm.trans (congrArg _ ha'₀).symm)
  obtain ⟨g, c, hc⟩ := ha'.exists_compStruct f ha'e
  have hg : g.IsEquivalence := by
    refine (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map g p).2
      ⟨ha'.right_of_compStruct hf c, ?_⟩
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id (p.app _ y))
    rw [Edge.map_edge, ← c.d₀, δ_naturality_apply, hc, ← ha'e, Edge.id_edge]
    exact ((S.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _).trans
      (congrArg _ (f.map p).tgt_eq)).symm
  exact haT.of_compStruct ((hg.map T).isCoCartesian p') (c.map T)

end SSet
