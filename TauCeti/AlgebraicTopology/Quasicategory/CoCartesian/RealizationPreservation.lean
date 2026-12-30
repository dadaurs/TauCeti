/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module



public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.RelativeBarrBeck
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

* `SSet.Edge.IsCoCartesian.map_of_map`: it suffices to consider one coCartesian lift.
* `SSet.HasFiberwiseRealizations.isCoCartesian_map_of_isColimitCocone`: the criterion for the
  preservation of coCartesian edges.
* `SSet.RelativeAdjunction.isCoCartesian_map_of_free`: the case of a relative monadic adjunction,
  where it suffices to consider free objects.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.3.1.9.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial Opposite

namespace SSet

variable {K X S : SSet.{u}}

/-- **Preservation of one coCartesian lift.** Let `T : X ⟶ X'` be a map over `S ⟶ S'`. If the image
of a coCartesian edge `a` is coCartesian, then so is the image of every coCartesian edge with the
same source and the same image in `S`. -/
theorem Edge.IsCoCartesian.map_of_map {X' S' : SSet.{u}} [S.Quasicategory] [S'.Quasicategory]
    {p : X ⟶ S} {p' : X' ⟶ S'} [CoCartesianFibration p] [InnerFibration p'] {T : X ⟶ X'}
    {x y y' : X _⦋0⦌} {a : Edge x y'} (ha : a.IsCoCartesian p) (haT : (a.map T).IsCoCartesian p')
    {f : Edge x y} (hf : f.IsCoCartesian p) (h : p.app _ f.edge = p.app _ a.edge) :
    (f.map T).IsCoCartesian p' := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  have : X'.Quasicategory := quasicategory_of_innerFibration p'
  obtain ⟨g, c, hc⟩ := ha.exists_compStruct f h
  have hg : g.IsEquivalence := by
    refine (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map g p).2
      ⟨ha.right_of_compStruct hf c, ?_⟩
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id (p.app _ y))
    rw [Edge.map_edge, ← c.d₀, δ_naturality_apply, hc, ← h, Edge.id_edge]
    exact ((S.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _).trans
      (congrArg _ (f.map p).tgt_eq)).symm
  exact haT.of_compStruct ((hg.map T).isCoCartesian p') (c.map T)

private lemma uncurry_const {W Y : SSet.{u}} (σ : ((ihom Y).obj X) _⦋0⦌) :
    uncurry (const σ : W ⟶ (ihom Y).obj X) =
      CartesianMonoidalCategory.fst _ _ ≫ ihomObj₀Equiv _ _ σ := by
  have h := ihomObj₀Equiv_app (𝟙 ((ihom Y).obj X)) σ
  rw [NatTrans.id_app, CategoryTheory.id_apply] at h
  rw [h, ← Category.comp_id (const σ : W ⟶ _), uncurry_natural_left, ← Category.assoc]
  congr 1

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
  have hψs (x : (join simplicialShape.{u} Δ[0]) _⦋0⦌) :
      ((coCartesianArrows.source p e).app _ (ψ.app _ x)).val = φ.app _ x := by
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hψ _) x
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hφ₀ _) x
    exact (congrArg Subtype.val h₁).trans h₂
  have hmp : m ≫ (ihom Δ[1]).map p' = const ((ihomObj₀Equiv _ _).symm
      (yonedaEquiv.symm e.edge ≫ b)) := by
    apply uncurry_injective
    rw [uncurry_natural_right, coCartesianArrows.uncurry_comp_toArrow, Category.assoc, hT,
      coCartesianLifts.homEquiv_coe, Category.assoc, coCartesianLifts.universal_comp_assoc,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    rw [uncurry_const, Equiv.apply_symm_apply]
  have hmc := IsColimitCocone.isCoCartesian_of_isColimitCocone_evalAt (p := p') (ψ := m)
    (fun s' ↦ by
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s'
      fin_cases j
      · exact hm₀ ▸ hr s φ hφp hφ
      · exact hm₁ ▸ hr (p.app _ y) _ (by
          rw [Category.assoc, Category.assoc, fiber.ι_comp, comp_const, comp_const]) hψ₁) hmp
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
  exact ha'.map_of_map haT hf (hee.symm.trans (hae.symm.trans (congrArg _ ha'₀).symm))

/-- **Preservation of coCartesian edges, by free objects.** Let `F ⊣ G` be an adjunction relative to
`S` such that the coCartesian fibration `q : D ⟶ S` has fibrewise realizations, preserved by the
conservative functor `G`. A map `T : D ⟶ D'` over `S ⟶ S'` which preserves realizations in the
fibres preserves coCartesian edges if it preserves those which start at the image of `F`. -/
theorem RelativeAdjunction.isCoCartesian_map_of_free {C D S : SSet.{u}} [S.Quasicategory]
    [D.Quasicategory] {p : C ⟶ S} {q : D ⟶ S} [InnerFibration p] [CoCartesianFibration q]
    (A : RelativeAdjunction p q)
    (h : ∀ c, IsIso (A.zigzag c)) (hq : HasFiberwiseRealizations q)
    (hc : ∀ ⦃x y : D _⦋0⦌⦄ (e : Edge x y), (e.map A.right).IsEquivalence → e.IsEquivalence)
    (hG : ∀ (s : S _⦋0⦌) (ψ : join simplicialShape.{u} Δ[0] ⟶ D), ψ ≫ q = const s →
      IsColimitCocone ψ → IsColimitCocone (ψ ≫ A.right))
    {D' S' : SSet.{u}} [S'.Quasicategory] {q' : D' ⟶ S'} [CoCartesianFibration q'] {T : D ⟶ D'}
    {b : S ⟶ S'} (hT : T ≫ q' = q ≫ b)
    (hr : ∀ (s : S _⦋0⦌) (φ : join simplicialShape.{u} Δ[0] ⟶ D), φ ≫ q = const s →
      IsColimitCocone φ → IsColimitCocone (φ ≫ T))
    (hF : ∀ (c : C _⦋0⦌) ⦃y : D _⦋0⦌⦄ (f : Edge (A.left.app _ c) y), f.IsCoCartesian q →
      (f.map T).IsCoCartesian q') {x y : D _⦋0⦌} (f : Edge x y) (hf : f.IsCoCartesian q) :
    (f.map T).IsCoCartesian q' := by
  have : D'.Quasicategory := quasicategory_of_innerFibration q'
  -- The property only depends on the equivalence class of the source.
  have key {z z' : D _⦋0⦌} (i : Edge z z') (hi : i.IsEquivalence)
      (hz : ∀ ⦃y : D _⦋0⦌⦄ (f : Edge z y), f.IsCoCartesian q → (f.map T).IsCoCartesian q')
      ⦃y : D _⦋0⦌⦄ (f : Edge z' y) (hf : f.IsCoCartesian q) : (f.map T).IsCoCartesian q' := by
    obtain ⟨g, ⟨c⟩⟩ := Edge.exists_compStruct i f
    exact ((hi.map T).isCoCartesian q').right_of_compStruct
      (hz g ((hi.isCoCartesian q).of_compStruct hf c)) (c.map T)
  obtain ⟨φ, hφ, hφq, ⟨a, ha, -⟩, hk⟩ := A.exists_isColimitCocone_resolution h hq hc hG x
  refine key a ha (fun y f hf ↦ ?_) f hf
  refine hq.isCoCartesian_map_of_isColimitCocone hT hr hφ hφq (fun k y f hf ↦ ?_) f hf
  obtain ⟨c, i, hi, -⟩ := hk k
  exact key i hi (hF c) f hf

end SSet
