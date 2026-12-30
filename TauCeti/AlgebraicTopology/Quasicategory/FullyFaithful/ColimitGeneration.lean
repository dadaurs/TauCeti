/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Limit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeUniqueness
import TauCeti.AlgebraicTopology.Quasicategory.Limit.TrivialFibration
import TauCeti.AlgebraicTopology.Quasicategory.RelativeInitialVertex

/-!
# Categorical equivalences by generation under colimits

Let `f : X ⟶ Y` be a functor of quasicategories. Suppose that every object of `Y` is a colimit of
objects `f x` such that `f` induces weak homotopy equivalences `Hom(x, x') ⟶ Hom(f x, f x')` for all
`x'`. If `f` is conservative, and creates these colimits, then `f` is a categorical equivalence.

For the proof, replace `f` by its path fibration `q`. The diagrams of the colimits lift strictly
along `q`, by filling boundaries, and objects on which `f` is fully faithful are closed under the
colimits which `f` preserves (`SSet.IsColimitCocone.isInitialVertexOver`). So every object of `Y`
receives an equivalence from the image of such an object, and conservativity shows that `f` is fully
faithful on all objects.

## Main results

* `SSet.QCat.isCategoricalEquivalence_of_exists_isColimitCocone`.
* `SSet.QCat.isWeakHomotopyEquivalence_map_of_exists_isColimitCocone`: full faithfulness is closed
  under colimits.

## References

* J. Lurie, *Higher Algebra*, proof of Theorem 4.7.3.5.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory MonoidalClosed Simplicial Opposite

namespace SSet

variable {X Y K : SSet.{u}}

/-- Trivial fibrations preserve and reflect colimit cocones. -/
private lemma isColimitCocone_comp_iff_of_rlp {f : X ⟶ Y} (hf : (monomorphisms SSet.{u}).rlp f)
    (φ : join K Δ[0] ⟶ X) : IsColimitCocone (φ ≫ f) ↔ IsColimitCocone φ := by
  let c : (coslice (join.inl _ _ ≫ φ)) _⦋0⦌ := coslice.objEquiv.symm ⟨φ, rfl⟩
  have hc : (coslice.objEquiv c).val = φ := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have h := coslice.isColimit_map_iff_of_rlp hf (Category.id_comp (_ ≫ f)) c
  have h₁ : (coslice.objEquiv ((coslice.map (𝟙 K) f (Category.id_comp _)).app _ c)).val =
      φ ≫ f := by
    rw [coslice.objEquiv_map_app_coe, join.map_id, Category.id_comp, hc]
  rwa [← isColimitCocone_iff, ← isColimitCocone_iff, h₁, hc] at h

/-- A map to the quasicategory of equivalences of `Y` is an equivalence between its source and its
target in the quasicategory of functors. -/
private lemma exists_isEquivalence_of_isom [Quasicategory Y] (v : K ⟶ (isom Y : SSet.{u})) :
    ∃ e : Edge ((ihomObj₀Equiv K Y).symm (v ≫ isomSource Y))
      ((ihomObj₀Equiv K Y).symm (v ≫ isomTarget Y)), e.IsEquivalence := by
  let ε : Δ[1] ⟶ (ihom K).obj Y := (ihomSwapEquiv K Δ[1] Y).symm (v ≫ (isom Y).ι)
  have hε (j : Fin 2) : ε.app _ (stdSimplex.obj₀Equiv.symm j) = (ihomObj₀Equiv K Y).symm
      ((v ≫ (isom Y).ι) ≫ evalAt (stdSimplex.obj₀Equiv.symm j) Y) := by
    rw [Equiv.eq_symm_apply, ← ihomSwapEquiv_evalAt, Equiv.apply_symm_apply]
  let e : Edge ((ihomObj₀Equiv K Y).symm (v ≫ isomSource Y))
      ((ihomObj₀Equiv K Y).symm (v ≫ isomTarget Y)) := Edge.mk (yonedaEquiv ε)
    (by
      rw [← Category.assoc, ← hε, ← (Edge.mk' (yonedaEquiv ε)).yonedaEquiv_symm_edge_app_zero,
        Edge.mk'_edge, Equiv.symm_apply_apply])
    (by
      rw [← Category.assoc, ← hε, ← (Edge.mk' (yonedaEquiv ε)).yonedaEquiv_symm_edge_app_one,
        Edge.mk'_edge, Equiv.symm_apply_apply])
  refine ⟨e, (Edge.isEquivalence_mk'_edge_iff e).1 ((range_ihomSwapEquiv_le_isom_iff ε).1 ?_)⟩
  rw [Equiv.apply_symm_apply]
  exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le

/-- The path fibration of a conservative functor is conservative. -/
private lemma isEquivalence_of_isEquivalence_map_pathTarget [Quasicategory X] [Quasicategory Y]
    {f : X ⟶ Y} (hf : ∀ ⦃x x' : X _⦋0⦌⦄ (e : Edge x x'), (e.map f).IsEquivalence → e.IsEquivalence)
    {z z' : (pullback f (isomSource Y)) _⦋0⦌} (e : Edge z z')
    (he : (e.map (pathTarget f)).IsEquivalence) : e.IsEquivalence := by
  have := quasicategory_of_innerFibration (pathTarget f)
  have h₀ := isom.rlp_evalAt (C := Y) 0
  have := IsFullyFaithful.of_rlp_monomorphisms h₀
  have := IsFullyFaithful.of_rlp_monomorphisms (isom.rlp_evalAt (C := Y) 1)
  have := IsFullyFaithful.of_rlp_monomorphisms
    (MorphismProperty.pullback_fst f (isomSource Y) h₀)
  have h : (e.map (pullback.snd f (isomSource Y))).IsEquivalence :=
    (Edge.isEquivalence_map_iff_of_isFullyFaithful (isomTarget Y) _).1
      ((Edge.isEquivalence_iff_of_edge_eq (by simp only [Edge.map_edge]; rfl)).1 he)
  refine (Edge.isEquivalence_map_iff_of_isFullyFaithful (pullback.fst f (isomSource Y)) _).1
    (hf _ ((Edge.isEquivalence_iff_of_edge_eq ?_).1 (h.map (isomSource Y))))
  simp only [Edge.map_edge]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := f) (g := isomSource Y)) _) e.edge).symm

namespace QCat

/-- **Categorical equivalences by generation under colimits.** A functor `f : X ⟶ Y` of
quasicategories is a categorical equivalence if it is conservative and every object `y` of `Y` is
the colimit of a diagram `φ` such that

* every value of `φ` receives an equivalence from an object `f x` such that `f` induces weak
  homotopy equivalences on the mapping spaces out of `x`, and
* every lift of `φ` to `X`, up to equivalence, has a colimit that `f` preserves. -/
theorem isCategoricalEquivalence_of_exists_isColimitCocone {X Y : QCat.{u}} (f : X ⟶ Y)
    (hf : ∀ ⦃x x' : X.obj _⦋0⦌⦄ (e : Edge x x'), (e.map f.hom).IsEquivalence → e.IsEquivalence)
    (H : ∀ y : Y.obj _⦋0⦌, ∃ (K : SSet.{u}) (φ : join K Δ[0] ⟶ Y.obj), IsColimitCocone φ ∧
      yonedaEquiv (join.inr _ _ ≫ φ) = y ∧
      (∀ k : K _⦋0⦌, ∃ (x : X.obj _⦋0⦌) (e : Edge (f.hom.app _ x)
        ((join.inl _ _ ≫ φ).app _ k)), e.IsEquivalence ∧
          ∀ x', IsWeakHomotopyEquivalence (rightMappingSpace.map x x' f.hom)) ∧
      ∀ (L : K ⟶ X.obj) (e : Edge ((ihomObj₀Equiv _ _).symm (L ≫ f.hom))
        ((ihomObj₀Equiv _ _).symm (join.inl _ _ ≫ φ))), e.IsEquivalence →
          ∃ ψ : join K Δ[0] ⟶ X.obj, join.inl _ _ ≫ ψ = L ∧ IsColimitCocone ψ ∧
            IsColimitCocone (ψ ≫ f.hom)) :
    IsCategoricalEquivalence f := by
  let q := pathTarget f.hom
  let r := pullback.fst f.hom (isomSource Y.obj)
  let w := pullback.snd f.hom (isomSource Y.obj)
  have := quasicategory_of_innerFibration q
  have h₀ := isom.rlp_evalAt (C := Y.obj) 0
  have h₁ := isom.rlp_evalAt (C := Y.obj) 1
  have hr : (monomorphisms SSet.{u}).rlp r := MorphismProperty.pullback_fst _ _ h₀
  have hw : r ≫ f.hom = w ≫ isomSource Y.obj := pullback.condition
  -- Every object of `Y` receives an equivalence from the image of a relatively initial vertex.
  have key (y : Y.obj _⦋0⦌) : ∃ (z : (pullback f.hom (isomSource Y.obj)) _⦋0⦌)
      (e : Edge (q.app _ z) y), e.IsEquivalence ∧ IsInitialVertexOver q z := by
    obtain ⟨K, φ, hφ, rfl, hK, hL⟩ := H y
    obtain ⟨M, hM, hM'⟩ := exists_lift_of_isInitialVertexOver (p := q) (join.inl _ _ ≫ φ)
      fun k ↦ by
        obtain ⟨x, e, he, hx⟩ := hK k
        obtain ⟨z, rfl, hz⟩ := exists_pathTarget_app_eq f.hom e he
        exact ⟨z, isInitialVertexOver_of_isWeakHomotopyEquivalence fun z' ↦
          isWeakHomotopyEquivalence_map_pathTarget f.hom z z' (hx _), hz⟩
    obtain ⟨e, he⟩ : ∃ e : Edge ((ihomObj₀Equiv _ _).symm ((M ≫ r) ≫ f.hom))
        ((ihomObj₀Equiv _ _).symm (join.inl _ _ ≫ φ)), e.IsEquivalence := by
      obtain ⟨e, he⟩ := exists_isEquivalence_of_isom (M ≫ w)
      exact ⟨e.ofEq (by rw [Category.assoc, Category.assoc, hw]) (by rw [← hM, Category.assoc]),
        (Edge.isEquivalence_ofEq_iff _ _).2 he⟩
    obtain ⟨ψ, hψ, hψ₁, hψ₂⟩ := hL _ e he
    have sq : CommSq M (join.inl K Δ[0]) r ψ := ⟨hψ.symm⟩
    have := hr (join.inl K Δ[0]) (monomorphisms.infer_property _)
    let χ := sq.lift
    have hχ : IsColimitCocone χ := by
      rw [← isColimitCocone_comp_iff_of_rlp hr, sq.fac_right]
      exact hψ₁
    have hχq : IsColimitCocone (χ ≫ q) := by
      rw [← Category.assoc, isColimitCocone_comp_iff_of_rlp h₁,
        ← isColimitCocone_comp_iff_of_rlp h₀, Category.assoc, ← hw, sq.fac_right_assoc]
      exact hψ₂
    have hχφ : join.inl _ _ ≫ χ ≫ q = join.inl _ _ ≫ φ := by rw [sq.fac_left_assoc, hM]
    obtain ⟨a, ha⟩ := hχq.exists_isEquivalence hφ
      (a := (Edge.id _).ofEq rfl (congrArg _ hχφ)) (by
        exact (Edge.isEquivalence_ofEq_iff _ _).2 (Edge.isEquivalence_id _))
    let v := yonedaEquiv (join.inr K Δ[0])
    refine ⟨yonedaEquiv (join.inr _ _ ≫ χ), (a.map (evalAt v Y.obj)).ofEq
      (by rw [evalAt_app_ihomObj₀Equiv_symm, yonedaEquiv_comp]; rfl)
      (by rw [evalAt_app_ihomObj₀Equiv_symm, yonedaEquiv_comp]),
      (Edge.isEquivalence_ofEq_iff _ _).2 (ha.map _), ?_⟩
    refine hχ.isInitialVertexOver hχq fun k ↦ ?_
    rw [← NatTrans.comp_app_apply, sq.fac_left]
    exact hM' k
  -- By conservativity, all vertices are relatively initial.
  refine isCategoricalEquivalence_of_rlp_pathTarget f
    (rlp_monomorphisms_of_isInitialVertexOver (fun x ↦ ?_) fun y ↦ ?_)
  · obtain ⟨z, e, he, hz⟩ := key (q.app _ x)
    obtain ⟨e', he'⟩ := hz.exists_edge x e
    exact hz.of_isEquivalence e' (isEquivalence_of_isEquivalence_map_pathTarget hf e'
      ((Edge.isEquivalence_iff_of_edge_eq (by rw [Edge.map_edge, he'])).1 he))
  · obtain ⟨z, e, he, -⟩ := key y
    obtain ⟨e₁, he₁⟩ := exists_isEquivalence_of_isom (yonedaEquiv.symm (w.app _ z))
    let v := yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))
    let e₂ : Edge (f.hom.app _ (r.app _ z)) (q.app _ z) := (e₁.map (evalAt v Y.obj)).ofEq
      (by
        rw [evalAt_app_ihomObj₀Equiv_symm, yonedaEquiv_symm_comp]
        refine (Equiv.apply_symm_apply yonedaEquiv _).trans ?_
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hw _) z).symm)
      (by
        rw [evalAt_app_ihomObj₀Equiv_symm, yonedaEquiv_symm_comp]
        exact Equiv.apply_symm_apply yonedaEquiv _)
    have he₂ : e₂.IsEquivalence := (Edge.isEquivalence_ofEq_iff _ _).2 (he₁.map _)
    obtain ⟨e₃, he₃⟩ := HomotopyCategory.homMk_surjective
      (HomotopyCategory.homMk e₂ ≫ HomotopyCategory.homMk e)
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk] at he he₂
    obtain ⟨z', -, hz'⟩ := exists_pathTarget_app_eq f.hom e₃
      (e₃.isEquivalence_iff_isIso_homotopyCategoryHomMk.2 (he₃ ▸ IsIso.comp_isIso' he₂ he))
    exact ⟨z', hz'⟩

end QCat

/-- A cocone in a full subcategory is a colimit cocone if it is one in the ambient quasicategory. -/
private lemma isColimitCocone_of_comp_ι {P : Y _⦋0⦌ → Prop}
    {φ : join K Δ[0] ⟶ (Y.fullEnhancedSubcategory P : SSet)}
    (h : IsColimitCocone (φ ≫ (Y.fullEnhancedSubcategory P).ι)) : IsColimitCocone φ := by
  let c : (coslice (join.inl _ _ ≫ φ)) _⦋0⦌ := coslice.objEquiv.symm ⟨φ, rfl⟩
  have hc : (coslice.objEquiv c).val = φ := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  rw [← hc, isColimitCocone_iff]
  refine coslice.isColimit_of_map_fullEnhancedSubcategory_ι P _ c ?_
  rw [← isColimitCocone_iff, coslice.objEquiv_map_app_coe, join.map_id, Category.id_comp, hc]
  exact h

/-- Full faithfulness of a functor to a full subcategory can be tested in the ambient
quasicategory. -/
private lemma isWeakHomotopyEquivalence_map_comp_ι_iff {P : Y _⦋0⦌ → Prop}
    (g : X ⟶ (Y.fullEnhancedSubcategory P : SSet)) (a b : X _⦋0⦌) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map a b (g ≫ (Y.fullEnhancedSubcategory P).ι)) ↔
      IsWeakHomotopyEquivalence (rightMappingSpace.map a b g) := by
  have := rightMappingSpace.isIso_map_fullEnhancedSubcategory_ι P (g.app _ a) (g.app _ b)
  rw [rightMappingSpace.map_comp]
  exact ⟨fun _ ↦ .of_postcomp _ (rightMappingSpace.map (g.app _ a) (g.app _ b)
    (Y.fullEnhancedSubcategory P).ι), fun _ ↦ inferInstance⟩

namespace QCat

/-- **Full faithfulness is closed under colimits.** Let `f : X ⟶ Y` be a functor such that every
object `x` of `X` is the colimit of a diagram which `f` preserves and on whose values `f` is fully
faithful, that is, `f` induces weak homotopy equivalences on the mapping spaces out of them. Then
`f` is fully faithful. -/
theorem isWeakHomotopyEquivalence_map_of_exists_isColimitCocone {X Y : QCat.{u}} (f : X ⟶ Y)
    (H : ∀ x : X.obj _⦋0⦌, ∃ (K : SSet.{u}) (ψ : join K Δ[0] ⟶ X.obj), IsColimitCocone ψ ∧
      IsColimitCocone (ψ ≫ f.hom) ∧ yonedaEquiv (join.inr _ _ ≫ ψ) = x ∧
      ∀ (k : K _⦋0⦌) x', IsWeakHomotopyEquivalence
        (rightMappingSpace.map ((join.inl _ _ ≫ ψ).app _ k) x' f.hom)) (x x' : X.obj _⦋0⦌) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map x x' f.hom) := by
  -- Replace `Y` by the full subcategory on the image of `f`.
  let P (y : Y.obj _⦋0⦌) : Prop := ∃ x, f.hom.app _ x = y
  let T : QCat.{u} := ⟨Y.obj.fullEnhancedSubcategory P, inferInstance⟩
  let g : X ⟶ T := ObjectProperty.homMk (Subcomplex.lift f.hom
    ((range_le_fullEnhancedSubcategory_iff _ _).2 fun a ↦ ⟨a, rfl⟩))
  have hfg (a b) : IsWeakHomotopyEquivalence (rightMappingSpace.map a b f.hom) ↔
      IsWeakHomotopyEquivalence (rightMappingSpace.map a b g.hom) :=
    isWeakHomotopyEquivalence_map_comp_ι_iff g.hom a b
  suffices hg : IsCategoricalEquivalence g from
    (hfg x x').2 (hg.isWeakHomotopyEquivalence_rightMappingSpace_map x x')
  let q := pathTarget g.hom
  let r := pullback.fst g.hom (isomSource T.obj)
  let w := pullback.snd g.hom (isomSource T.obj)
  have := quasicategory_of_innerFibration q
  have h₀ := isom.rlp_evalAt (C := T.obj) 0
  have h₁ := isom.rlp_evalAt (C := T.obj) 1
  have hr : (monomorphisms SSet.{u}).rlp r := MorphismProperty.pullback_fst _ _ h₀
  have hw : r ≫ g.hom = w ≫ isomSource T.obj := pullback.condition
  refine isCategoricalEquivalence_of_rlp_pathTarget g
    (rlp_monomorphisms_of_isInitialVertexOver (fun z ↦ ?_) fun y ↦ ?_)
  · obtain ⟨K, ψ, hψ₁, hψ₂, hz, hK⟩ := H (r.app _ z)
    -- Lift the cocone to the path fibration, with vertex `z`.
    have sq : CommSq (yonedaEquiv.symm z) (join.inr K Δ[0]) r ψ := ⟨by
      rw [yonedaEquiv_symm_comp, ← hz, Equiv.symm_apply_apply]⟩
    have := hr (join.inr K Δ[0]) (monomorphisms.infer_property _)
    let χ := sq.lift
    have hχ : IsColimitCocone χ := by
      rw [← isColimitCocone_comp_iff_of_rlp hr, sq.fac_right]
      exact hψ₁
    have hχq : IsColimitCocone (χ ≫ q) := by
      rw [← Category.assoc, isColimitCocone_comp_iff_of_rlp h₁,
        ← isColimitCocone_comp_iff_of_rlp h₀, Category.assoc, ← hw, sq.fac_right_assoc]
      exact isColimitCocone_of_comp_ι hψ₂
    have h := hχ.isInitialVertexOver hχq fun k ↦
      isInitialVertexOver_of_isWeakHomotopyEquivalence fun z' ↦
        isWeakHomotopyEquivalence_map_pathTarget g.hom _ z' (by
          have hk : r.app _ (χ.app _ ((join.inl K Δ[0]).app _ k)) =
              (join.inl _ _ ≫ ψ).app _ k := by
            rw [← NatTrans.comp_app_apply, sq.fac_right, ← NatTrans.comp_app_apply]
          exact (hfg _ _).1 (hk ▸ hK k (r.app _ z')))
    rwa [sq.fac_left, Equiv.apply_symm_apply] at h
  · obtain ⟨x, hx⟩ := (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 y.property
    obtain rfl : g.hom.app _ x = y := Subtype.ext hx
    obtain ⟨z, -, hz⟩ := exists_pathTarget_app_eq g.hom (Edge.id _) (Edge.isEquivalence_id _)
    exact ⟨z, hz⟩

end QCat

end SSet
