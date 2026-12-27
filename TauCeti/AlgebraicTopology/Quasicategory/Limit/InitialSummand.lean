/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Coproduct
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.Coslice

/-!
# Coproducts in which almost all summands are initial

A summand which is an initial vertex does not contribute to a coproduct in a simplicial set. Thus a
coproduct in which fewer than `κ` summands are not initial is a `κ`-small coproduct, and it is
preserved by every map which preserves `κ`-small colimits.

* `SSet.coslice.isColimit_map_sigmaMap_subcomplex_ι_iff`: a cocone under a family of vertices is a
  colimit cocone if and only if its restriction to a subfamily is, if the other vertices are
  initial.
* `SSet.IsColimitCocone.comp_of_hasCardinalLT_not_isInitialVertex`: a map of simplicial sets which
  preserves `κ`-small colimits preserves the coproducts in which fewer than `κ` summands are not
  initial.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite Simplicial

universe w v u

namespace SSet

variable {X Y : SSet.{u}} {I : Type v} [HasCoproduct (fun _ : I ↦ (Δ[0] : SSet.{u}))]

/-- A cocone under a family of vertices is a colimit cocone if and only if its restriction to a
subfamily is, provided that the remaining vertices are initial. The subfamily is given by a
subcomplex of the point for each index, which is either everything or empty. -/
theorem coslice.isColimit_map_sigmaMap_subcomplex_ι_iff
    (T : I → (Δ[0] : SSet.{u}).Subcomplex) [HasCoproduct (fun i ↦ (T i : SSet.{u}))]
    (q : (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) ⟶ X)
    (hT : ∀ i, T i = ⊤ ∨ T i = ⊥ ∧
      X.IsInitialVertex (yonedaEquiv (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u})) i ≫ q)))
    (c : (coslice q) _⦋0⦌) :
    IsColimit (Limits.Sigma.map (fun i ↦ (T i).ι) ≫ q)
      ((map (Limits.Sigma.map fun i ↦ (T i).ι) (𝟙 X) (by rw [Category.comp_id])).app _ c) ↔
      IsColimit q c := by
  rw [isColimit_iff, isColimit_iff]
  refine isInitialVertex_app_iff_of_rlp_monomorphisms (rlp_map_sigmaMap _ q fun i ↦ ?_) c
  obtain h | ⟨h, hi⟩ := hT i
  · have : IsIso (T i).ι := by rw [h]; infer_instance
    exact MorphismProperty.of_isIso _ _
  · have hK : ¬ (T i : SSet.{u}).Nonempty := by rw [h]; exact Subcomplex.not_nonempty_bot
    let r := Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u})) i ≫ q
    have := isIso_π ((T i).ι ≫ r) hK
    rw [isInitialVertex_iff_rlp_monomorphisms_π, Equiv.symm_apply_apply] at hi
    have h : map (p := r) (q := (T i).ι ≫ r) (T i).ι (𝟙 X) (by rw [Category.comp_id]) =
        π r ≫ inv (π ((T i).ι ≫ r)) := by
      rw [IsIso.eq_comp_inv, map_π, Category.comp_id]
    change (monomorphisms SSet.{u}).rlp (map (p := r) (q := (T i).ι ≫ r) _ _ _)
    rw [h]
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ hi (MorphismProperty.of_isIso _ _)

/-- A map of simplicial sets which preserves `κ`-small colimits preserves the coproducts in which
fewer than `κ` summands are not initial. -/
theorem IsColimitCocone.comp_of_hasCardinalLT_not_isInitialVertex {κ : Cardinal.{w}}
    [Fact κ.IsRegular] {I : Type u}
    {φ : join (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) Δ[0] ⟶ X} (hφ : IsColimitCocone φ)
    (hI : HasCardinalLT {i : I // ¬ X.IsInitialVertex
      (yonedaEquiv (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u})) i ≫ join.inl _ _ ≫ φ))} κ)
    (f : X ⟶ Y) [PreservesCardinalSmallColimits f κ] : IsColimitCocone (φ ≫ f) := by
  classical
  let J := fun _ : I ↦ (Δ[0] : SSet.{u})
  let T (i : I) : (Δ[0] : SSet.{u}).Subcomplex :=
    if X.IsInitialVertex (yonedaEquiv (Sigma.ι J i ≫ join.inl _ _ ≫ φ)) then ⊥ else ⊤
  let k : (∐ fun i ↦ (T i : SSet.{u})) ⟶ ∐ J := Limits.Sigma.map fun i ↦ (T i).ι
  have hκ : Cardinal.aleph0 ≤ κ := (Fact.out : κ.IsRegular).aleph0_le
  have hinit {x : X _⦋0⦌} (hx : X.IsInitialVertex x) : Y.IsInitialVertex (f.app _ x) := by
    have hB : ¬ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).Nonempty :=
      Subcomplex.not_nonempty_bot
    let p : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ X :=
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫ yonedaEquiv.symm x
    have := coslice.isIso_π p hB
    have hc : (coslice.π p).app _ ((inv (coslice.π p)).app _ x) = x := by simp
    have h := PreservesCardinalSmallColimits.isColimit_map (f := f) κ
      (hasCardinalLT_N_of_mono (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
        (hasCardinalLT_of_finite _ κ hκ)) (Category.id_comp _)
      ((coslice.isColimit_iff_isInitialVertex_π p hB _).2 (hc.symm ▸ hx))
    rwa [coslice.isColimit_iff_isInitialVertex_π _ hB, ← ConcreteCategory.comp_apply,
      ← NatTrans.comp_app, coslice.map_π, NatTrans.comp_app, ConcreteCategory.comp_apply,
      hc] at h
  have hK : HasCardinalLT (∐ fun i ↦ (T i : SSet.{u}) : SSet.{u}).N κ := by
    refine hasCardinalLT_N_of_jointly_surjective hI
      (X := fun i ↦ (T i.val : SSet.{u})) (fun i ↦ ?_) 
      (fun i ↦ Sigma.ι (fun i ↦ (T i : SSet.{u})) i.val) fun n y ↦ ?_
    · exact hasCardinalLT_N_of_mono (T i.val).ι (hasCardinalLT_of_finite _ κ hκ)
    · obtain ⟨⟨i⟩, x, hx⟩ := Types.jointly_surjective_of_isColimit
        (isColimitOfPreserves ((evaluation _ _).obj (op ⦋n⦌))
          (colimit.isColimit (Discrete.functor fun i ↦ (T i : SSet.{u})))) y
      refine ⟨⟨i, fun hi ↦ ?_⟩, x, hx⟩
      have hT : T i = ⊥ := ite_eq_left hi
      have h (z : (Δ[0] : SSet.{u}) _⦋n⦌) (hz : z ∈ (T i).obj _) : False := by
        rwa [hT] at hz
      exact h _ x.property
  have key {Z : SSet.{u}} (ψ : join (∐ J) Δ[0] ⟶ Z)
      (hψ : ∀ i, X.IsInitialVertex (yonedaEquiv (Sigma.ι J i ≫ join.inl _ _ ≫ φ)) →
        Z.IsInitialVertex (yonedaEquiv (Sigma.ι J i ≫ join.inl _ _ ≫ ψ))) :
      IsColimitCocone (join.map k (𝟙 _) ≫ ψ) ↔ IsColimitCocone ψ := by
    have := coslice.isColimit_map_sigmaMap_subcomplex_ι_iff T (join.inl _ _ ≫ ψ) (fun i ↦ by
      by_cases h : X.IsInitialVertex (yonedaEquiv (Sigma.ι J i ≫ join.inl _ _ ≫ φ))
      · exact .inr ⟨ite_eq_left h, hψ i h⟩
      · exact .inl (ite_eq_right h)) (coslice.objEquiv.symm ⟨ψ, rfl⟩)
    rwa [← isColimitCocone_iff, ← isColimitCocone_iff, coslice.objEquiv_map_app_coe,
      Equiv.apply_symm_apply, Category.comp_id] at this
  refine (key (φ ≫ f) fun i hi ↦ ?_).1 ?_
  · have := hinit hi
    rwa [← yonedaEquiv_comp, Category.assoc, Category.assoc] at this
  · have h := (key φ fun _ h ↦ h).2 hφ
    have := PreservesCardinalSmallColimits.isColimit_map (f := f) κ hK (Category.id_comp _)
      ((isColimitCocone_iff_of_eq rfl).1 h)
    rwa [← isColimitCocone_comp_iff, Equiv.apply_symm_apply, Category.assoc] at this

end SSet
