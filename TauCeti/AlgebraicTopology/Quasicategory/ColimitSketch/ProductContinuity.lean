/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Opposite
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.ProductMonoid
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Nerve.Cone
public import TauCeti.CategoryTheory.Limits.PartialProduct

/-!
# Products as functors on colimit sketches

Let `C` be a category with finite products and let `W` be a class of cones in the nerve of `Cᵒᵖ`.
Suppose that `W` is preserved by the functors `T ↦ ∏ j, T j` in which one factor varies and the
others are constant. Then the product, as a functor of several variables, takes the distinguished
cocones of the sketch `SSet.ColimitSketch.pi` to distinguished cocones.

## Main definitions

* `TauCeti.nerveProductOp C S`: the product `Cᵒᵖ ^ S ⟶ Cᵒᵖ`, for the opposite of the nerve.

## Main results

* `SSet.ColimitSketch.ofCones_rel_comp`: functors which preserve distinguished cones induce maps of
  sketches.
* `TauCeti.ofCones_rel_nerveProductOp`: the product takes distinguished cocones to distinguished
  cocones.

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w v u

open CategoryTheory Opposite Simplicial SSet

namespace SSet.ColimitSketch

variable {K L : SSet.{w + 1}} {W : ConeClass K} {W' : ConeClass L}

/-- A functor which takes distinguished cones to distinguished cones takes the distinguished cocones
in the opposite to distinguished cocones. -/
lemma ofCones_rel_comp (g : K ⟶ L)
    (hg : ∀ ⦃J : SSet.{w + 1}⦄ (q : J ⟶ K), ∀ e ∈ W q, ∃ q' : J ⟶ L, ∃ e' ∈ W' q',
      (slice.objEquiv e').val = (slice.objEquiv e).val ≫ g)
    {i : SSet.{w}} {φ : join (smallShape.{w, w + 1} i) Δ[0] ⟶ K.op}
    (h : (ofCones W).rel i φ) : (ofCones W').rel i (φ ≫ opFunctor.map g) := by
  obtain ⟨J, q, e, he, t, rfl⟩ := h
  obtain ⟨q', e', he', h⟩ := hg q e he
  refine ⟨J, q', e', he', t, ?_⟩
  have h' : (coslice.objEquiv (slice.opCocone e')).val =
      (coslice.objEquiv (slice.opCocone e)).val ≫ opFunctor.map g := by
    rw [slice.objEquiv_opCocone_coe, slice.objEquiv_opCocone_coe, h, opFunctor.map_comp]
    simp only [Category.assoc]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h'.symm)

end SSet.ColimitSketch

namespace CategoryTheory.nerve

open Limits

variable {A C D : Type u} [Category.{v} A] [Category.{v} C] [Category.{v} D]

/-- The image of the cone given by `s` under a functor `H` is the cone given by a cone `s'` whose
diagram, cone point and legs are the images of those of `s`. -/
lemma objEquiv_coneVertex_comp {G : A ⥤ C} (s : Cone G) (H : C ⥤ D) {G' : A ⥤ D} (s' : Cone G')
    (hG : G' = G ⋙ H) (hpt : s'.pt = H.obj s.pt)
    (hπ : ∀ a, HEq (s'.π.app a) (H.map (s.π.app a))) :
    (slice.objEquiv (coneVertex s')).val = (slice.objEquiv (coneVertex s)).val ≫ nerveMap H := by
  subst hG
  obtain ⟨X, π⟩ := s'
  dsimp at hpt
  subst hpt
  have h : (slice.map (𝟙 _) (nerveMap H) (Category.id_comp _)).app _ (coneVertex s) =
      coneVertex (⟨_, π⟩ : Cone (G ⋙ H)) := by
    refine eq_coneVertex (G := G ⋙ H) ⟨_, π⟩ _ ?_ fun a ↦ ?_
    · refine (ConcreteCategory.congr_hom (congr_app (slice.map_π (𝟙 _) (nerveMap H)
        (Category.id_comp (nerveMap G ≫ nerveMap H))) (op ⦋0⦌)) (coneVertex s)).trans ?_
      exact (congrArg _ (π_app_coneVertex s)).trans (H.mapComposableArrows_obj_mk₀ s.pt)
    · refine (slice.leg_map_edge _ _ _ _).trans ?_
      rw [Edge.map_edge]
      refine (congrArg _ (leg_coneVertex_edge s a)).trans ?_
      rw [eq_of_heq (hπ a)]
      exact H.mapComposableArrows_obj_mk₁ (s.π.app a)
  refine (congrArg (fun c ↦ (slice.objEquiv c).val) h.symm).trans
    ((slice.objEquiv_map_app_coe (𝟙 _) (nerveMap H) (Category.id_comp _) (coneVertex s)).trans ?_)
  rw [join.map_id, Category.id_comp]

end CategoryTheory.nerve

namespace TauCeti

section

variable (C : Type u) [Category.{v} C] [Limits.HasFiniteProducts C] (S : Type) [Finite S]

/-- The product of a finite family, as a functor on the opposite of the nerve of the opposite
category. -/
@[expose]
noncomputable def nerveProductOp :
    (piObj fun _ : S ↦ (nerve Cᵒᵖ).op) ⟶ (nerve Cᵒᵖ).op :=
  piObj.map (fun _ : S ↦ (nerve.opOpIso C).inv) ≫ nerveProduct C S ≫ (nerve.opOpIso C).hom

end

variable {C : Type u} [Category.{v} C] {S : Type}

/-- The identification of a category with its double opposite commutes with products. -/
lemma lift_opOpIso_nerveProductOp [Limits.HasFiniteProducts C] [Finite S] {A : SSet}
    (g : S → (A ⟶ nerve C)) :
    piObj.lift (fun i ↦ g i ≫ (nerve.opOpIso C).hom) ≫ nerveProductOp C S =
      piObj.lift g ≫ nerveProduct C S ≫ (nerve.opOpIso C).hom := by
  have h : piObj.lift (fun i ↦ g i ≫ (nerve.opOpIso C).hom) ≫
      piObj.map (fun _ : S ↦ (nerve.opOpIso C).inv) = piObj.lift g :=
    piObj.hom_ext fun i ↦ by
      refine Eq.trans (b := (g i ≫ (nerve.opOpIso C).hom) ≫ (nerve.opOpIso C).inv) rfl ?_
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
  rw [nerveProductOp, reassoc_of% h]

/-- The value of the product at a family of objects. -/
lemma nerveProductOp_app_vertex [Limits.HasFiniteProducts C] [Finite S] (T : S → C) :
    (nerveProductOp C S).app (op ⦋0⦌) (fun i ↦ opObjEquiv.symm (nerveEquiv.symm (op (T i)))) =
      opObjEquiv.symm (nerveEquiv.symm (op (∏ᶜ T))) := by
  have h (x : C) : (nerve.opOpIso C).inv.app (op ⦋0⦌) (opObjEquiv.symm (nerveEquiv.symm (op x))) =
      nerveEquiv.symm x := by
    rw [← nerve.opOpIso_hom_app_nerveEquiv_symm]
    exact (nerve.opOpIso C).hom_inv_id_app_apply (op ⦋0⦌) (nerveEquiv.symm x)
  rw [← nerve.opOpIso_hom_app_nerveEquiv_symm, ← nerveProduct_app_nerveEquiv_symm]
  exact congrArg (fun x ↦ (nerve.opOpIso C).hom.app _ ((nerveProduct C S).app _ x))
    (funext fun i ↦ h (T i))

/-- **Products preserve distinguished cocones in each variable.** -/
theorem ofCones_rel_nerveProductOp {C : Type (w + 1)} [Category.{w} C] [Limits.HasFiniteProducts C]
    [Finite S] [DecidableEq S] {W : ConeClass (nerve Cᵒᵖ)}
    (hW : ∀ (R : S → C) (j : S) ⦃J : SSet.{w + 1}⦄ (q : J ⟶ nerve Cᵒᵖ), ∀ e ∈ W q,
      ∃ q' : J ⟶ nerve Cᵒᵖ, ∃ e' ∈ W q', (slice.objEquiv e').val =
        (slice.objEquiv e).val ≫ nerveMap (partialProduct R j).op)
    {i : SSet.{w}}
    {φ : join (smallShape.{w, w + 1} i) Δ[0] ⟶ piObj fun _ : S ↦ (nerve Cᵒᵖ).op}
    (h : (ColimitSketch.pi fun _ : S ↦ ColimitSketch.ofCones W).rel i φ) :
    (ColimitSketch.ofCones W).rel i (φ ≫ nerveProductOp C S) := by
  obtain ⟨j, hj, hj'⟩ := h
  have hR (j' : S) : ∃ r : C, j' ≠ j → φ ≫ piObj.proj _ j' =
      const ((nerve.opOpIso C).hom.app _ (nerve.objEquiv.symm (nerveEquiv.symm r))) := by
    by_cases h : j' = j
    · exact ⟨⊤_ C, fun h' ↦ (h' h).elim⟩
    · obtain ⟨x, hx⟩ := hj' j' h
      refine ⟨nerveEquiv (nerve.objEquiv ((nerve.opOpIso C).inv.app _ x)), fun _ ↦
        hx.trans (congrArg const ?_)⟩
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact ((nerve.opOpIso C).inv_hom_id_app_apply _ x).symm
  choose R hR using hR
  let ψ := (φ ≫ piObj.proj _ j) ≫ (nerve.opOpIso C).inv
  have h₁ : φ = piObj.lift fun k ↦ (ψ ≫ nerveMap (updateConst R j k)) ≫ (nerve.opOpIso C).hom := by
    refine piObj.hom_ext fun k ↦ ?_
    change φ ≫ piObj.proj _ k = (ψ ≫ nerveMap (updateConst R j k)) ≫ (nerve.opOpIso C).hom
    by_cases h : k = j
    · subst h
      have h' : nerveMap (updateConst R k k) = 𝟙 (nerve C) := by
        rw [updateConst_self]
        rfl
      rw [h', Category.comp_id, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · refine (hR k h).trans ?_
      rw [updateConst_of_ne R h, nerveMap_const]
      exact (const_comp (X := join (smallShape.{w, w + 1} i) Δ[0]) (Y := nerve C)
        (nerve.objEquiv.symm (nerveEquiv.symm (R k))) (nerve.opOpIso.{w, w + 1} C).hom).symm
  have h₂ : φ ≫ nerveProductOp C S =
      (φ ≫ piObj.proj _ j) ≫ opFunctor.map (nerveMap (partialProduct R j).op) := by
    have h₃ : piObj.lift (fun k ↦ ψ ≫ nerveMap (updateConst R j k)) =
        ψ ≫ piObj.lift fun k ↦ nerveMap (updateConst R j k) := rfl
    refine (congrArg (· ≫ _) h₁).trans ((lift_opOpIso_nerveProductOp _).trans ?_)
    rw [h₃, Category.assoc, ← Category.assoc (piObj.lift _), lift_nerveProduct,
      nerve.opOpIso_hom_naturality]
    rw [← Category.assoc, Category.assoc (φ ≫ _), Iso.inv_hom_id, Category.comp_id]
    rfl
  exact (congrArg _ h₂).mpr (ColimitSketch.ofCones_rel_comp _ (hW R j) hj)

end TauCeti

end
