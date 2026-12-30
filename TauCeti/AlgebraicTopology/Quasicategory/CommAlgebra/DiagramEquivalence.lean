/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidFamily
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Op
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberHom
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Sections
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence

/-!
# Equivalences of functors to commutative algebras

Let `q : C^⊗ ⟶ N(Fin_*)` be an inner fibration. A functor `Φ : Z ⟶ CAlg(C)` corresponds to a map
`N(Fin_*) × Z ⟶ C^⊗` over `N(Fin_*)`. We show that two functors are equivalent as soon as the
corresponding maps are naturally equivalent, where the natural equivalence is not required to lie
over `N(Fin_*)`. This holds since the identity functor of `Fin_*` has no nontrivial automorphisms.

## Main results

* `SSet.commAlgebras.equivalentFunctors_of_homEquiv`
* `SSet.commAlgebras.equivalentFunctors_of_toDiagram`: the case of the nerve of a category.
* `SSet.EquivalentFunctors.toDiagram`: the converse.

## References

* J. Lurie, *Higher Algebra*, §2.1.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  SSet.InfinityOperad

namespace SSet.commAlgebras

variable {X Z : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} [InnerFibration q]

omit [InnerFibration q] in
private lemma isEquivalence_of_map_ι {Y : SSet.{u}} {A : Y.Subcomplex} {P : Y _⦋0⦌ → Prop}
    (hA : A = Y.fullEnhancedSubcategory P) {x y : (A : SSet) _⦋0⦌} (e : Edge x y)
    (h : (e.map A.ι).IsEquivalence) : e.IsEquivalence := by
  subst hA
  exact (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff P e).1 h

omit [InnerFibration q] in
private lemma isEquivalence_of_map_fiber_ι {Y S : SSet.{u}} [Quasicategory Y] [Quasicategory S]
    {A : Y.Subcomplex} {r : Y ⟶ S} [InnerFibration r] {t : S _⦋0⦌} (hA : A = fiber r t)
    {x y : (A : SSet) _⦋0⦌} (e : Edge x y) (h : (e.map A.ι).IsEquivalence) : e.IsEquivalence := by
  subst hA
  exact (h.isCoCartesian r).isEquivalence_of_map_fiber_ι

/-- **Equivalences of functors to commutative algebras** are natural equivalences of the
corresponding maps `N(Fin_*) × Z ⟶ C^⊗`. -/
theorem equivalentFunctors_of_homEquiv {Φ Φ' : Z ⟶ commAlgebras q}
    (h : EquivalentFunctors (ihomOver.homEquiv (Φ ≫ (commAlgebras q).ι)).val
      (ihomOver.homEquiv (Φ' ≫ (commAlgebras q).ι)).val) : EquivalentFunctors Φ Φ' := by
  have : X.Quasicategory := quasicategory_of_innerFibration q
  obtain ⟨H, hH⟩ := h.exists_homotopy
  have hq (Φ : Z ⟶ commAlgebras q) : (ihomOver.homEquiv (Φ ≫ (commAlgebras q).ι)).val ≫ q =
      fst _ _ := (ihomOver.homEquiv _).property.trans (Category.comp_id _)
  let H' : Homotopy (fst (nerve FinPointed.{u}) Z) (fst _ Z) := .mk' (H.h ≫ q)
    (by rw [reassoc_of% H.h₀, hq]) (by rw [reassoc_of% H.h₁, hq])
  have hH' := homotopy_h_eq_fst_fst H' fun z ↦ by
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 ((hH ((FinPointed.mk 1).vertex, z)).map q)
    rw [Edge.map_edge, Homotopy.component_edge, Homotopy.component_edge, ← yonedaEquiv_comp,
      Category.assoc]
    rfl
  let g : nerve FinPointed.{u} ⊗ (Z ⊗ Δ[1]) ⟶ X := (α_ _ _ _).inv ≫ H.h
  have hg : g ≫ q = fst _ _ ≫ 𝟙 _ :=
    (Category.assoc _ _ _).trans ((congrArg ((α_ _ _ _).inv ≫ ·) hH').trans
      ((associator_inv_fst_fst _ _ _).trans (Category.comp_id _).symm))
  let W : Z ⊗ Δ[1] ⟶ ihomOver q (𝟙 _) := ihomOver.homEquiv.symm ⟨g, hg⟩
  have hW₀ : ι₀ ≫ W = Φ ≫ (commAlgebras q).ι := by
    refine ihomOver.homEquiv.injective (Subtype.ext ?_)
    rw [ihomOver.homEquiv_comp_coe, Equiv.apply_symm_apply]
    exact (whiskerLeft_ι₀_associator_inv_assoc _ _ _).trans H.h₀
  have hW₁ : ι₁ ≫ W = Φ' ≫ (commAlgebras q).ι := by
    refine ihomOver.homEquiv.injective (Subtype.ext ?_)
    rw [ihomOver.homEquiv_comp_coe, Equiv.apply_symm_apply]
    exact (whiskerLeft_ι₁_associator_inv_assoc _ _ _).trans H.h₁
  have hr : Subcomplex.range W ≤ commAlgebras q := by
    have h (Φ : Z ⟶ commAlgebras q) : Subcomplex.range (Φ ≫ (commAlgebras q).ι) ≤ commAlgebras q :=
      (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le
    have h₀ := h Φ
    have h₁ := h Φ'
    rw [← hW₀] at h₀
    rw [← hW₁] at h₁
    rw [commAlgebras_eq_fullEnhancedSubcategory] at h₀ h₁ ⊢
    exact (range_cylinder_le_fullEnhancedSubcategory_iff _ W).2 ⟨h₀, h₁⟩
  let W' : Z ⊗ Δ[1] ⟶ commAlgebras q := Subcomplex.lift W hr
  have hW' : W' ≫ (commAlgebras q).ι = W := Subcomplex.lift_ι _ _
  let K : Homotopy Φ Φ' := .mk' W'
    ((cancel_mono (commAlgebras q).ι).1 (by rw [Category.assoc, hW', hW₀]))
    ((cancel_mono (commAlgebras q).ι).1 (by rw [Category.assoc, hW', hW₁]))
  refine .of_homotopy K fun z ↦ isEquivalence_of_map_ι (commAlgebras_eq_fullEnhancedSubcategory q) _
    (isEquivalence_of_map_fiber_ι (ihomOver_eq_fiber _ _) _
      ((Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun k ↦ ?_))
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (hH (k, z))
  rw [Homotopy.component_edge, Edge.map_edge, Edge.map_edge, Edge.map_edge, Homotopy.component_edge]
  have hWι : W' ≫ (commAlgebras q).ι ≫ (ihomOver q (𝟙 _)).ι = MonoidalClosed.curry g := by
    rw [← Category.assoc, hW']
    exact ihomOver.homEquiv_symm_apply_ι _
  refine Eq.trans ?_ (congrArg (fun f : Z ⊗ Δ[1] ⟶ _ ↦ (evalAt k X).app _ (yonedaEquiv
    (lift (const z) (𝟙 Δ[1]) ≫ f))) hWι.symm)
  rw [yonedaEquiv_comp, yonedaEquiv_comp, evalAt_app_curry_app, NatTrans.comp_app_apply]
  exact congrArg (H.h.app _) rfl

/-- Equivalent functors to a functor quasicategory correspond to equivalent functors on the
product. -/
lemma _root_.SSet.EquivalentFunctors.uncurry {K W Y : SSet.{u}} [Quasicategory Y]
    {f g : W ⟶ (ihom K).obj Y} (h : EquivalentFunctors f g) :
    EquivalentFunctors (MonoidalClosed.uncurry f) (MonoidalClosed.uncurry g) := by
  obtain ⟨H, hH⟩ := h.exists_homotopy
  refine .of_homotopy H.uncurry fun ⟨k, z⟩ ↦ ?_
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 ((hH z).map (evalAt k Y))
  rw [Homotopy.component_edge, Edge.map_edge, Homotopy.component_edge, Homotopy.uncurry_h,
    ← yonedaEquiv_comp]
  rw [← MonoidalClosed.curry_uncurry H.h, MonoidalClosed.uncurry_curry, Category.assoc,
    curry_evalAt]
  rfl

/-- Equivalent functors to commutative algebras have equivalent diagrams. -/
theorem _root_.SSet.EquivalentFunctors.toDiagram {T : Type u} [SmallCategory T]
    {Φ Φ' : nerve T ⟶ commAlgebras q} (h : EquivalentFunctors Φ Φ') :
    EquivalentFunctors (toDiagram Φ) (toDiagram Φ') := by
  have : X.Quasicategory := quasicategory_of_innerFibration q
  rw [toDiagram_def, toDiagram_def, ihomOver.homEquiv_apply_coe, ihomOver.homEquiv_apply_coe,
    Category.assoc, Category.assoc]
  exact ((h.comp_right ((commAlgebras q).ι ≫ (ihomOver q (𝟙 _)).ι)).uncurry).comp_left _

/-- **Equivalences of functors to commutative algebras** on the nerve of a category are natural
equivalences of the corresponding diagrams. -/
theorem equivalentFunctors_of_toDiagram {T : Type u} [SmallCategory T]
    {Φ Φ' : nerve T ⟶ commAlgebras q} (h : EquivalentFunctors (toDiagram Φ) (toDiagram Φ')) :
    EquivalentFunctors Φ Φ' := by
  refine equivalentFunctors_of_homEquiv ?_
  have h' := h.comp_left (nerve.prodIso _ _).inv
  rw [toDiagram_def, toDiagram_def, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at h'
  exact h'

end SSet.commAlgebras

end
