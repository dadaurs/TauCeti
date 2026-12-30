/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module



public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Core
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalRestriction

/-!
# Uniqueness of coCartesian homotopies

Let `p : X ⟶ S` be a coCartesian fibration. Two homotopies with the same source and the same image
in `S`, whose components are coCartesian, have equivalent targets, by an equivalence over `S`. In
contrast to `SSet.Homotopy.exists_isEquivalence_of_isCoCartesian`, the image in `S` may vary with
the point of the source.

## Main results

* `SSet.Homotopy.exists_of_isCoCartesian`

## References

* J. Lurie, *Higher Topos Theory*, Proposition 3.1.2.1.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.Homotopy

open HomotopyCategory

variable {K X S : SSet.{u}}

/-- **Uniqueness of coCartesian homotopies.** -/
theorem exists_of_isCoCartesian [S.Quasicategory] {p : X ⟶ S} [CoCartesianFibration p]
    {f g g' : K ⟶ X} (H : Homotopy f g) (H' : Homotopy f g') (h : H.h ≫ p = H'.h ≫ p)
    (hc : ∀ x, (H.component x).IsCoCartesian p) (hc' : ∀ x, (H'.component x).IsCoCartesian p) :
    ∃ L : Homotopy g g', L.h ≫ p = fst _ _ ≫ g ≫ p ∧ ∀ x, Edge.IsEquivalence (L.component x) := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  let v : ULift.{u} Bool → (Δ[1] : SSet.{u}) _⦋0⦌ :=
    fun b ↦ stdSimplex.obj₀Equiv.symm (bif b.down then 1 else 0)
  have hv : Function.Injective v := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ h
    · rfl
    · exact absurd (stdSimplex.obj₀Equiv.symm.injective h) (by simp)
    · exact absurd (stdSimplex.obj₀Equiv.symm.injective h) (by simp)
    · rfl
  have := mono_points hv
  have : Mono (K ◁ points v) := by
    have (n : SimplexCategoryᵒᵖ) : Mono ((K ◁ points v).app n) := by
      refine (mono_iff_injective _).2 fun a b h ↦ Prod.ext (Prod.mk.inj h).1 ?_
      exact (mono_iff_injective ((points v).app n)).1 inferInstance (Prod.mk.inj h).2
    exact NatTrans.mono_of_mono_app _
  let D : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)
  let H₀ : (K ⊗ D) ⊗ Δ[1] ⟶ X :=
    { app n := ↾fun x ↦ bif x.1.2.down then H'.h.app n (x.1.1, x.2) else H.h.app n (x.1.1, x.2)
      naturality n m a := by
        ext ⟨⟨x, ⟨_ | _⟩⟩, t⟩
        · exact ConcreteCategory.congr_hom (H.h.naturality a)
            ((x, t) : (K ⊗ Δ[1] : SSet.{u}).obj n)
        · exact ConcreteCategory.congr_hom (H'.h.naturality a)
            ((x, t) : (K ⊗ Δ[1] : SSet.{u}).obj n) }
  let j (b : Bool) : K ⟶ K ⊗ D := lift (𝟙 _) { app _ := ↾fun _ ↦ .up b }
  have hj₀ : j false ▷ Δ[1] ≫ H₀ = H.h := rfl
  have hj₁ : j true ▷ Δ[1] ≫ H₀ = H'.h := rfl
  have hv₀ : j false ≫ K ◁ points v = ι₀ := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    exact Prod.ext rfl (points_app v n _)
  have hv₁ : j true ≫ K ◁ points v = ι₁ := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    exact Prod.ext rfl (points_app v n _)
  have hD {Y : SSet.{u}} {a b : (K ⊗ D) ⊗ Δ[1] ⟶ Y} (h₀ : j false ▷ Δ[1] ≫ a = j false ▷ Δ[1] ≫ b)
      (h₁ : j true ▷ Δ[1] ≫ a = j true ▷ Δ[1] ≫ b) : a = b := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨⟨x, ⟨_ | _⟩⟩, t⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ n)
        ((x, t) : (K ⊗ Δ[1] : SSet.{u}).obj n)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n)
        ((x, t) : (K ⊗ Δ[1] : SSet.{u}).obj n)
  have hD' {Y : SSet.{u}} {a b : K ⊗ D ⟶ Y} (h₀ : j false ≫ a = j false ≫ b)
      (h₁ : j true ≫ a = j true ≫ b) : a = b := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨x, ⟨_ | _⟩⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ n) x
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) x
  obtain ⟨W, hW, hW₀, hWp, hWc⟩ := CoCartesianFibration.exists_lift_homotopy_extension p
    (K ◁ points v) (fst K Δ[1] ≫ f) (fst K Δ[1] ▷ _ ≫ H.h ≫ p)
    (by rw [ι₀_comp_assoc, H.h₀_assoc, Category.assoc]) H₀
    (hD' (by rw [← ι₀_comp_assoc, hj₀, H.h₀, reassoc_of% hv₀, ← Category.assoc, ι₀_fst,
        Category.id_comp])
      (by rw [← ι₀_comp_assoc, hj₁, H'.h₀, reassoc_of% hv₁, ← Category.assoc, ι₁_fst,
        Category.id_comp]))
    (hD (by
      rw [reassoc_of% hj₀, ← comp_whiskerRight_assoc, hv₀, ← comp_whiskerRight_assoc, ι₀_fst,
        id_whiskerRight, Category.id_comp]) (by
      rw [reassoc_of% hj₁, ← comp_whiskerRight_assoc, hv₁, ← comp_whiskerRight_assoc, ι₁_fst,
        id_whiskerRight, Category.id_comp, h]))
    (by
      rintro ⟨x, ⟨_ | _⟩⟩
      · exact (hc x).of_edge_eq (H.component_edge x)
      · exact (hc' x).of_edge_eq (H'.component_edge x))
  have hW₀' : ι₀ ▷ Δ[1] ≫ W = H.h := by
    rw [← hv₀, comp_whiskerRight_assoc, hW, hj₀]
  have hW₁' : ι₁ ▷ Δ[1] ≫ W = H'.h := by
    rw [← hv₁, comp_whiskerRight_assoc, hW, hj₁]
  let V : Homotopy (fst K Δ[1] ≫ f) (ι₁ ≫ W) := .mk' W hW₀ rfl
  let L : Homotopy g g' := .mk' (ι₁ ≫ W) (by rw [← ι₁_comp_assoc, hW₀', H.h₁])
    (by rw [← ι₁_comp_assoc, hW₁', H'.h₁])
  have hL : L.h ≫ p = fst _ _ ≫ g ≫ p := by
    rw [mk'_h, Category.assoc, hWp, ι₁_comp_assoc, H.h₁_assoc]
  refine ⟨L, hL, fun x ↦ ?_⟩
  let e : Edge (X := K ⊗ Δ[1]) (x, stdSimplex.obj₀Equiv.symm 0) (x, stdSimplex.obj₀Equiv.symm 1) :=
    (Homotopy.mk' (f := ι₀) (g := ι₁) (𝟙 (K ⊗ Δ[1])) rfl rfl).component x
  have hem {Y : SSet.{u}} (r : K ⊗ Δ[1] ⟶ Y) :
      (e.map r).edge = yonedaEquiv (lift (const x) (𝟙 _) ≫ r) := by
    have : e.edge = yonedaEquiv (lift (const x) (𝟙 _)) :=
      (component_edge _ x).trans (by rw [mk'_h, Category.comp_id])
    rw [Edge.map_edge, this, yonedaEquiv_comp]
  have hn := V.homMk_component_naturality e
  have h₀ : (V.component (x, stdSimplex.obj₀Equiv.symm 0)).IsCoCartesian p :=
    (hWc _).of_edge_eq (V.component_edge _).symm
  have h₁ : (V.component (x, stdSimplex.obj₀Equiv.symm 1)).IsCoCartesian p :=
    (hWc _).of_edge_eq (V.component_edge _).symm
  have he : (e.map (fst K Δ[1] ≫ f)).IsEquivalence := by
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id (f.app _ x))
    rw [hem, lift_fst_assoc, const_comp, Edge.id_edge, σ_zero_eq_yonedaEquiv_const]
  obtain ⟨k, hk⟩ := homMk_surjective (homMk (e.map (fst K Δ[1] ≫ f)) ≫
    homMk (V.component (x, stdSimplex.obj₀Equiv.symm 1)))
  obtain ⟨c₁⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hk.symm
  obtain ⟨c₂⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 (hn.symm.trans hk.symm)
  have hw := h₀.right_of_compStruct ((he.isCoCartesian p).of_compStruct h₁ c₁) c₂
  have hee : (e.map (ι₁ ≫ W)).edge = (L.component x).edge := by
    rw [hem, component_edge, mk'_h]
  refine (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map _ p).2
    ⟨hw.of_edge_eq hee, ?_⟩
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id (p.app _ (g.app _ x)))
  rw [Edge.map_edge, component_edge, ← yonedaEquiv_comp, Category.assoc, hL, lift_fst_assoc,
    const_comp, Edge.id_edge, σ_zero_eq_yonedaEquiv_const, NatTrans.comp_app_apply]

end SSet.Homotopy
