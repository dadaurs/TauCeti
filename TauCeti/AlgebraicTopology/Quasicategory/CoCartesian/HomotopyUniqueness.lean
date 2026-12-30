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
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.CylinderBoundary

/-!
# Uniqueness of coCartesian homotopies

Let `p : X ⟶ S` be a coCartesian fibration. Two homotopies with the same source and the same image
in `S`, whose components are coCartesian, have equivalent targets, by an equivalence over `S`. In
contrast to `SSet.Homotopy.exists_isEquivalence_of_isCoCartesian`, the image in `S` may vary with
the point of the source.

## Main results

* `SSet.Homotopy.exists_of_isCoCartesian`
* `SSet.Homotopy.exists_of_isCoCartesian_of_whiskerRight_eq`: the relative version.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 3.1.2.1.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.Homotopy

open HomotopyCategory

variable {K X S : SSet.{u}}

/-- **Relative uniqueness of coCartesian homotopies.** Two homotopies with the same source and the
same image in `S`, whose components are coCartesian, have equivalent targets, by an equivalence over
`S` which is constant on every simplicial subset `K₀` on which the two homotopies agree. -/
theorem exists_of_isCoCartesian_of_whiskerRight_eq [S.Quasicategory] {p : X ⟶ S}
    [CoCartesianFibration p] {f g g' : K ⟶ X} (H : Homotopy f g) (H' : Homotopy f g')
    (h : H.h ≫ p = H'.h ≫ p) (hc : ∀ x, (H.component x).IsCoCartesian p)
    (hc' : ∀ x, (H'.component x).IsCoCartesian p) {K₀ : SSet.{u}} (i : K₀ ⟶ K) [Mono i]
    (hi : i ▷ _ ≫ H.h = i ▷ _ ≫ H'.h) :
    ∃ L : Homotopy g g', L.h ≫ p = fst _ _ ≫ g ≫ p ∧
      (∀ x, Edge.IsEquivalence (L.component x)) ∧ i ▷ _ ≫ L.h = fst _ _ ≫ i ≫ g := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  have hι₀ {Y : SSet.{u}} : (ι₀ : Y ⟶ _) ▷ Δ[1] ≫ fst Y Δ[1] ▷ Δ[1] = 𝟙 _ := by
    rw [← comp_whiskerRight, ι₀_fst, id_whiskerRight]
  have hι₁ {Y : SSet.{u}} : (ι₁ : Y ⟶ _) ▷ Δ[1] ≫ fst Y Δ[1] ▷ Δ[1] = 𝟙 _ := by
    rw [← comp_whiskerRight, ι₁_fst, id_whiskerRight]
  obtain ⟨H₀, hj₀, hj₁, hj₂⟩ := cylinderBoundary.exists_whiskerRight_desc (i := i) H.h H'.h
    (fst K₀ Δ[1] ▷ _ ≫ i ▷ _ ≫ H.h) (by rw [reassoc_of% hι₀]) (by rw [reassoc_of% hι₁, hi])
  have hv₀ := cylinderBoundary.inl_ι i
  have hv₁ := cylinderBoundary.inr_ι i
  have hv₂ := cylinderBoundary.side_ι i
  obtain ⟨W, hW, hW₀, hWp, hWc⟩ := CoCartesianFibration.exists_lift_homotopy_extension p
    (cylinderBoundary i).ι (fst K Δ[1] ≫ f) (fst K Δ[1] ▷ _ ≫ H.h ≫ p)
    (by rw [ι₀_comp_assoc, H.h₀_assoc, Category.assoc]) H₀
    (cylinderBoundary.hom_ext
      (by rw [← ι₀_comp_assoc, hj₀, H.h₀, reassoc_of% hv₀, ← Category.assoc, ι₀_fst,
        Category.id_comp])
      (by rw [← ι₀_comp_assoc, hj₁, H'.h₀, reassoc_of% hv₁, ← Category.assoc, ι₁_fst,
        Category.id_comp])
      (by rw [← ι₀_comp_assoc, hj₂, ι₀_comp_assoc, ι₀_comp_assoc, H.h₀, reassoc_of% hv₂,
        whiskerRight_fst_assoc]))
    (cylinderBoundary.whiskerRight_hom_ext
      (by rw [reassoc_of% hj₀, ← comp_whiskerRight_assoc, hv₀, reassoc_of% hι₀])
      (by rw [reassoc_of% hj₁, ← comp_whiskerRight_assoc, hv₁, reassoc_of% hι₁, h])
      (by rw [reassoc_of% hj₂, ← comp_whiskerRight_assoc (cylinderBoundary.side i), hv₂,
        ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, whiskerRight_fst]))
    (fun x ↦ by
      obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := cylinderBoundary.exists_app_zero_eq i x
      · refine (hc x).of_edge_eq ((H.component_edge x).trans ?_)
        rw [Edge.mk'_edge, ← hj₀, lift_whiskerRight_assoc, const_comp]
      · refine (hc' x).of_edge_eq ((H'.component_edge x).trans ?_)
        rw [Edge.mk'_edge, ← hj₁, lift_whiskerRight_assoc, const_comp])
  have hW₀' : ι₀ ▷ Δ[1] ≫ W = H.h := by
    rw [← hv₀, comp_whiskerRight_assoc, hW, hj₀]
  have hW₁' : ι₁ ▷ Δ[1] ≫ W = H'.h := by
    rw [← hv₁, comp_whiskerRight_assoc, hW, hj₁]
  have hW₂' : (i ▷ Δ[1]) ▷ Δ[1] ≫ W = fst K₀ Δ[1] ▷ _ ≫ i ▷ _ ≫ H.h := by
    have hv : (i ▷ Δ[1]) ▷ Δ[1] = cylinderBoundary.side i ▷ _ ≫ (cylinderBoundary i).ι ▷ Δ[1] := by
      rw [← comp_whiskerRight, hv₂]
    rw [hv, Category.assoc, hW, hj₂]
  let V : Homotopy (fst K Δ[1] ≫ f) (ι₁ ≫ W) := .mk' W hW₀ rfl
  let L : Homotopy g g' := .mk' (ι₁ ≫ W) (by rw [← ι₁_comp_assoc, hW₀', H.h₁])
    (by rw [← ι₁_comp_assoc, hW₁', H'.h₁])
  have hL : L.h ≫ p = fst _ _ ≫ g ≫ p := by
    rw [mk'_h, Category.assoc, hWp, ι₁_comp_assoc, H.h₁_assoc]
  refine ⟨L, hL, fun x ↦ ?_, ?_⟩
  swap
  · rw [mk'_h, ← ι₁_comp_assoc, hW₂', ι₁_comp_assoc, ι₁_comp_assoc, H.h₁]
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

/-- **Inverse homotopies.** An equivalence `f ⟶ g` over `S` has an inverse, which can be chosen
constant on a simplicial subset `K₀` on which the given equivalence is constant. -/
theorem exists_symm_of_whiskerRight_eq [S.Quasicategory] {p : X ⟶ S} [CoCartesianFibration p]
    {f g : K ⟶ X} (H : Homotopy f g) (h : H.h ≫ p = fst _ _ ≫ f ≫ p)
    (hc : ∀ x, Edge.IsEquivalence (H.component x)) {K₀ : SSet.{u}} (i : K₀ ⟶ K) [Mono i]
    (hi : i ▷ _ ≫ H.h = fst _ _ ≫ i ≫ f) :
    ∃ L : Homotopy g f, L.h ≫ p = fst _ _ ≫ g ≫ p ∧
      (∀ x, Edge.IsEquivalence (L.component x)) ∧ i ▷ _ ≫ L.h = fst _ _ ≫ i ≫ g := by
  let H' : Homotopy f f := .mk' (fst _ _ ≫ f) (by rw [← Category.assoc, ι₀_fst, Category.id_comp])
    (by rw [← Category.assoc, ι₁_fst, Category.id_comp])
  have : X.Quasicategory := quasicategory_of_innerFibration p
  refine exists_of_isCoCartesian_of_whiskerRight_eq (p := p) H H'
    (h.trans (Category.assoc _ _ _).symm)
    (fun x ↦ (hc x).isCoCartesian p) (fun x ↦ ?_) i (hi.trans (whiskerRight_fst_assoc _ _ _).symm)
  rw [component_eq_id H' rfl]
  exact (Edge.isEquivalence_id _).isCoCartesian p

/-- **Uniqueness of coCartesian homotopies.** -/
theorem exists_of_isCoCartesian [S.Quasicategory] {p : X ⟶ S} [CoCartesianFibration p]
    {f g g' : K ⟶ X} (H : Homotopy f g) (H' : Homotopy f g') (h : H.h ≫ p = H'.h ≫ p)
    (hc : ∀ x, (H.component x).IsCoCartesian p) (hc' : ∀ x, (H'.component x).IsCoCartesian p) :
    ∃ L : Homotopy g g', L.h ≫ p = fst _ _ ≫ g ≫ p ∧ ∀ x, Edge.IsEquivalence (L.component x) := by
  obtain ⟨L, hL, hL', -⟩ := exists_of_isCoCartesian_of_whiskerRight_eq H H' h hc hc'
    (⊥ : K.Subcomplex).ι (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _
      fun y ↦ y.1.property.elim))
  exact ⟨L, hL, hL'⟩

end SSet.Homotopy
