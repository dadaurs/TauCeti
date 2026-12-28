/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMapComparison

/-!
# Mapping spaces of a wide subcategory

Let a simplicial inclusion be determined by a composition-closed class
of edges. On two-sided mapping spaces the image of this inclusion is
the full simplicial subset cut out by that class on vertices.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet.mappingSpace

variable {X Y K : SSet.{u}} (x y : X _⦋0⦌)

lemma obj₀Equiv_family (f : K ⟶ X.mappingSpace x y) (k : K _⦋0⦌) :
    (obj₀Equiv (f.app _ k)).edge =
      yonedaEquiv (lift (𝟙 _) (const k) ≫ (familyEquiv x y f).val) := by
  rw [obj₀Equiv_apply_edge, familyEquiv_apply, ← ihomObj₀Equiv_app]
  rfl

instance mono_map (f : X ⟶ Y) [Mono f] : Mono (map x y f) where
  right_cancellation {K} a b e := by
    apply (familyEquiv x y).injective
    apply Subtype.ext
    apply (cancel_mono f).mp
    rw [← familyEquiv_map, ← familyEquiv_map, e]

lemma exists_map_iff (f : X ⟶ Y) [Mono f]
    (g : K ⟶ Y.mappingSpace (f.app _ x) (f.app _ y)) :
    (∃ p : K ⟶ X.mappingSpace x y, p ≫ map x y f = g) ↔
      ∃ u : Δ[1] ⊗ K ⟶ X, u ≫ f = (familyEquiv _ _ g).val := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, (familyEquiv_map x y f p).symm⟩
  · rintro ⟨u, hu⟩
    have h : HasEndpoints x y u := by
      constructor
      · apply (cancel_mono f).mp
        rw [Category.assoc, hu, const_comp]
        exact (familyEquiv _ _ g).property.1
      · apply (cancel_mono f).mp
        rw [Category.assoc, hu, const_comp]
        exact (familyEquiv _ _ g).property.2
    refine ⟨(familyEquiv x y).symm ⟨u, h⟩, (familyEquiv _ _).injective (Subtype.ext ?_)⟩
    rw [familyEquiv_map, Equiv.apply_symm_apply]
    exact hu

/-- The full subspace selected by a class of edges. -/
noncomputable def onEdges (W : Set (X _⦋1⦌)) : (X.mappingSpace x y : SSet).Subcomplex :=
  fullEnhancedSubcategory _ fun z ↦ (obj₀Equiv z).edge ∈ W

private lemma mem_vertical (f : X ⟶ Y)
    (s : Δ[1] ⊗ K ⟶ Y) (hs : HasEndpoints (f.app _ x) (f.app _ y) s)
    (i : (Δ[1] : SSet.{u}) _⦋0⦌) (k : K _⦋1⦌) :
    (lift (const i) (𝟙 K) ≫ s).app _ k ∈ (Subcomplex.range f).obj (op ⦋1⦌) := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [hs.1, ← const_comp]
    exact ⟨_, rfl⟩
  · rw [hs.2, ← const_comp]
    exact ⟨_, rfl⟩

private lemma mem_pair (f : X ⟶ Y)
    (hc : ∀ t : Y _⦋2⦌, Y.δ 2 t ∈ (Subcomplex.range f).obj (op ⦋1⦌) →
      Y.δ 0 t ∈ (Subcomplex.range f).obj (op ⦋1⦌) →
      Y.δ 1 t ∈ (Subcomplex.range f).obj (op ⦋1⦌))
    (g : K ⟶ Y.mappingSpace (f.app _ x) (f.app _ y))
    (hg : ∀ k : K _⦋0⦌, (obj₀Equiv (g.app _ k)).edge ∈ (Subcomplex.range f).obj (op ⦋1⦌))
    (a : (Δ[1] : SSet.{u}) _⦋1⦌) (k : K _⦋1⦌) :
    (familyEquiv _ _ g).val.app _ (a, k) ∈ (Subcomplex.range f).obj (op ⦋1⦌) := by
  let s := (familyEquiv _ _ g).val
  have t := ((Edge.CompStruct.compId (Edge.mk' a)).tensor (Edge.CompStruct.idComp
    (Edge.mk' k))).map s
  have hm := hc t.simplex
  rw [t.d₂, t.d₀, t.d₁] at hm
  simp only [Edge.map_edge, Edge.tensor_edge, Edge.mk'_edge] at hm
  rw [← const_app_one _ a, ← const_app_one _ k] at hm
  apply hm _ (mem_vertical x y f _ (familyEquiv _ _ g).property _ k)
  have h : Subcomplex.range (lift (𝟙 Δ[1]) (const (K.δ 1 k)) ≫ s) ≤ Subcomplex.range f := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, ← obj₀Equiv_family]
    exact hg _
  exact h _ ⟨a, rfl⟩

/-- For an inclusion determined by a composition-closed class of edges, a family
of arrows lifts if and only if each parameter vertex gives an arrow in the image. -/
lemma range_le_map_iff_of_wide (f : X ⟶ Y) [Mono f]
    (hw : wideSubcategory Y ((Subcomplex.range f).obj (op ⦋1⦌)) ≤ Subcomplex.range f)
    (hc : ∀ t : Y _⦋2⦌, Y.δ 2 t ∈ (Subcomplex.range f).obj (op ⦋1⦌) →
      Y.δ 0 t ∈ (Subcomplex.range f).obj (op ⦋1⦌) →
      Y.δ 1 t ∈ (Subcomplex.range f).obj (op ⦋1⦌))
    (g : K ⟶ Y.mappingSpace (f.app _ x) (f.app _ y)) :
    Subcomplex.range g ≤ Subcomplex.range (map x y f) ↔
      ∀ k : K _⦋0⦌, (obj₀Equiv (g.app _ k)).edge ∈ (Subcomplex.range f).obj (op ⦋1⦌) := by
  rw [← Subcomplex.exists_comp_eq_iff_range_le]
  constructor
  · rintro ⟨p, rfl⟩ k
    rw [NatTrans.comp_app_apply, obj₀Equiv_map_app, Edge.map_edge]
    exact ⟨_, rfl⟩
  · intro hg
    rw [exists_map_iff, Subcomplex.exists_comp_eq_iff_range_le]
    exact le_trans ((range_le_wideSubcategory_iff _).mpr fun ⟨a, k⟩ ↦
      mem_pair x y f hc g hg a k) hw

/-- On mapping spaces an inclusion determined by a composition-closed class
of edges cuts out a full subspace. -/
lemma range_map_of_wide (f : X ⟶ Y) [Mono f]
    (hw : wideSubcategory Y ((Subcomplex.range f).obj (op ⦋1⦌)) ≤ Subcomplex.range f)
    (hc : ∀ t : Y _⦋2⦌, Y.δ 2 t ∈ (Subcomplex.range f).obj (op ⦋1⦌) →
      Y.δ 0 t ∈ (Subcomplex.range f).obj (op ⦋1⦌) →
      Y.δ 1 t ∈ (Subcomplex.range f).obj (op ⦋1⦌)) :
    Subcomplex.range (map x y f) =
      onEdges (f.app _ x) (f.app _ y) ((Subcomplex.range f).obj (op ⦋1⦌)) := by
  apply le_antisymm
  · rw [onEdges, range_le_fullEnhancedSubcategory_iff]
    exact (range_le_map_iff_of_wide x y f hw hc _).mp le_rfl
  · let A := onEdges (f.app _ x) (f.app _ y) ((Subcomplex.range f).obj (op ⦋1⦌))
    have h : Subcomplex.range A.ι = A := Subfunctor.range_ι _
    refine h.ge.trans ((range_le_map_iff_of_wide x y f hw hc _).mpr ?_)
    exact (range_le_fullEnhancedSubcategory_iff _ A.ι).mp h.le

end SSet.mappingSpace
