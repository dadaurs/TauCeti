/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactConverse.Detection
public import TauCeti.AlgebraicTopology.Quasicategory.CompactConverse.SliceComparison
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join

/-!
# Detecting filtered colimits with compact generators

A comparison between cocones over a diagram relates the tests by mapping
out to the test on the edge between their apices. A family of compact
generators therefore detects filtered colimits, without compactness
assumptions on the diagram itself.
-/

public section

open CategoryTheory Simplicial MorphismProperty

universe w u

namespace SSet

variable {K C A : SSet.{u}} [Quasicategory C] {p : K ⟶ C}

/-- The second factor of a join includes by a right anodyne map whenever
it has a vertex whose inclusion is anodyne. -/
theorem join.rightAnodyneExtensions_inr_of_anodyneExtensions (K : SSet.{u})
    {v : Δ[0] ⟶ A} (hv : anodyneExtensions v) :
    rightAnodyneExtensions (join.inr K A) := by
  have := join.isIso_inr (L := A) (Subcomplex.not_nonempty_bot (X := K))
  rw [← Category.id_comp (join.inr K A), ← join.inr_map (⊥ : K.Subcomplex).ι (𝟙 A)]
  rw [cancel_left_of_respectsIso rightAnodyneExtensions.{u}]
  exact join.rightAnodyneExtensions_map_id _ hv

/-- For a family of cocones indexed by a simplicial set with an anodyne
vertex, testing restriction to any parameter at `x` is equivalent to testing
the corresponding restriction for the family of apices. -/
theorem comma.isWeakHomotopyEquivalence_map_join_iff {v : Δ[0] ⟶ A} (hv : anodyneExtensions v)
    {m : join K A ⟶ C} {q : join K Δ[0] ⟶ C} {i : A ⟶ C}
    (hi : join.inr K A ≫ m = i) {a : Δ[0] ⟶ A}
    (h : join.map (𝟙 K) a ≫ m = q) (x : C _⦋0⦌) :
    IsWeakHomotopyEquivalence (map (b := x) (join.map (𝟙 K) a) h) ↔
      IsWeakHomotopyEquivalence (map (b := x) (i := i) a rfl) := by
  have h' : join.inr K Δ[0] ≫ q = a ≫ i := by rw [← h, join.inr_map_assoc, hi]
  exact (isWeakHomotopyEquivalence_map_iff_of_comm (join.inr_map (𝟙 K) a).symm
    (isWeakHomotopyEquivalence_map_of_rightAnodyneExtensions
      (join.rightAnodyneExtensions_inr K) h' x)
    (isWeakHomotopyEquivalence_map_of_rightAnodyneExtensions
      (join.rightAnodyneExtensions_inr_of_anodyneExtensions K hv) hi x)).symm

/-- Suppose mapping out of `x` sends the source cocone to a colimit of spaces.
It does the same for the target cocone exactly when postcomposition along
the comparison on apices is invertible on mapping spaces out of `x`. -/
theorem coslice.isWeakHomotopyEquivalence_map_iff_isIso_restrictionClass
    {c d : (coslice p) _⦋0⦌} (e : Edge c d) (x : C _⦋0⦌)
    (hc : IsWeakHomotopyEquivalence (comma.map (b := x) (join.inl K Δ[0])
      (objEquiv c).property)) :
    IsWeakHomotopyEquivalence (comma.map (b := x) (join.inl K Δ[0]) (objEquiv d).property) ↔
      IsIso (slice.restrictionClass (p := yonedaEquiv.symm (e.map (π p)).edge)
        (stdSimplex.δ (0 : Fin 2)) rfl x) := by
  let m := (homEquiv (yonedaEquiv.symm e.edge)).val
  have hi : join.inr K Δ[1] ≫ m = yonedaEquiv.symm (e.map (π p)).edge := by
    rw [show m = _ from rfl, ← comp_π, yonedaEquiv_symm_comp, Edge.map_edge]
  have h₀ : join.map (𝟙 K) (stdSimplex.δ 1) ≫ m = (objEquiv c).val := by
    rw [show m = _ from rfl, ← homEquiv_comp_coe, stdSimplex.δ_comp_yonedaEquiv_symm,
      e.src_eq, objEquiv_apply]
  have h₁ : join.map (𝟙 K) (stdSimplex.δ 0) ≫ m = (objEquiv d).val := by
    rw [show m = _ from rfl, ← homEquiv_comp_coe, stdSimplex.δ_comp_yonedaEquiv_symm,
      e.tgt_eq, objEquiv_apply]
  have hv := rightAnodyneExtensions_le_anodyneExtensions _
    rightAnodyneExtensions.δ_one_zero.{u}
  have hd := (comma.isWeakHomotopyEquivalence_map_join_iff hv hi h₁ x).2
    (comma.isWeakHomotopyEquivalence_map_of_rightAnodyneExtensions
      rightAnodyneExtensions.δ_one_zero _ x)
  rw [slice.isIso_restrictionClass_δ_zero_iff, ← comma.isWeakHomotopyEquivalence_map_join_iff
    hv hi h₀ x]
  exact comma.isWeakHomotopyEquivalence_map_iff_of_comm
    (by rw [join.inl_map, join.inl_map]) hc hd

namespace GeneratesUnderCardinalFilteredColimits

variable {κ : Cardinal.{w}} {S : Set (C _⦋0⦌)} (hS : GeneratesUnderCardinalFilteredColimits S κ)
include hS

/-- If a colimit cocone is taken to a colimit by the representables
corepresented by every generator, those same tests detect all colimit
cocones on the diagram. -/
theorem isColimit_of_comma_map {c d : (coslice p) _⦋0⦌} (hc : coslice.IsColimit p c)
    (h : ∀ x ∈ S, IsWeakHomotopyEquivalence (comma.map (b := x) (join.inl K Δ[0])
      (coslice.objEquiv c).property))
    (h' : ∀ x ∈ S, IsWeakHomotopyEquivalence (comma.map (b := x) (join.inl K Δ[0])
      (coslice.objEquiv d).property)) : coslice.IsColimit p d := by
  obtain ⟨e⟩ := hc.nonempty_edge d
  refine (hc.isColimit_iff_isEquivalence_map_π e).2
    (hS.isEquivalence_of_isIso_restrictionClass _ fun x hx ↦ ?_)
  exact (coslice.isWeakHomotopyEquivalence_map_iff_isIso_restrictionClass e x
    (h x hx)).1 (h' x hx)

/-- Compact generators jointly detect small κ-filtered colimits. -/
theorem isColimit_iff_forall_isWeakHomotopyEquivalence_map [HasCardinalFilteredColimits C κ]
    (hc : ∀ x ∈ S, IsCardinalCompact x κ) [Small.{w} (Σ n : ℕ, K _⦋n⦌)] [K.IsCardinalFiltered κ]
    (d : (coslice p) _⦋0⦌) :
    coslice.IsColimit p d ↔ ∀ x ∈ S, IsWeakHomotopyEquivalence
      (comma.map (b := x) (join.inl K Δ[0]) (coslice.objEquiv d).property) := by
  have H {a : (coslice p) _⦋0⦌} (ha : coslice.IsColimit p a) (x) (hx : x ∈ S) :
      IsWeakHomotopyEquivalence (comma.map (b := x) (join.inl K Δ[0])
        (coslice.objEquiv a).property) := by
    have := hc x hx
    exact IsCardinalCompact.isWeakHomotopyEquivalence_map κ ha
  obtain ⟨c, h⟩ := HasCardinalFilteredColimits.exists_isColimit κ p
  exact ⟨H, hS.isColimit_of_comma_map h (H h)⟩

end GeneratesUnderCardinalFilteredColimits

end SSet
