/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactConverse.CommaFiber
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.DiagramTransport
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Pairing
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Cylinder

/-!
# Two tests for postcomposition by an edge

The left fibration corepresented by `x`, restricted to an edge, computes
postcomposition on maps out of `x`. Compare it with the restriction of
cones over the edge to its last vertex, by inserting the two degeneracies
of the edge into the corresponding slices.
-/

public section

open CategoryTheory Simplicial

universe u

namespace SSet

variable {A B C D E : SSet.{u}} [Quasicategory C]

namespace comma

/-- A right anodyne change of diagram induces a weak homotopy equivalence
on the comma simplicial sets at every vertex. -/
theorem isWeakHomotopyEquivalence_map_of_rightAnodyneExtensions
    {f : A ⟶ B} (hf : rightAnodyneExtensions f) {i : B ⟶ C} {i' : A ⟶ C}
    (h : f ≫ i = i') (x : C _⦋0⦌) : IsWeakHomotopyEquivalence (map (b := x) f h) :=
  (rightAnodyneExtensions_le_anodyneExtensions _
    (rightAnodyneExtensions_map x hf h)).isWeakHomotopyEquivalence

omit [Quasicategory C] in
/-- A commuting square of diagrams in which two parallel sides induce
weak equivalences on comma objects compares the tests on the other sides. -/
theorem isWeakHomotopyEquivalence_map_iff_of_comm {x : C _⦋0⦌}
    {a : A ⟶ B} {b : D ⟶ E} {f : A ⟶ D} {g : B ⟶ E}
    {i : A ⟶ C} {j : B ⟶ C} {k : D ⟶ C} {l : E ⟶ C}
    (h : f ≫ b = a ≫ g) {ha : a ≫ j = i} {hb : b ≫ l = k}
    {hf : f ≫ k = i} {hg : g ≫ l = j}
    (wa : IsWeakHomotopyEquivalence (map (b := x) a ha))
    (wb : IsWeakHomotopyEquivalence (map (b := x) b hb)) :
    IsWeakHomotopyEquivalence (map (b := x) f hf) ↔
      IsWeakHomotopyEquivalence (map (b := x) g hg) := by
  refine IsWeakHomotopyEquivalence.iff_of_comm ?_ wa wb
  rw [map_comp, map_comp]
  simp only [h]

end comma

namespace slice

private lemma isTerminalVertex_yonedaEquiv_of_const {p : Δ[0] ⟶ C}
    (u : Δ[0] ⟶ slice p) (x : C _⦋0⦌) (h : (homEquiv u).val = const x) :
    (slice p).IsTerminalVertex (yonedaEquiv u) := by
  rw [← isLimit_iff, isLimit_iff_isEquivalence_edge _ (stdSimplex.obj₀Equiv.symm 0)]
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).2 (Edge.isEquivalence_id x)
  rw [edge_edge, objEquiv_apply, Equiv.symm_apply_apply, h, comp_const, comp_const,
    yonedaEquiv_const_one]

private lemma inl_repeatFirst_eq_δ :
    join.inl Δ[0] Δ[1] ≫ join.repeatFirst.{u} = stdSimplex.δ 1 := by
  rw [join.inl_repeatFirst, stdSimplex.δ_one_eq_const]
  rfl

private lemma inr_lastCocone_eq_δ :
    join.inr Δ[1] Δ[0] ≫ join.lastCocone.{u} 1 = stdSimplex.δ 0 := by
  rw [join.lastCocone_inr, stdSimplex.δ_zero_eq_const]
  rfl

private lemma repeatFirst_δ_one :
    join.map (𝟙 Δ[0]) (stdSimplex.δ 1) ≫ join.repeatFirst.{u} =
      const (yonedaEquiv (stdSimplex.δ (1 : Fin 2))) := by
  refine join.hom_ext_stdSimplex ?_ ?_
  · rw [join.inl_map_assoc, Category.id_comp, inl_repeatFirst_eq_δ, comp_const,
      ← eq_const_yonedaEquiv]
  · rw [join.inr_map_assoc, join.inr_repeatFirst, Category.comp_id, comp_const,
      ← eq_const_yonedaEquiv]

private lemma lastCocone_δ_zero :
    join.map (stdSimplex.δ 0) (𝟙 Δ[0]) ≫ join.lastCocone.{u} 1 =
      const (yonedaEquiv (stdSimplex.δ (0 : Fin 2))) := by
  refine join.hom_ext_stdSimplex ?_ ?_
  · rw [join.inl_map_assoc, join.lastCocone_inl, Category.comp_id, comp_const,
      ← eq_const_yonedaEquiv]
  · rw [join.inr_map_assoc, Category.id_comp, inr_lastCocone_eq_δ, comp_const,
      ← eq_const_yonedaEquiv]

private lemma lastCocone_δ_one :
    join.map (stdSimplex.δ 1) (𝟙 Δ[0]) ≫ join.lastCocone.{u} 1 =
      join.map (𝟙 Δ[0]) (stdSimplex.δ 0) ≫ join.repeatFirst := by
  refine join.hom_ext_stdSimplex ?_ ?_
  · rw [join.inl_map_assoc, join.inl_map_assoc, join.lastCocone_inl, Category.comp_id,
      Category.id_comp, inl_repeatFirst_eq_δ]
  · rw [join.inr_map_assoc, join.inr_map_assoc, join.inr_repeatFirst, Category.comp_id,
      Category.id_comp, inr_lastCocone_eq_δ]

-- The first degeneracy of an edge gives a terminal cone over it.
private lemma isTerminalVertex_repeatFirst {p : Δ[1] ⟶ C} {u : Δ[0] ⟶ slice p}
    (hu : (homEquiv u).val = join.repeatFirst ≫ p) :
    (slice p).IsTerminalVertex (yonedaEquiv u) := by
  have hδ : leftAnodyneExtensions (stdSimplex.{u}.δ (1 : Fin 2)) := by
    rw [CosimplicialObject.δ, SimplexCategory.δ_one_eq_const]
    exact leftAnodyneExtensions_zero 0
  rw [← isTerminalVertex_iff_of_rlp_monomorphisms (rlp_map_of_leftAnodyneExtensions p hδ),
    ← yonedaEquiv_comp]
  apply isTerminalVertex_yonedaEquiv_of_const _ (p.app _ (yonedaEquiv (stdSimplex.δ 1)))
  rw [homEquiv_comp_map_coe, hu, Category.comp_id, ← Category.assoc, repeatFirst_δ_one, const_comp]

-- The second degeneracy gives a family of cones over the last vertex,
-- with terminal cone at the last vertex.
private lemma isTerminalVertex_lastCocone {p : Δ[1] ⟶ C}
    {v : Δ[1] ⟶ slice (stdSimplex.δ 0 ≫ p)}
    (hv : (homEquiv v).val = join.lastCocone 1 ≫ p) :
    (slice (stdSimplex.δ 0 ≫ p)).IsTerminalVertex (yonedaEquiv (stdSimplex.δ 0 ≫ v)) := by
  apply isTerminalVertex_yonedaEquiv_of_const _ (p.app _ (yonedaEquiv (stdSimplex.δ 0)))
  rw [homEquiv_comp_coe, hv, ← Category.assoc, lastCocone_δ_zero, const_comp]

/-- Restricting a cone over an edge to its target gives an isomorphism
of cone spaces at `x` precisely when the inclusion of the source fibre
into the total space of the left fibration over the edge is a weak equivalence. -/
theorem isIso_restrictionClass_δ_zero_iff (p : Δ[1] ⟶ C) (x : C _⦋0⦌) :
    IsIso (restrictionClass (p := p) (stdSimplex.δ (0 : Fin 2)) rfl x) ↔
      IsWeakHomotopyEquivalence
        (comma.map (b := x) (i := p) (stdSimplex.δ (1 : Fin 2)) rfl) := by
  let u : Δ[0] ⟶ slice p := homEquiv.symm
    ⟨join.repeatFirst ≫ p, by rw [← Category.assoc, join.inr_repeatFirst, Category.id_comp]⟩
  let v : Δ[1] ⟶ slice (stdSimplex.δ 0 ≫ p) := homEquiv.symm
    ⟨join.lastCocone 1 ≫ p, by rw [← Category.assoc, inr_lastCocone_eq_δ]⟩
  have hu : (homEquiv u).val = join.repeatFirst ≫ p := by simp only [u, Equiv.apply_symm_apply]
  have hv : (homEquiv v).val = join.lastCocone 1 ≫ p := by simp only [v, Equiv.apply_symm_apply]
  have huπ : u ≫ π p = stdSimplex.δ 1 ≫ p := by
    rw [comp_π, hu, ← Category.assoc, inl_repeatFirst_eq_δ]
  have hvπ : v ≫ π _ = p := by
    rw [comp_π, hv, ← Category.assoc, join.lastCocone_inl, Category.id_comp]
  let r : slice p ⟶ slice (stdSimplex.δ 0 ≫ p) := map (stdSimplex.δ 0) (𝟙 C) (by simp)
  have hr : r ≫ π _ = π p := by rw [show r = _ from rfl, map_π, Category.comp_id]
  have comm : stdSimplex.δ 1 ≫ v = u ≫ r := by
    apply hom_ext
    rw [homEquiv_comp_coe, hv, show r = _ from rfl, homEquiv_comp_map_coe, hu,
      Category.comp_id, ← Category.assoc, lastCocone_δ_one, Category.assoc]
  have wu : IsWeakHomotopyEquivalence (comma.map (b := x) u huπ) := by
    apply comma.isWeakHomotopyEquivalence_map_of_rightAnodyneExtensions
    rw [eq_const_yonedaEquiv u]
    exact (isTerminalVertex_repeatFirst hu).rightAnodyneExtensions_const
  have wv : IsWeakHomotopyEquivalence (comma.map (b := x) v hvπ) := by
    have w := comma.isWeakHomotopyEquivalence_map_of_rightAnodyneExtensions
      rightAnodyneExtensions.δ_one_zero (i := p) rfl x
    have : IsWeakHomotopyEquivalence (comma.map (b := x) (i := p) (stdSimplex.δ (0 : Fin 2)) rfl ≫
        comma.map v hvπ) := by
      rw [comma.map_comp]
      apply comma.isWeakHomotopyEquivalence_map_of_rightAnodyneExtensions
      rw [eq_const_yonedaEquiv (stdSimplex.δ 0 ≫ v)]
      exact (isTerminalVertex_lastCocone hv).rightAnodyneExtensions_const
    exact .of_precomp (comma.map (b := x) (i := p) (stdSimplex.δ (0 : Fin 2)) rfl) _
  rw [restrictionClass_def, SpacesΔ.isIso_homotopyClass_iff]
  exact (comma.isWeakHomotopyEquivalence_map_iff_fiber_map _ x r hr).symm.trans
    (comma.isWeakHomotopyEquivalence_map_iff_of_comm comm wu wv).symm

end slice

end SSet
