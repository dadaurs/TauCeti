/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.MappingSpace
import TauCeti.AlgebraicTopology.Quasicategory.Spaces.HomotopyCategory
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Postcomposition with an equivalence on right mapping spaces

For an equivalence edge `g : y ⟶ z` in a quasicategory `X`, postcomposition induces a weak
homotopy equivalence `Hom^R_X(x, y) ⟶ Hom^R_X(x, z)` for every vertex `x`.
This allows the target of a right mapping space to be transported along an equivalence.

The mapping-space criterion for Cartesian edges over a point identifies the target projection
from composition triangles as a weak homotopy equivalence. The chosen postcomposition map
factors through this projection using a section of the source projection, which is a trivial
fibration. The result therefore applies to the existing `SSet.rightMappingSpace.postcomp`,
whose independence of the section up to homotopy is proved in
`SSet.rightMappingSpace.exists_homotopy_postcomp`.

Postcomposition commutes up to homotopy with maps of quasicategories
(`SSet.rightMappingSpace.exists_homotopy_map_postcomp`), so a map `F` which is an equivalence on the
mapping spaces concerned preserves and reflects the property that postcomposition with an edge is an
equivalence (`SSet.rightMappingSpace.isWeakHomotopyEquivalence_postcomp_map_iff`).

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.4.3, specialized to a point as base.
-/

public section

open CategoryTheory Simplicial

universe u

namespace SSet.rightMappingSpace

variable {X : SSet.{u}} [Quasicategory X] {y z : X _⦋0⦌}

/-- Postcomposition with an equivalence edge of a quasicategory is a weak homotopy equivalence
on every right mapping space. -/
theorem isWeakHomotopyEquivalence_postcomp (x : X _⦋0⦌) (g : Edge y z)
    (hg : g.IsEquivalence) : IsWeakHomotopyEquivalence (postcomp x g) := by
  obtain ⟨s, hs, he⟩ := exists_section_postcomp (x := x) g
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms (postcompSpace.rlp_src x g)
  rw [← he, isWeakHomotopyEquivalence_section_comp_iff _ s hs]
  exact (g.isEquivalence_iff_forall_isWeakHomotopyEquivalence_tgt).1 hg x

/-- Postcomposition on mapping spaces commutes with maps of quasicategories up to homotopy. -/
theorem exists_homotopy_map_postcomp {Y : SSet.{u}} [Quasicategory Y] (x : X _⦋0⦌) (g : Edge y z)
    (F : X ⟶ Y) : Nonempty (Homotopy (postcomp x g ≫ map x z F)
      (map x y F ≫ postcomp (F.app _ x) (g.map F))) := by
  obtain ⟨s, hs, ht⟩ := exists_section_postcomp (x := x) g
  obtain ⟨s', hs', ht'⟩ := exists_section_postcomp (x := F.app _ x) (g.map F)
  obtain ⟨H, -⟩ := exists_homotopy_of_rlp_monomorphisms
    (postcompSpace.rlp_src (F.app _ x) (g.map F))
    (s ≫ postcompSpace.map x g F) (map x y F ≫ s') (by
      rw [Category.assoc, Category.assoc, postcompSpace.map_src, reassoc_of% hs, hs',
        Category.comp_id])
  have hl : (s ≫ postcompSpace.map x g F) ≫ postcompSpace.tgt (F.app _ x) (g.map F) =
      postcomp x g ≫ map x z F := by
    rw [Category.assoc, postcompSpace.map_tgt, reassoc_of% ht]
  have hr : (map x y F ≫ s') ≫ postcompSpace.tgt (F.app _ x) (g.map F) =
      map x y F ≫ postcomp (F.app _ x) (g.map F) := by rw [Category.assoc, ht']
  rw [← hl, ← hr]
  exact ⟨H.postcomp _⟩

/-- Let `F` be a map of quasicategories which is an equivalence on the mapping spaces from `x` to
the endpoints of `g`. Then `g` induces an equivalence on mapping spaces out of `x` if and only if
its image induces one on mapping spaces out of the image of `x`. -/
theorem isWeakHomotopyEquivalence_postcomp_map_iff {Y : SSet.{u}} [Quasicategory Y] (x : X _⦋0⦌)
    (g : Edge y z) (F : X ⟶ Y) (hy : IsWeakHomotopyEquivalence (map x y F))
    (hz : IsWeakHomotopyEquivalence (map x z F)) :
    IsWeakHomotopyEquivalence (postcomp (F.app _ x) (g.map F)) ↔
      IsWeakHomotopyEquivalence (postcomp x g) := by
  obtain ⟨H⟩ := exists_homotopy_map_postcomp x g F
  let K (a b : X _⦋0⦌) : SpacesΔ.{u} := ⟨X.rightMappingSpace a b, inferInstance⟩
  let K' (a b : Y _⦋0⦌) : SpacesΔ.{u} := ⟨Y.rightMappingSpace a b, inferInstance⟩
  rw [← SpacesΔ.isIso_homotopyClass_iff (A := K x y) (B := K' _ _)] at hy
  rw [← SpacesΔ.isIso_homotopyClass_iff (A := K x z) (B := K' _ _)] at hz
  rw [← SpacesΔ.isIso_homotopyClass_iff (A := K' _ _) (B := K' _ _),
    ← SpacesΔ.isIso_homotopyClass_iff (A := K x y) (B := K x z)]
  have h := (SpacesΔ.homotopyClass_eq_iff (A := K x y) (B := K' (F.app _ x) (F.app _ z))).2 ⟨H⟩
  rw [SpacesΔ.homotopyClass_comp (A := K x y) (B := K x z) (C := K' _ _),
    SpacesΔ.homotopyClass_comp (A := K x y) (B := K' _ _) (C := K' _ _)] at h
  rw [← isIso_comp_right_iff _ (SpacesΔ.homotopyClass (A := K x z) (B := K' _ _) (map x z F)), h,
    isIso_comp_left_iff]

end SSet.rightMappingSpace
