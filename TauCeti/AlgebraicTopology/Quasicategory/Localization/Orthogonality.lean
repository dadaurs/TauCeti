/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization.LocalObjects
public import Mathlib.Order.GaloisConnection.Basic

/-!
# Orthogonality between markings and subcomplexes

Mapping into a subcomplex's vertices selects a class of test edges in the
ambient quasicategory. This is adjoint, with reversed order, to constructing
the full subquasicategory of local objects.
-/

public section

open CategoryTheory Simplicial

universe u

namespace SSet

variable {X : SSet.{u}} [X.Quasicategory]

/-- Edges orthogonal to all vertices of a subcomplex. -/
@[expose]
def localEquivalences (A : X.Subcomplex) : Set (X _⦋1⦌) :=
  {w | ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.edge = w →
    ∀ z ∈ A.obj (.op ⦋0⦌), IsWeakHomotopyEquivalence (rightMappingSpace.precomp z e)}

theorem le_localObjects_iff (W : Set (X _⦋1⦌)) (A : X.Subcomplex) :
    A ≤ localObjects W ↔ W ⊆ localEquivalences A := by
  rw [localObjects, le_fullEnhancedSubcategory_iff]
  exact ⟨fun h _ hw _ _ e he z hz ↦ h z hz e (he.symm ▸ hw),
    fun h z hz _ _ e he ↦ h he e rfl z hz⟩

/-- The Galois connection of mapping-space orthogonality. -/
theorem locality_gc (X : SSet.{u}) [X.Quasicategory] :
    GaloisConnection (fun W : Set (X _⦋1⦌) ↦ OrderDual.toDual (localObjects W))
      (fun A ↦ localEquivalences (OrderDual.ofDual A)) :=
  fun W A ↦ le_localObjects_iff W (OrderDual.ofDual A)

@[simp]
theorem localObjects_empty :
    localObjects (∅ : Set (X _⦋1⦌)) = ⊤ :=
  top_unique ((le_localObjects_iff _ _).2 (Set.empty_subset _))

theorem localObjects_union (W W' : Set (X _⦋1⦌)) :
    localObjects (W ∪ W') = localObjects W ⊓ localObjects W' :=
  (locality_gc X).l_sup

theorem localObjects_iUnion {ι : Type*} (W : ι → Set (X _⦋1⦌)) :
    localObjects (⋃ i, W i) = ⨅ i, localObjects (W i) :=
  (locality_gc X).l_iSup (f := W)

/-- Enlarging a marking to all local equivalences does not change locality. -/
@[simp]
theorem localObjects_localEquivalences (W : Set (X _⦋1⦌)) :
    localObjects (localEquivalences (localObjects W)) = localObjects W :=
  (locality_gc X).l_u_l_eq_l W

@[simp]
theorem localEquivalences_localObjects (A : X.Subcomplex) :
    localEquivalences (localObjects (localEquivalences A)) = localEquivalences A :=
  (locality_gc X).u_l_u_eq_u (OrderDual.toDual A)

end SSet

namespace CategoryTheory.Bicategory.Adjunction

open SSet

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)

include adj

/-- For an adjunction the double orthogonal of all inverted edges is
exactly the class of inverted edges, without assuming full faithfulness. -/
theorem localEquivalences_invertedEdges :
    localEquivalences (localObjects (invertedEdges F.hom)) = invertedEdges F.hom := by
  refine Set.Subset.antisymm ?_ ((le_localObjects_iff _ _).mp le_rfl)
  exact fun w hw ↦ (adj.mem_invertedEdges_iff_forall_isLocalObject (Edge.mk' w)).mpr
    fun z hz ↦ hw (Edge.mk' w) rfl z ((mem_localObjects_obj_zero_iff _).mpr hz)

/-- In a reflective localization the double orthogonal of the marking
is precisely its saturation by the localization. -/
theorem localEquivalences_of_isLocalization {W : Set (C.obj _⦋1⦌)}
    (h : IsLocalization F.hom W) :
    localEquivalences (localObjects W) = invertedEdges F.hom := by
  rw [h.localObjects_eq, adj.localEquivalences_invertedEdges]

end CategoryTheory.Bicategory.Adjunction
