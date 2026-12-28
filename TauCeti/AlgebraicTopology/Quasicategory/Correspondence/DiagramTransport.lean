/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MappingAnima
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Quasicategory
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.SubdivisionCore
public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.CartesianTransport
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Factorization

/-!
# Transport of admissible diagrams

Admissibility on interval diagrams and inversion of a given set of edges
descend along Cartesian transformations. A span with both legs invertible
is invertible in the quasicategory of correspondences.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet.corr

variable {X C : SSet.{u}} {E : Set (C _⦋1⦌)} {n : SimplexCategory}
variable [Quasicategory C]

lemma IsSimplex.of_isCartesian (hE : IsGeometricSetup C E)
    {F G : shape.obj n ⟶ C} {H : Homotopy F G} (h : H.IsCartesian)
    (hg : IsSimplex E G) : IsSimplex E F where
  mem a j ha := h.mem hE _ (hg.mem a j ha)
  cartesian a b hab := h.isPullbackSquare (hg.cartesian a b hab)

lemma IsAdmissible.of_isCartesian (hE : IsGeometricSetup C E)
    {F G : twistedArrow.obj X ⟶ C} {H : Homotopy F G} (h : H.IsCartesian)
    (hg : IsAdmissible E G) : IsAdmissible E F := by
  intro n x
  let r := spanAnima.run x
  have hc : (H.precomp r).IsCartesian := by
    intro e
    rw [Homotopy.precomp_h, ← comp_whiskerRight_assoc]
    exact h (e ≫ r)
  exact IsSimplex.of_isCartesian hE hc (hg n x)

/-- A diagram takes the marked edges to equivalences. -/
def Inverts (W : Set (X _⦋1⦌)) (p : X ⟶ C) : Prop :=
  ∀ w ∈ W, (Edge.mk' (p.app _ w)).IsEquivalence


lemma Inverts.of_isCartesian {F G : X ⟶ C} {H : Homotopy F G} (h : H.IsCartesian)
    {W : Set (X _⦋1⦌)} (hg : Inverts W G) : Inverts W F := by
  intro w hw
  have ht := (Edge.edge_mem_core_iff _).2 (hg w hw)
  rw [Edge.mk'_edge, ← Equiv.apply_symm_apply yonedaEquiv w, ← yonedaEquiv_comp] at ht
  have hf := h.mem isGeometricSetup_core (yonedaEquiv.symm w) ht
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at hf
  exact (Edge.edge_mem_core_iff _).1 hf

theorem isEquivalence_of_legs (hE : IsGeometricSetup C E) (s : (corr C E) _⦋1⦌)
    (h₁ : (Edge.mk' (fstLeg s)).IsEquivalence)
    (h₂ : (Edge.mk' (sndLeg s)).IsEquivalence) : (Edge.mk' s).IsEquivalence := by
  have := quasicategory hE
  obtain ⟨t, h, k, e, -⟩ := exists_factorization hE s
  have hl := ((Edge.isEquivalence_mk'_opObjEquiv_symm_iff _).2 h₁).mk'_app (contravariant hE)
  let j := Subcomplex.homOfLE ((le_wideSubcategory_iff C.core).2 hE.core_obj_subset)
  let z : (C.core : SSet) _⦋1⦌ := ⟨sndLeg s, (Edge.edge_mem_core_iff _).2 h₂⟩
  have hr := (Edge.isEquivalence_of_kanComplex (Edge.mk' z)).mk'_app (j ≫ covariant E)
  rw [← e]
  exact Edge.isEquivalence_mk'_δ_one t (by rw [h]; exact hl) (by rw [k]; exact hr)

end SSet.corr
