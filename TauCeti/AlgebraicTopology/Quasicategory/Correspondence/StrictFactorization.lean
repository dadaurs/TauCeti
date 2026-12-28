/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.FactorizationAnima
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Factorization
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.FullContraction

/-!
# Factorizations through the two canonical functors

Restrict to the full subspace of factorizations whose short edges are
literally in the two images. This subspace contains the factorization
by the given legs and admits a simplicial contraction to such a point.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.corr.factorization

variable {C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}
  (hE : IsGeometricSetup C E) (s : (corr C E) _⦋1⦌)

/-- The short edges are images of arrows under the two specified functors. -/
def Strict (hE : IsGeometricSetup C E) (t : (corr C E) _⦋2⦌) : Prop :=
  (∃ x : C.op _⦋1⦌, (corr C E).δ 2 t = (contravariant hE).app _ x) ∧
  ∃ y : (wideSubcategory C E : SSet) _⦋1⦌, (corr C E).δ 0 t = (covariant E).app _ y

lemma Strict.hasLegs {hE : IsGeometricSetup C E} {t : (corr C E) _⦋2⦌} (h : Strict hE t) :
    HasLegs t := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h
  rw [HasLegs, hx, hy, sndLeg_contravariant, fstLeg_covariant]
  constructor <;> rw [← Edge.id_edge, Edge.isEquivalence_mk'_edge_iff] <;>
    exact Edge.isEquivalence_id _

/-- Full subspace on triangles with both short edges in the specified images. -/
noncomputable abbrev strictAnima (hE : IsGeometricSetup C E) : SSet.{u} :=
  (anima s).fullEnhancedSubcategory (fun z ↦ Strict hE (obj₀Equiv s z).val)

/-- Vertices are exactly the triangles with the given composite and the two strict images. -/
noncomputable def strictObj₀Equiv (hE : IsGeometricSetup C E) :
    (strictAnima s hE) _⦋0⦌ ≃ {t : (corr C E) _⦋2⦌ // (corr C E).δ 1 t = s ∧ Strict hE t} where
  toFun z := ⟨(obj₀Equiv s z.val).val, (obj₀Equiv s z.val).property.1,
    (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 z.property⟩
  invFun t := ⟨(obj₀Equiv s).symm ⟨t.val, t.property.1, t.property.2.hasLegs⟩,
    (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 (by
      rw [Equiv.apply_symm_apply]
      exact t.property.2)⟩
  left_inv z := Subtype.ext ((obj₀Equiv s).injective (Equiv.apply_symm_apply _ _))
  right_inv t := by
    have ht := congrArg Subtype.val ((obj₀Equiv s).apply_symm_apply
      ⟨t.val, t.property.1, t.property.2.hasLegs⟩)
    exact Subtype.ext ht

include hE in
/-- The strict factorization space contracts to a triangle built from the legs of s. -/
theorem exists_strict_contraction :
    ∃ z : (strictAnima s hE) _⦋0⦌,
      let t := (strictObj₀Equiv s hE z).val
      (corr C E).δ 2 t = (contravariant hE).app _ (opObjEquiv.symm (fstLeg s)) ∧
      (corr C E).δ 0 t = (covariant E).app _
        ⟨sndLeg s, (hE.mem_wideSubcategory_one_iff _).mpr (sndLeg_mem s)⟩ ∧
      pullback t = const (C.δ 1 (fstLeg s)) ∧
      Nonempty (Homotopy (const z) (𝟙 _)) := by
  obtain ⟨t, hl, hr, ht, hp⟩ := exists_factorization hE s
  let z := (strictObj₀Equiv s hE).symm ⟨t, ht, ⟨_, hl⟩, ⟨_, hr⟩⟩
  refine ⟨z, ?_⟩
  have hz : (strictObj₀Equiv s hE z).val = t :=
    congrArg Subtype.val ((strictObj₀Equiv s hE).apply_symm_apply _)
  rw [hz]
  have := quasicategory hE
  have := isWeaklyContractible s hE
  exact ⟨hl, hr, hp, fullEnhancedSubcategory.nonempty_contraction z⟩

include hE in
theorem isWeaklyContractible_strictAnima :
    IsWeaklyContractible (strictAnima s hE) := by
  obtain ⟨_, _, _, _, ⟨H⟩⟩ := exists_strict_contraction hE s
  exact IsWeaklyContractible.of_homotopy H

end SSet.corr.factorization
