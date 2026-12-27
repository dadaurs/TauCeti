/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.RestrictionQuasiIso
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# Principal décalage and restriction to a discrete group

Restriction of continuous cochains to ordinary cochains can be extended by
zero to negative degrees and passed through principal décalage. The resulting
map still evaluates cochains on the image tuples.
-/

public noncomputable section

open CategoryTheory ComplexShape HomologicalComplex CochainComplex

universe u v

theorem HomologicalComplex.isSMulRegular_extend {R : Type u} [CommRing R] {a : R}
    {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (K : HomologicalComplex (ModuleCat.{v} R) c) (e : c.Embedding c')
    (hK : ∀ i, IsSMulRegular (K.X i) a) (j : ι') :
    IsSMulRegular ((K.extend e).X j) a := by
  intro x y hxy
  by_cases hj : ∃ i, e.f i = j
  · obtain ⟨i, hi⟩ := hj
    let f := K.extendXIso e hi
    apply (ModuleCat.mono_iff_injective f.hom).mp inferInstance
    apply hK i
    change a • f.hom x = a • f.hom y
    rw [← map_smul, ← map_smul, show a • x = a • y from hxy]
  push Not at hj
  exact (ModuleCat.isZero_iff_subsingleton.mp (isZero_extend_X K e j hj)).elim x y

namespace TopRep

variable {k G H : Type} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [DiscreteTopology H]
  (φ : H →ₜ* G) (X : TopRep.{0} k G)
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2)
  {a : k} (ha : IsSMulRegular X.V a)

local notation "C₁" => continuousInhomogeneousCochains X hX
local notation "C₂" => groupCohomology.inhomogeneousCochains (discreteRestrictionRep φ X)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [DiscreteTopology H] in
include ha in
theorem regular_discreteRestriction (n : ℕ) : IsSMulRegular ((C₂).X n) a :=
  fun _ _ h ↦ funext fun x ↦ ha (congrFun h x)

include ha in
theorem regular_inhomogeneous (n : ℕ) : IsSMulRegular ((C₁).X n) a :=
  fun _ _ h ↦ ContinuousMap.ext fun x ↦ ha (DFunLike.congr_fun h x)

local notation "K" => HomologicalComplex.extend (C₁) embeddingUpNat
local notation "L" => HomologicalComplex.extend (C₂) embeddingUpNat

/-- Restriction on the principal décalage of inhomogeneous cochains. -/
def restrictDecalage :
    principalDecalage (K) a
        (isSMulRegular_extend _ _ (regular_inhomogeneous X hX ha)) ⟶
      principalDecalage (L) a
        (isSMulRegular_extend _ _ (regular_discreteRestriction φ X ha)) :=
  principalDecalageMap (isSMulRegular_extend _ _ (regular_inhomogeneous X hX ha))
    (isSMulRegular_extend _ _ (regular_discreteRestriction φ X ha))
    (extendMap (restrictDiscreteSource φ X hX) embeddingUpNat)

theorem quasiIso_restrictDecalage (h : QuasiIso (restrictDiscreteSource φ X hX)) :
    QuasiIso (restrictDecalage φ X hX ha) := by
  unfold restrictDecalage
  infer_instance

theorem restrictDecalage_apply (n : ℕ) (c : decalageSubmodule (K) a (n : ℤ))
    (x : Fin n → H) :
    ((C₂).extendXIso embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).hom
        (Subtype.val ((restrictDecalage φ X hX ha).f (n : ℤ) c)) x =
      ((C₁).extendXIso embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).hom c.val (φ ∘ x) := by
  unfold restrictDecalage
  rw [principalDecalageMap_f_apply,
    extendMap_f _ embeddingUpNat (i := n) (i' := (n : ℤ)) rfl]
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  exact restrictDiscreteSource_apply φ X hX n
    (((C₁).extendXIso embeddingUpNat (i := n) rfl).hom c.val) x

end TopRep
