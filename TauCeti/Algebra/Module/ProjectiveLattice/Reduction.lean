/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Modification
public import Mathlib.RingTheory.Grassmannian
import TauCeti.Algebra.Module.ProjectiveLattice.Grassmannian
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Modifications of a lattice are quotients of its reduction

Let `B` be a commutative ring with a nonzerodivisor `π`, let `K` be a commutative `B`-algebra in
which `π` is invertible, and let `Λ` be a finite projective lattice in a `K`-module `V`
(`TauCeti.ProjectiveLattice`). An elementary modification of `Λ` of rank `r` is a lattice `Λ'` with
`π Λ ⊆ Λ' ⊆ Λ` for which `Λ ⧸ Λ'` is finite projective of rank `r` over `B ⧸ (π)`
(`TauCeti.ProjectiveLattice.IsModification`). This file identifies the modifications of rank `r` of
`Λ` with the points of the Grassmannian of quotients of rank `r` of the reduction `Λ ⧸ π Λ`.

The residue ring is any `B`-algebra `C` with `B → C` surjective and kernel `(π)`, and the reduction
is `C ⊗[B] Λ`. For the Witt vectors `B = W(A)` of a perfect ring `A` of characteristic `p` and
`π = p`, this allows for `C = A` with the zeroth Witt coordinate `W(A) → A`.

## Main definitions

* `TauCeti.ProjectiveLattice.modificationEquiv`: modifications of `Λ` of rank `r` are the points of
  the Grassmannian of quotients of rank `r` of `C ⊗[B] Λ`.

## Main results

* `TauCeti.ProjectiveLattice.isModification_iff_of_surjective`: the definition of a modification,
  with the residue ring `C` in place of `B ⧸ (π)`.
* `TauCeti.ProjectiveLattice.one_tmul_mem_modificationEquiv_iff`: the class of `x ∈ Λ` lies in the
  submodule of `C ⊗[B] Λ` given by a modification `Λ'` exactly when `x ∈ Λ'`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), proof of Proposition 8.6.
-/

public section

open Module Function
open scoped TensorProduct

namespace TauCeti.ProjectiveLattice

variable {B K V C : Type*} [CommRing B] [CommRing K] [Algebra B K] [CommRing C] [Algebra B C]
variable [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower B K V]
variable {π : B} {r : ℕ} {Λ Λ' : ProjectiveLattice B K V}

/-- If `C` and `D` are isomorphic `B`-algebras and `C ⊗[B] Q` is projective of rank `r` over `C`,
then `D ⊗[B] Q` is projective of rank `r` over `D`. -/
private theorem projective_and_rankAtStalk_of_algEquiv {D Q : Type*} [CommRing D] [Algebra B D]
    [AddCommGroup Q] [Module B Q] [Module.Finite B Q] (e : C ≃ₐ[B] D)
    (h : Projective C (C ⊗[B] Q) ∧ ∀ q, rankAtStalk (R := C) (C ⊗[B] Q) q = r) :
    Projective D (D ⊗[B] Q) ∧ ∀ q, rankAtStalk (R := D) (D ⊗[B] Q) q = r := by
  let := (e : C →+* D).toAlgebra
  have : IsScalarTower B C D := .of_algebraMap_eq fun b ↦ (e.commutes b).symm
  have := h.1
  let E := TensorProduct.AlgebraTensorModule.cancelBaseChange B C D D Q
  refine ⟨.of_equiv E, fun q ↦ ?_⟩
  rw [← rankAtStalk_eq_of_equiv E, rankAtStalk_baseChange, h.2]

variable (hC : Surjective (algebraMap B C)) (hπC : RingHom.ker (algebraMap B C) = Ideal.span {π})
include hC hπC

/-- If `C` is a `B`-algebra with `B → C` surjective and kernel `(π)`, then `C ⊗[B] Q` is projective
of rank `r` over `C` exactly when `(B ⧸ (π)) ⊗[B] Q` is projective of rank `r` over `B ⧸ (π)`. -/
private theorem projective_and_rankAtStalk_iff {Q : Type*} [AddCommGroup Q] [Module B Q]
    [Module.Finite B Q] :
    (Projective C (C ⊗[B] Q) ∧ ∀ q, rankAtStalk (R := C) (C ⊗[B] Q) q = r) ↔
      Projective (B ⧸ Ideal.span {π}) ((B ⧸ Ideal.span {π}) ⊗[B] Q) ∧
        ∀ q, rankAtStalk (R := B ⧸ Ideal.span {π}) ((B ⧸ Ideal.span {π}) ⊗[B] Q) q = r :=
  let e : (B ⧸ Ideal.span {π}) ≃ₐ[B] C := (Ideal.quotientEquivAlgOfEq B hπC.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId B C) hC)
  ⟨projective_and_rankAtStalk_of_algEquiv e.symm, projective_and_rankAtStalk_of_algEquiv e⟩

/-- **Modifications, over any model of the residue ring.** Let `C` be a `B`-algebra with `B → C`
surjective and kernel `(π)`. A lattice `Λ'` is an elementary modification of `Λ` of rank `r` for `π`
if and only if `π Λ ⊆ Λ' ⊆ Λ` and `C ⊗[B] (Λ ⧸ Λ')` is projective of rank `r` over `C`. -/
theorem isModification_iff_of_surjective :
    IsModification π r Λ Λ' ↔ Λ' ≤ Λ ∧ (∀ v ∈ Λ, π • v ∈ Λ') ∧
      Projective C (C ⊗[B] RelQuotient Λ Λ') ∧
        ∀ q, rankAtStalk (R := C) (C ⊗[B] RelQuotient Λ Λ') q = r := by
  rw [projective_and_rankAtStalk_iff hC hπC]
  exact ⟨fun h ↦ ⟨h.le, h.smul_mem, h.projective, h.rank⟩, fun ⟨h, h', h₁, h₂⟩ ↦ ⟨h, h', h₁, h₂⟩⟩

omit hC hπC in
variable (C) in
/-- The quotient of `C ⊗[B] M` by the span of `P ⊆ M` is `C ⊗[B] (M ⧸ P)`. -/
private noncomputable def quotientBaseChangeEquiv {M : Type*} [AddCommGroup M] [Module B M]
    (P : Submodule B M) : ((C ⊗[B] M) ⧸ P.baseChange C) ≃ₗ[C] C ⊗[B] (M ⧸ P) :=
  Submodule.quotEquivOfEq _ _ rfl ≪≫ₗ
    (TensorProduct.AlgebraTensorModule.tensorQuotientEquiv C B C P).symm

/-- If `π M ⊆ P`, then `1 ⊗ x` lies in the span of `P` in `C ⊗[B] M` exactly when `x ∈ P`. -/
private theorem one_tmul_mem_baseChange_iff {M : Type*} [AddCommGroup M] [Module B M]
    {P : Submodule B M} (h : ∀ x, π • x ∈ P) (x : M) :
    (1 : C) ⊗ₜ[B] x ∈ P.baseChange C ↔ x ∈ P := by
  -- As `π` kills `M ⧸ P`, this quotient is equal to `C ⊗ (M ⧸ P)`.
  have hinj := (TensorProduct.mk_one_bijective_of_ker_le_annihilator (M := M ⧸ P) hC (by
    rw [hπC, Ideal.span_singleton_le_iff_mem, mem_annihilator]
    rintro ⟨y⟩
    exact (Submodule.Quotient.mk_eq_zero P).mpr (h y))).injective
  rw [← Submodule.Quotient.mk_eq_zero, ← (quotientBaseChangeEquiv C P).map_eq_zero_iff,
    ← Submodule.Quotient.mk_eq_zero P]
  exact map_eq_zero_iff (TensorProduct.mk B C (M ⧸ P) 1) hinj

/-- The point of the Grassmannian of `C ⊗[B] Λ` given by a modification of `Λ`. -/
private noncomputable def IsModification.toGrassmannian (h : IsModification π r Λ Λ') :
    Grassmannian C (C ⊗[B] Λ.toSubmodule) r :=
  have h := (isModification_iff_of_surjective hC hπC).mp h
  have := h.2.2.1
  have e := quotientBaseChangeEquiv C (Λ'.toSubmodule.comap Λ.toSubmodule.subtype)
  { toSubmodule := (Λ'.toSubmodule.comap Λ.toSubmodule.subtype).baseChange C
    finite_quotient := .equiv e.symm
    projective_quotient := .of_equiv e.symm
    rankAtStalk_eq q := by rw [rankAtStalk_eq_of_equiv e, h.2.2.2] }

private theorem IsModification.one_tmul_mem_toGrassmannian_iff (h : IsModification π r Λ Λ')
    (x : Λ.toSubmodule) :
    (1 : C) ⊗ₜ[B] x ∈ (h.toGrassmannian hC hπC).toSubmodule ↔ (x : V) ∈ Λ' :=
  one_tmul_mem_baseChange_iff (P := Λ'.toSubmodule.comap Λ.toSubmodule.subtype) hC hπC
    (fun x ↦ h.smul_mem x x.property) x

/-- Every point of the Grassmannian of `C ⊗[B] Λ` comes from a modification: the preimage in `Λ` of
the submodule. -/
private theorem exists_isModification_toGrassmannian_eq (hπB : π ∈ nonZeroDivisors B)
    (hπ : IsUnit (algebraMap B K π)) (N : Grassmannian C (C ⊗[B] Λ.toSubmodule) r) :
    ∃ (Λ' : ProjectiveLattice B K V) (h : IsModification π r Λ Λ'),
      h.toGrassmannian hC hπC = N := by
  let P : Submodule B Λ.toSubmodule :=
    (N.toSubmodule.restrictScalars B).comap (TensorProduct.mk B C Λ.toSubmodule 1)
  have hP : P.baseChange C = N.toSubmodule := by
    refine le_antisymm ?_ fun z hz ↦ ?_
    · rw [Submodule.baseChange_eq_span, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    · obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective B Λ.toSubmodule C hC z
      exact Submodule.tmul_mem_baseChange_of_mem 1 hz
  have hπP (x : Λ.toSubmodule) : π • x ∈ P := by
    have h : algebraMap B C π = 0 := by
      rw [← RingHom.mem_ker, hπC]
      exact Ideal.mem_span_singleton_self π
    simp [P, ← algebraMap_smul C π, h]
  have hle : Ideal.span {π} • (⊤ : Submodule B Λ.toSubmodule) ≤ P := by
    rw [Submodule.ideal_span_singleton_smul]
    rintro _ ⟨x, -, rfl⟩
    exact hπP x
  have e := Submodule.quotEquivOfEq _ _ hP.symm ≪≫ₗ quotientBaseChangeEquiv C P
  have h := (projective_and_rankAtStalk_iff (Q := Λ.toSubmodule ⧸ P) hC hπC).mp
    ⟨.of_equiv e, fun q ↦ by rw [← rankAtStalk_eq_of_equiv e, N.rankAtStalk_eq]⟩
  obtain ⟨Λ', hΛ', hcomap⟩ : ∃ Λ' : ProjectiveLattice B K V, Λ' ≤ Λ ∧
      Λ'.toSubmodule.comap Λ.toSubmodule.subtype = P := by
    refine ⟨ofGrassmannian hπB hπ Λ (.ofSMulTopLE P hle inferInstance h.1 h.2),
      (toSubmodule_ofGrassmannian ..).trans_le (Submodule.map_subtype_le _ _), ?_⟩
    rw [toSubmodule_ofGrassmannian, Grassmannian.comapMkQ_ofSMulTopLE,
      Submodule.comap_map_eq_of_injective Λ.toSubmodule.injective_subtype]
  rw [← hcomap] at h
  refine ⟨Λ', ⟨hΛ', fun v hv ↦ ?_, h.1, h.2⟩, Grassmannian.ext ?_⟩
  · exact hcomap.ge (hπP ⟨v, hv⟩)
  · rw [IsModification.toGrassmannian]
    exact (congrArg (·.baseChange C) hcomap).trans hP

/-- **Modifications are quotients of the reduction.** Let `π` be a nonzerodivisor of `B` that is
invertible in `K`, and let `C` be a `B`-algebra with `B → C` surjective and kernel `(π)`. The
elementary modifications `Λ'` of `Λ` of rank `r` correspond to the submodules of `C ⊗[B] Λ` whose
quotient is projective of rank `r` over `C`: to `Λ'` belongs the span of the elements `1 ⊗ x` with
`x ∈ Λ'`, with quotient `C ⊗[B] (Λ ⧸ Λ')`. -/
noncomputable def modificationEquiv (hπB : π ∈ nonZeroDivisors B)
    (hπ : IsUnit (algebraMap B K π)) (r : ℕ) (Λ : ProjectiveLattice B K V) :
    {Λ' // IsModification π r Λ Λ'} ≃ Grassmannian C (C ⊗[B] Λ.toSubmodule) r :=
  .ofBijective (fun Λ' ↦ Λ'.property.toGrassmannian hC hπC) <| by
    refine ⟨fun Λ₁ Λ₂ h ↦ Subtype.ext (ext fun v ↦ ?_), fun N ↦ ?_⟩
    · by_cases hv : v ∈ Λ
      · dsimp only at h
        rw [← Λ₁.property.one_tmul_mem_toGrassmannian_iff hC hπC ⟨v, hv⟩, h,
          Λ₂.property.one_tmul_mem_toGrassmannian_iff hC hπC]
      · exact iff_of_false (fun h ↦ hv (Λ₁.property.le h)) fun h ↦ hv (Λ₂.property.le h)
    · obtain ⟨Λ', h, hN⟩ := exists_isModification_toGrassmannian_eq hC hπC hπB hπ N
      exact ⟨⟨Λ', h⟩, hN⟩

/-- The class of `x ∈ Λ` lies in the submodule of `C ⊗[B] Λ` given by a modification `Λ'` exactly
when `x ∈ Λ'`. -/
@[simp]
theorem one_tmul_mem_modificationEquiv_iff (hπB : π ∈ nonZeroDivisors B)
    (hπ : IsUnit (algebraMap B K π))
    (Λ' : {Λ' // IsModification π r Λ Λ'}) (x : Λ.toSubmodule) :
    (1 : C) ⊗ₜ[B] x ∈ (modificationEquiv hC hπC hπB hπ r Λ Λ').toSubmodule ↔ (x : V) ∈ Λ'.val :=
  Λ'.property.one_tmul_mem_toGrassmannian_iff hC hπC x

/-- A vector `x ∈ Λ` lies in the modification of `Λ` given by a submodule `N` of `C ⊗[B] Λ` exactly
when its class lies in `N`. -/
@[simp]
theorem coe_mem_modificationEquiv_symm_apply_iff (hπB : π ∈ nonZeroDivisors B)
    (hπ : IsUnit (algebraMap B K π)) (N : Grassmannian C (C ⊗[B] Λ.toSubmodule) r)
    (x : Λ.toSubmodule) : (x : V) ∈ ((modificationEquiv hC hπC hπB hπ r Λ).symm N).val ↔
      (1 : C) ⊗ₜ[B] x ∈ N.toSubmodule := by
  rw [← one_tmul_mem_modificationEquiv_iff hC hπC hπB hπ, Equiv.apply_symm_apply]

end TauCeti.ProjectiveLattice
