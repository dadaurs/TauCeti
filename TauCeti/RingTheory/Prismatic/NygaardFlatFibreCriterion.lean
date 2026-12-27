/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardFibreTransport
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Flat.Basic

-- Use the existential description of flatness on the fibre.
import all TauCeti.RingTheory.Prismatic.NygaardFibreTransport

/-!
# Relative flatness from residue modules

The flatness test for a fibre of an image and its cokernel can be
performed on an ordinary quotient module with a coefficient twist.
Saturation identifies the kernel on the image. The cokernel comparison
uses surjectivity alone.
-/

public noncomputable section

open Ideal
open scoped Pointwise

universe u

namespace TauCeti.Prismatic.Nygaard

variable {R K A : Type u} [CommRing R] [CommRing K] [CommRing A]
  (i : R →+* A) (σ : R →+* K) (hσ : Function.Surjective σ)
  {J : Ideal A} (g : K →+* A ⧸ J) (hg : ∀ a, g (σ a) = Ideal.Quotient.mk J (i a))
  {V : Type u} [AddCommGroup V] [Module K V]

include hσ hg in
theorem flatOnFibre_of_quotient (X : ModuleCat.{u} A) (hJ : J ≤ Module.annihilator A X)
    (f : X →+ V) (hf : Function.Bijective f)
    (hl : ∀ a x, f (i a • x) = σ a • f x) (hV : Module.Flat K V) :
    FlatOnFibre (Ideal.Quotient.mk J) g X := by
  have ht : Module.IsTorsionBySet A X J :=
    fun x a ↦ Module.mem_annihilator.mp (hJ a.property) x
  let _ := ht.module
  let Y := ModuleCat.of (A ⧸ J) X
  let e : X ≃ₗ[A] (ModuleCat.restrictScalars (Ideal.Quotient.mk J)).obj Y :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨Y, ⟨e.toModuleIso⟩, ?_⟩
  let l : (ModuleCat.restrictScalars g).obj Y →ₗ[K] V :=
    { toFun := f
      map_add' := map_add f
      map_smul' := by
        intro b x
        obtain ⟨a, rfl⟩ := hσ b
        change f (g (σ a) • (show X from x)) = σ a • f x
        rw [hg]
        exact hl a x }
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective l hf)

include hσ hg in
theorem flatOnFibre_of_reduction {p e : A} (hJ : J ≤ span {p} ⊔ span {e})
    (X : ModuleCat.{u} A) (he : ∀ x : X, e • x = 0)
    (f : X →+ V) (hf : Function.Surjective f)
    (hk : ∀ x, f x = 0 ↔ ∃ y, p • y = x)
    (hl : ∀ a x, f (i a • x) = σ a • f x) (hV : Module.Flat K V) :
    FlatOnFibre (Ideal.Quotient.mk J) g (.of A (QuotSMulTop p X)) := by
  let P : Submodule A X := p • (⊤ : Submodule A X)
  have hker : P.toAddSubgroup ≤ f.ker := by
    rintro _ ⟨y, _, rfl⟩
    exact (hk _).mpr ⟨y, rfl⟩
  let l : QuotSMulTop p X →+ V := QuotientAddGroup.lift P.toAddSubgroup f hker
  refine flatOnFibre_of_quotient i σ hσ g hg (.of A (QuotSMulTop p X)) ?_ l
    ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩ ?_ hV
  · refine hJ.trans (sup_le ((span_singleton_le_iff_mem _).mpr ?_)
      ((span_singleton_le_iff_mem _).mpr ?_))
    · apply Module.mem_annihilator.mpr
      intro x
      obtain ⟨y, rfl⟩ := P.mkQ_surjective x
      rw [← map_smul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, Submodule.mem_top, rfl⟩
    · apply Module.mem_annihilator.mpr
      intro x
      obtain ⟨y, rfl⟩ := P.mkQ_surjective x
      rw [← map_smul, he, map_zero]
  · intro x
    obtain ⟨y, rfl⟩ := P.mkQ_surjective x
    intro h
    obtain ⟨z, hz⟩ := (hk y).mp h
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, Submodule.mem_top, hz⟩
  · intro x
    obtain ⟨y, rfl⟩ := hf x
    exact ⟨P.mkQ y, rfl⟩
  · intro a x
    obtain ⟨y, rfl⟩ := P.mkQ_surjective x
    rw [← map_smul]
    exact hl a y

variable {X : Type u} [AddCommGroup X] [Module A X] {p e : A}
  (hJ : J ≤ span {p} ⊔ span {e}) (he : ∀ x : X, e • x = 0)
  (f : X →+ V) (hf : Function.Surjective f)
  (hk : ∀ x, f x = 0 ↔ ∃ y, p • y = x) (hl : ∀ a x, f (i a • x) = σ a • f x)
  (M : Submodule A X) (N : Submodule K V)
  (hm : ∀ x ∈ M, f x ∈ N) (hn : ∀ y ∈ N, ∃ x ∈ M, f x = y)

include hσ hg hJ he hk hl hm hn in
theorem flatOnFibre_submodule (hreg : IsSMulRegular (X ⧸ M) p) (hN : Module.Flat K N) :
    FlatOnFibre (Ideal.Quotient.mk J) g (.of A (QuotSMulTop p M)) := by
  let l : M →+ N :=
    { toFun := fun x ↦ ⟨f x, hm _ x.property⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y ↦ Subtype.ext (map_add f x.val y.val) }
  refine flatOnFibre_of_reduction i σ hσ g hg hJ (.of A M) (fun x ↦ Subtype.ext (he x.val))
    l ?_ ?_ (fun a x ↦ Subtype.ext (hl a x.val)) hN
  · intro y
    obtain ⟨x, hx, h⟩ := hn _ y.property
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (hk x.val).mp (congrArg Subtype.val hx)
      have hmy := (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp hreg y
        (hy.symm ▸ x.property)
      exact ⟨⟨y, hmy⟩, Subtype.ext hy⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext ((hk _).mpr ⟨y.val, rfl⟩)

include hσ hg hJ he hf hk hl hm hn in
theorem flatOnFibre_quotient (hN : Module.Flat K (V ⧸ N)) :
    FlatOnFibre (Ideal.Quotient.mk J) g (.of A (QuotSMulTop p (X ⧸ M))) := by
  let l : X ⧸ M →+ V ⧸ N := QuotientAddGroup.lift M.toAddSubgroup
    (N.mkQ.toAddMonoidHom.comp f) fun x hx ↦ (Submodule.Quotient.mk_eq_zero _).mpr (hm x hx)
  refine flatOnFibre_of_reduction i σ hσ g hg hJ (.of A (X ⧸ M)) ?_ l ?_ ?_ ?_ hN
  · intro x
    obtain ⟨y, rfl⟩ := M.mkQ_surjective x
    rw [← map_smul, he, map_zero]
  · intro x
    obtain ⟨y, rfl⟩ := N.mkQ_surjective x
    obtain ⟨z, rfl⟩ := hf y
    exact ⟨M.mkQ z, rfl⟩
  · intro x
    obtain ⟨y, rfl⟩ := M.mkQ_surjective x
    constructor
    · intro hx
      obtain ⟨z, hz, h⟩ := hn (f y) ((Submodule.Quotient.mk_eq_zero _).mp hx)
      obtain ⟨a, ha⟩ := (hk (y - z)).mp (by rw [map_sub, h, sub_self])
      exact ⟨M.mkQ a, by rw [← map_smul, ha, map_sub, Submodule.mkQ_apply M z,
        (Submodule.Quotient.mk_eq_zero _).mpr hz, sub_zero]⟩
    · rintro ⟨z, hz⟩
      obtain ⟨t, rfl⟩ := M.mkQ_surjective z
      rw [← hz, ← map_smul]
      change N.mkQ (f (p • t)) = 0
      rw [(hk _).mpr ⟨t, rfl⟩, map_zero]
  · intro a x
    obtain ⟨y, rfl⟩ := M.mkQ_surjective x
    rw [← map_smul]
    exact (congrArg N.mkQ (hl a y)).trans (map_smul N.mkQ _ _)

end TauCeti.Prismatic.Nygaard
