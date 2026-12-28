/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardResidueFlat
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Flat reductions of a filtration step and its cokernel

Let a surjective semilinear map describe reduction modulo a regular
coefficient. Flatness of the integral step and its quotient implies
flatness of both reduced modules. In particular the elementary
condition on the kernel holds on the step by saturation.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

variable {K L U D : Type*} [CommRing K] [CommRing L]
  [AddCommGroup U] [AddCommGroup D] [Module K U] [Module L D]
  (σ : K →+* L) (hσ : Function.Surjective σ) (q : U →+ D)
  (hl : ∀ a x, q (a • x) = σ a • q x) (M : Submodule K U)

/-- The submodule of the residue module given by an integral step. -/
def reducedStep : Submodule L D where
  carrier := q '' M
  zero_mem' := ⟨0, M.zero_mem, map_zero q⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, M.add_mem hx hy, map_add q x y⟩
  smul_mem' := by
    rintro a _ ⟨x, hx, rfl⟩
    obtain ⟨r, rfl⟩ := hσ a
    exact ⟨r • x, M.smul_mem r hx, hl r x⟩

local notation "N" => reducedStep σ hσ q hl M

theorem mem_reducedStep (y : D) : y ∈ N ↔ ∃ x ∈ M, q x = y := Iff.rfl

variable {t : K} (ht : IsLeftRegular t) (hz : σ t = 0) (hq : Function.Surjective q)
  (hk : ∀ x, q x = 0 → ∃ y, t • y = x)
  (hM : Module.Flat K M) (hQ : Module.Flat K (U ⧸ M))

include ht hQ in
theorem saturated_of_flat_quotient (x : U) (hx : t • x ∈ M) : x ∈ M :=
  (isSMulRegular_quotient_iff_mem_of_smul_mem M t).mp
    (Module.Flat.isSMulRegular_of_isRegular (isLeftRegular_iff_isRegular.mp ht)) x hx

include ht hz hk hM hQ in
theorem flat_reducedStep : Module.Flat L N := by
  let f : M →+ N :=
    { toFun := fun x ↦ ⟨q x, x, x.property, rfl⟩
      map_zero' := Subtype.ext (map_zero q)
      map_add' := fun x y ↦ Subtype.ext (map_add q x.val y.val) }
  refine flat_of_residue_quotient σ f ?_ (fun r x ↦ Subtype.ext (hl r x.val)) hσ ?_ hM
  · rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  · intro x hx
    obtain ⟨y, hy⟩ := hk x.val (congrArg Subtype.val hx)
    exact ⟨t, hz, ⟨y, saturated_of_flat_quotient M ht hQ y (hy.symm ▸ x.property)⟩,
      Subtype.ext hy⟩

include hz hq hk hQ in
theorem flat_quotient_reducedStep : Module.Flat L (D ⧸ N) := by
  let f : U ⧸ M →+ D ⧸ N := QuotientAddGroup.lift M.toAddSubgroup
    ((N).mkQ.toAddMonoidHom.comp q) fun x hx ↦
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, hx, rfl⟩
  refine flat_of_residue_quotient σ f ?_ ?_ hσ ?_ hQ
  · intro y
    obtain ⟨z, rfl⟩ := (N).mkQ_surjective y
    obtain ⟨x, rfl⟩ := hq z
    exact ⟨M.mkQ x, rfl⟩
  · intro r x
    obtain ⟨x, rfl⟩ := M.mkQ_surjective x
    rw [← map_smul]
    exact (congrArg (N).mkQ (hl r x)).trans (map_smul (N).mkQ _ _)
  · intro x hx
    obtain ⟨x, rfl⟩ := M.mkQ_surjective x
    obtain ⟨y, hy, he⟩ := (Submodule.Quotient.mk_eq_zero (N)).mp
      (show (N).mkQ (q x) = 0 from hx)
    obtain ⟨z, hz'⟩ := hk (x - y) (by rw [map_sub, he, sub_self])
    refine ⟨t, hz, M.mkQ z, ?_⟩
    rw [← map_smul, hz', map_sub, Submodule.mkQ_apply M y,
      (Submodule.Quotient.mk_eq_zero M).mpr hy, sub_zero]

end TauCeti.Prismatic.Nygaard
