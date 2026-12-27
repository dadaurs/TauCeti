/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient
import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Detecting equality of a saturated submodule with a finite submodule

If the larger submodule is saturated and the smaller one has a
derived complete ambient quotient, generation modulo the parameter
suffices. The smaller submodule need not be known to be closed.
-/

public noncomputable section

open scoped Pointwise

namespace TauCeti.Prismatic.Nygaard

variable {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
  {I : Ideal A} {r : A} (hr : r ∈ I) {W D : Submodule A V}

include hr in
theorem le_of_dense_of_regular (hc : IsDerivedComplete I (V ⧸ W))
    (hs : IsSMulRegular (V ⧸ D) r) (hl : W ≤ D)
    (hd : D ≤ W ⊔ r • (⊤ : Submodule A V)) : D ≤ W := by
  have he : D.map W.mkQ = ⊥ := by
    apply hc.eq_bot_of_le_pointwise_smul hr
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha, _, ⟨z, _, rfl⟩, rfl⟩ := Submodule.mem_sup.mp (hd hy)
    have hz : z ∈ D := (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp hs z
      ((D.add_mem_iff_right (hl ha)).mp hy)
    refine ⟨W.mkQ z, ⟨z, hz, rfl⟩, ?_⟩
    change r • W.mkQ z = W.mkQ (a + r • z)
    rw [map_add, map_smul, show W.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ha,
      zero_add]
  intro x hx
  have hm : W.mkQ x ∈ D.map W.mkQ := ⟨x, hx, rfl⟩
  rw [he] at hm
  exact (Submodule.Quotient.mk_eq_zero _).mp hm

include hr in
theorem le_of_dense_of_fg (hA : IsDerivedComplete I A) (hV : IsDerivedComplete I V)
    (hW : W.FG) (hs : IsSMulRegular (V ⧸ D) r) (hl : W ≤ D)
    (hd : D ≤ W ⊔ r • (⊤ : Submodule A V)) : D ≤ W :=
  le_of_dense_of_regular hr (hA.quotient_of_fg hV hW) hs hl hd

end TauCeti.Prismatic.Nygaard
