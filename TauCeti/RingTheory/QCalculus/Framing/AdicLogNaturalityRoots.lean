/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
import Mathlib.Algebra.CharP.Reduced

/-!
# Primitive systems under base change of the coefficient ring

For a primitive system over a domain, its image under a map of p-adically
complete rings is still primitive if p is nonzero in the target. The
condition is necessary for a reduced target.
-/

public section

namespace PreTilt.IsPrimitiveRootSystem

variable {B C : Type*} [CommRing B] [CommRing C] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : B)] [Fact ¬IsUnit (p : C)]
  [IsAdicComplete (Ideal.span {(p : B)}) B] [IsAdicComplete (Ideal.span {(p : C)}) C]
  {ε : PreTilt B p} (h : IsPrimitiveRootSystem ε)

include h in
theorem prime_ne_zero [IsReduced B] : (p : B) ≠ 0 := by
  intro hp
  have : Nontrivial B := ⟨_, _, h.untilt_frobeniusEquiv_symm_ne_one⟩
  have : CharP B p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hp
  apply h.untilt_frobeniusEquiv_symm_ne_one
  apply frobenius_inj B p
  rw [frobenius_def, frobenius_def, one_pow]
  exact h.isPrimitiveRoot_untilt_frobeniusEquiv_symm.pow_eq_one

include h in
theorem map_of_prime_ne_zero [IsDomain B] (g : B →+* C) (hp : (p : C) ≠ 0) :
    IsPrimitiveRootSystem (PreTilt.map p g ε) where
  untilt_eq_one := by rw [PreTilt.untilt_natural, h.untilt_eq_one, map_one]
  untilt_frobeniusEquiv_symm_ne_one := by
    rw [← RingHom.map_frobeniusEquiv_symm, PreTilt.untilt_natural]
    intro he
    have e := congrArg g
      (h.isPrimitiveRoot_untilt_frobeniusEquiv_symm.geom_sum_eq_zero (Fact.out : p.Prime).one_lt)
    apply hp
    simpa [map_sum, he] using e

include h in
theorem map_iff_prime_ne_zero [IsDomain B] [IsReduced C] (g : B →+* C) :
    IsPrimitiveRootSystem (PreTilt.map p g ε) ↔ (p : C) ≠ 0 :=
  ⟨fun k ↦ k.prime_ne_zero, h.map_of_prime_ne_zero g⟩

end PreTilt.IsPrimitiveRootSystem
