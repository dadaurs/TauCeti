/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.PadicInt.AdicCompletion
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Maps out of the p-adic integers

The completion description of the p-adic integers supplies a unique coefficient
map into any ring complete for an ideal containing p. For uniqueness alone it
is enough that the ring be separated. In particular maps to a reduction of
characteristic p agree automatically.
-/

public section

namespace PadicInt

open Ideal

variable {p : ℕ} [Fact p.Prime] {D : Type*} [CommRing D] {J : Ideal D}

/-- A ring homomorphism from the p-adic integers into an adically separated
target is unique if the ideal of definition contains p. -/
theorem ringHom_ext_of_isHausdorff [IsHausdorff J D] (hp : (p : D) ∈ J)
    (f g : ℤ_[p] →+* D) : f = g := by
  let I := span {(p : ℤ)}
  let e := (adicCompletionRingEquiv p).symm
  have h (u : AdicCompletion I ℤ →+* D) :
      I.map (algebraMap ℤ (AdicCompletion I ℤ)) ≤ J.comap u := by
    rw [Ideal.map_span, Set.image_singleton, span_singleton_le_iff_mem, mem_comap,
      map_natCast, map_natCast]
    exact hp
  apply (RingHom.cancel_right (f := e.toRingHom) e.surjective).mp
  exact AdicCompletion.ringHom_ext (I := I) (Submodule.fg_span_singleton _)
    (h _) (h _) (RingHom.ext_int _ _)

/-- The p-adic integers admit a unique map to any ring complete for an ideal
containing p. -/
noncomputable def ringHomOfIsAdicComplete [IsAdicComplete J D] (hp : (p : D) ∈ J) :
    ℤ_[p] →+* D := by
  have h : (span {(p : ℤ)}).map (Int.castRingHom D) ≤ J := by
    rwa [Ideal.map_span, Set.image_singleton, span_singleton_le_iff_mem, map_natCast]
  exact (AdicCompletion.liftOfComplete _ h).comp (adicCompletionRingEquiv p).toRingHom

/-- The coefficient map is fixed by every ring endomorphism of the target.
In particular every Frobenius lift fixes the p-adic coefficients. -/
@[simp]
theorem comp_ringHomOfIsAdicComplete [IsAdicComplete J D] (hp : (p : D) ∈ J) (F : D →+* D) :
    F.comp (ringHomOfIsAdicComplete hp) = ringHomOfIsAdicComplete hp :=
  ringHom_ext_of_isHausdorff hp _ _

/-- In a ring killed by p, maps from the p-adic integers coincide. -/
theorem ringHom_ext_of_natCast_eq_zero (hp : (p : D) = 0) (f g : ℤ_[p] →+* D) : f = g :=
  ringHom_ext_of_isHausdorff (J := ⊥) (by simpa using hp) f g

end PadicInt
