/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Perfection
import TauCeti.RingTheory.AdicCompletion.RingHom

/-!
# Lifting perfect monoids across a subideal of an ideal of definition

Let `D` be complete for an ideal `I` containing `p`. When `J ≤ I`, a compatible root
system in `D/J` can first be reduced to `D/I` and lifted uniquely to `D`. If `D/J`
is separated for `I`, the lift recovers the given system modulo `J`.

In the application to a bounded prism with ideal `J`, the ideal of definition
is `I = (p) + J`. The reduction `D/J` may have mixed characteristic.
-/

public section

namespace IsAdicComplete

open Ideal

variable {D : Type*} [CommRing D] {p : ℕ} [Fact p.Prime]
  {I J : Ideal D} [IsAdicComplete I D] [IsHausdorff I (D ⧸ J)]
  {M : Type*} [CommMonoid M] [PerfectRing M p]

/-- Reduction modulo a subideal induces a bijection on maps out of a perfect monoid
when the quotient is separated for the ideal of definition. -/
theorem bijective_mk_comp_monoidHom_of_le (hpI : (p : D) ∈ I) (hJI : J ≤ I) :
    Function.Bijective fun f : M →* D ↦ (Ideal.Quotient.mk J : D →* D ⧸ J).comp f := by
  have hM : Function.Surjective fun m : M ↦ m ^ p :=
    PerfectRing.bijective_frobenius.surjective
  have h := bijective_mk_comp_monoidHom (M := M) hpI (le_refl I)
    (fun x hx ↦ Ideal.pow_mem_of_mem _ hx _ (Fact.out : p.Prime).pos)
  constructor
  · intro f g he
    exact h.injective (MonoidHom.ext fun m ↦
      congrArg (Ideal.Quotient.factor hJI) (DFunLike.congr_fun he m))
  intro f
  let y := (Ideal.Quotient.factor hJI : D ⧸ J →* D ⧸ I).comp f
  obtain ⟨x, hx⟩ := h.surjective y
  have : IsHausdorff (I.map (algebraMap D (D ⧸ J))) (D ⧸ J) :=
    IsHausdorff.map_algebraMap_iff.mpr inferInstance
  have hp' : (p : D ⧸ J) ∈ I.map (algebraMap D (D ⧸ J)) := by
    rw [← map_natCast (algebraMap D (D ⧸ J))]
    exact Ideal.mem_map_of_mem _ hpI
  refine ⟨x, IsHausdorff.monoidHom_ext_of_surjective_pow hp' hM fun m ↦ ?_⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (f m)
  have hm : Ideal.Quotient.mk I (x m) = Ideal.Quotient.mk I a := by
    exact (DFunLike.congr_fun hx m).trans (congrArg (Ideal.Quotient.factor hJI) ha.symm)
  change Ideal.Quotient.mk _ (Ideal.Quotient.mk J (x m)) = _
  rw [← ha, Ideal.Quotient.eq, ← map_sub]
  exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp hm)

end IsAdicComplete
