/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardSaturationTor
import TauCeti.RingTheory.PicardGroup.Submodule

/-!
# Derived reduction of transversal Nygaard modules

There are no higher Tor corrections when reducing the steps, quotients
and grades of a transversal prism modulo powers of the prism ideal or of p.
-/

public section

open CategoryTheory CategoryTheory.Limits Ideal

universe u

namespace TauCeti.Prism.IsTransversal

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {B : Type u} [CommRing B] [DeltaRing p B]
  {P : Prism p B} (hP : P.IsTransversal)

local notation "φ" => DeltaRing.frobenius p B
local notation "J" => Prism.ideal P
local notation "N" => fil φ J
local notation "G" => gr φ J
local notation "D" => span {(p : B)}

include hP

private theorem projective_prime_pow (r : ℕ) : Module.Projective B ↥(D ^ r) := by
  rw [Ideal.span_singleton_pow]
  have h : Function.Injective (LinearMap.toSpanSingleton B B ((p : B) ^ r)) := by
    intro x y he
    apply hP.isLeftRegular_natCast.pow r
    exact (mul_comm _ x).trans (he.trans (mul_comm y _))
  exact Module.Projective.of_equiv
    ((LinearEquiv.ofInjective _ h).trans
      (LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton _)))

omit hP in
/-- Nygaard steps are Tor-independent of the prism thickenings. -/
theorem isZero_Tor_nygaard_ideal_pow (r n i : ℕ) :
    IsZero (((Tor (ModuleCat.{u} B) (i + 1)).obj (ModuleCat.of B (N n))).obj
      (ModuleCat.of B (B ⧸ J ^ r))) :=
  isZero_Tor_step _ _ i

/-- Nygaard quotients are Tor-independent of the prism thickenings. -/
theorem isZero_Tor_quotient_nygaard_ideal_pow (r n i : ℕ) :
    IsZero (((Tor (ModuleCat.{u} B) (i + 1)).obj (ModuleCat.of B (B ⧸ N n))).obj
      (ModuleCat.of B (B ⧸ J ^ r))) :=
  isZero_Tor_quotient_of_inf_eq_mul _ _ (hP.ideal_pow_inf_nygaard r n) i

/-- Nygaard grades are Tor-independent of the prism thickenings. -/
theorem isZero_Tor_gr_nygaard_ideal_pow (r n i : ℕ) :
    IsZero (((Tor (ModuleCat.{u} B) (i + 1)).obj (ModuleCat.of B (G n))).obj
      (ModuleCat.of B (B ⧸ J ^ r))) :=
  isZero_Tor_grade_of_inf_eq_mul _ (N n) _ (fil_antitone n.le_succ)
    (hP.ideal_pow_inf_nygaard r (n + 1)) i

/-- Nygaard steps have no higher Tor with the prime power quotients. -/
theorem isZero_Tor_nygaard_natCast_pow (r n i : ℕ) :
    IsZero (((Tor (ModuleCat.{u} B) (i + 1)).obj (ModuleCat.of B (N n))).obj
      (ModuleCat.of B (B ⧸ D ^ r))) := by
  have := hP.projective_prime_pow r
  exact isZero_Tor_step _ _ i

/-- Nygaard quotients have no higher Tor with the prime power quotients. -/
theorem isZero_Tor_quotient_nygaard_natCast_pow (r n i : ℕ) :
    IsZero (((Tor (ModuleCat.{u} B) (i + 1)).obj (ModuleCat.of B (B ⧸ N n))).obj
      (ModuleCat.of B (B ⧸ D ^ r))) := by
  have := hP.projective_prime_pow r
  exact isZero_Tor_quotient_of_inf_eq_mul _ _ (hP.natCast_pow_inf_nygaard r n) i

/-- Nygaard grades have no higher Tor with the prime power quotients. -/
theorem isZero_Tor_gr_nygaard_natCast_pow (r n i : ℕ) :
    IsZero (((Tor (ModuleCat.{u} B) (i + 1)).obj (ModuleCat.of B (G n))).obj
      (ModuleCat.of B (B ⧸ D ^ r))) := by
  have := hP.projective_prime_pow r
  exact isZero_Tor_grade_of_inf_eq_mul _ (N n) _ (fil_antitone n.le_succ)
    (hP.natCast_pow_inf_nygaard r (n + 1)) i

end TauCeti.Prism.IsTransversal
