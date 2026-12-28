/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.CartierGroupoid
public import TauCeti.RingTheory.Prismatic.Gauge.CartierVerschiebung
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Automorphisms of the Hodge–Tate point

The automorphism group of the standard Hodge–Tate divisor identifies
with the kernel of Frobenius on Witt units. This computes the stabilizer
in Bhatt, *Prismatic F-gauges*, Proposition 5.1.14.
-/

public noncomputable section

namespace TauCeti.Prismatic.WCart.Divisor

open CategoryTheory WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] (h : IsNilpotent (p : R))

local notation "A" => WittVector p R
local notation "F" => (WittVector.frobenius : A →+* A)
local notation "G" => MonoidHom.ker (Units.map (RingHom.toMonoidHom F))

/-- An element of the Frobenius kernel acts by scalar multiplication. -/
def hodgeTateHom (u : G) : hodgeTate h ⟶ hodgeTate h := by
  have hu : F u.val.val = 1 := congrArg Units.val (MonoidHom.mem_ker.mp u.property)
  let f : A →ₗ[A] A := LinearMap.mulLeft A u.val.val
  have hf (x : A) : verschiebung (1 : A) * f x = verschiebung 1 * x := by
    change verschiebung (1 : A) * (u.val.val * x) = verschiebung 1 * x
    rw [← mul_assoc, (stabilizes_verschiebung_one_iff _).mpr hu]
  exact ⟨f, LinearMap.ext hf⟩

/-- Kernel action on the standard Hodge–Tate divisor. -/
def hodgeTateAction : G →* Aut (hodgeTate h) where
  toFun u := Aut.of (asIso (hodgeTateHom h u))
  map_one' := by
    refine Aut.ext (Iso.ext (Subtype.ext (LinearMap.ext fun x ↦ ?_)))
    have he (z : A) : 1 * z = z := one_mul z
    exact he x
  map_mul' u v := by
    refine Aut.ext (Iso.ext (Subtype.ext (LinearMap.ext fun x ↦ ?_)))
    have he (z : A) := mul_assoc u.val.val v.val.val z
    exact he x

/-- The action identifies the full automorphism group, on points over
each p-nilpotent ring. -/
def hodgeTateAutEquiv : G ≃* Aut (hodgeTate h) := by
  refine MulEquiv.ofBijective (hodgeTateAction h) ⟨?_, ?_⟩
  · intro u v he
    have he' : u.val.val * 1 = v.val.val * 1 :=
      congrArg (fun a : Aut (hodgeTate h) ↦ a.asIso.hom.val (1 : A)) he
    exact Subtype.ext (Units.ext (by simpa only [mul_one] using he'))
  · intro a
    let f : A →ₗ[A] A := a.asIso.hom.val
    have hf (x : A) : f x = f 1 * x := by
      rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    have hu : IsUnit (f 1) := by
      obtain ⟨x, hx⟩ := (equiv a.asIso.hom).surjective (1 : A)
      exact IsUnit.of_mul_eq_one (x : A) ((hf x).symm.trans hx)
    have hs : verschiebung (1 : A) * f 1 = verschiebung 1 := by
      have he : verschiebung (1 : A) * f 1 = verschiebung 1 * (1 : A) :=
        LinearMap.congr_fun a.asIso.hom.property (1 : A)
      exact he.trans (mul_one _)
    have hm : hu.unit ∈ G :=
      MonoidHom.mem_ker.mpr (Units.ext ((stabilizes_verschiebung_one_iff _).mp hs))
    refine ⟨⟨hu.unit, hm⟩, Aut.ext (Iso.ext (Subtype.ext (LinearMap.ext fun x ↦ ?_)))⟩
    exact (hf x).symm

end TauCeti.Prismatic.WCart.Divisor
