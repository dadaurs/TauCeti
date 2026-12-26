/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import TauCeti.RingTheory.RingHom.VCover

import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.RingHom.VCover.Equalizer

/-!
# Units in the Amitsur complex

Let `B` be an algebra over a commutative ring `A` such that `A →+* B` is injective and
`A → B → B ⊗[A] B` is exact, where the second map is `b ↦ b ⊗ 1 - 1 ⊗ b`. This file shows that the
sequence of unit groups `1 → Aˣ → Bˣ ⇉ (B ⊗[A] B)ˣ` is then exact as well: a unit `u` of `B` comes
from a unit of `A`, which is unique, if and only if `u ⊗ 1 = 1 ⊗ u`. Injectivity is needed: for the
quotient map `ℤ → ZMod 5` the class of `2` is a unit with `2 ⊗ 1 = 1 ⊗ 2`, and it does not come from
a unit of `ℤ`.

Faithfully flat algebras have the two properties. So do v-covers `A →+* B`, not assumed flat, with
`A` a perfect ring and `B` reduced. The unit group of `A` is the automorphism group of the structure
sheaf of `Spec A`, so the statement is descent of the automorphisms of the trivial line bundle along
`Spec B ⟶ Spec A`.

## Main results

* `Algebra.IsEffective.existsUnique_unitsMap_algebraMap_eq_iff`: the general statement.
* `RingHom.IsVCover.existsUnique_unitsMap_algebraMap_eq_iff_of_perfectRing`: the case of a v-cover
  of a perfect ring.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (i), in degree zero.
-/

public section

universe u

open TensorProduct

/-- Let `A` be a commutative ring and `B` an `A`-algebra, not necessarily commutative, such that
`A →+* B` is injective and `A` is the equalizer of the two coprojections `B ⇉ B ⊗[A] B`. A unit `u`
of `B` is the image of a unit of `A`, which is then unique, if and only if `u ⊗ 1 = 1 ⊗ u`. -/
theorem Algebra.IsEffective.existsUnique_unitsMap_algebraMap_eq_iff {A B : Type*} [CommRing A]
    [Ring B] [Algebra A B] (h : Algebra.IsEffective A B)
    (hinj : Function.Injective (algebraMap A B)) (u : Bˣ) :
    (∃! a : Aˣ, Units.map (algebraMap A B : A →* B) a = u) ↔
      (u : B) ⊗ₜ[A] (1 : B) = 1 ⊗ₜ (u : B) := by
  -- A unit `b` comes from `A` if and only if `b ⊗ 1 = 1 ⊗ b`.
  have hmem (b : B) : b ⊗ₜ[A] (1 : B) = 1 ⊗ₜ b ↔ ∃ a, algebraMap A B a = b := by
    rw [← sub_eq_zero, ← Algebra.TensorProduct.includeLeftSubRight_apply]
    exact h b
  refine ⟨fun ⟨a, ha, _⟩ ↦ (hmem _).2 ⟨a, congrArg Units.val ha⟩, fun hu ↦ ?_⟩
  obtain ⟨a, ha⟩ := (hmem _).1 hu
  -- The inverse of `u` is also in the equalizer.
  obtain ⟨b, hb⟩ := (hmem ↑u⁻¹).1 <| by
    have key : IsUnit ((u : B) ⊗ₜ[A] (1 : B)) :=
      u.isUnit.map (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B)
    apply key.mul_left_cancel
    conv_rhs => rw [hu]
    simp
  have hab : a * b = 1 := hinj (by rw [map_mul, ha, hb, Units.mul_inv, map_one])
  exact ⟨.mkOfMulEqOne a b hab, Units.ext ha, fun c hc ↦ Units.map_injective hinj
    (hc.trans (Units.ext ha.symm))⟩

/-- Let `A` be a perfect ring and `A →+* B` a v-cover with `B` reduced. A unit `u` of `B` is the
image of a unit of `A`, which is then unique, if and only if `u ⊗ 1 = 1 ⊗ u` in `B ⊗[A] B`. No
flatness is assumed. -/
theorem RingHom.IsVCover.existsUnique_unitsMap_algebraMap_eq_iff_of_perfectRing {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B] (p : ℕ) [Fact p.Prime] [PerfectRing A p] [IsReduced B]
    (h : (algebraMap A B).IsVCover) (u : Bˣ) :
    (∃! a : Aˣ, Units.map (algebraMap A B : A →* B) a = u) ↔
      (u : B) ⊗ₜ[A] (1 : B) = 1 ⊗ₜ (u : B) :=
  have := TauCeti.isReduced_of_perfectRing A p
  have hAB := h.isEffective_of_perfectRing p (Fact.out : p.Prime).ne_one
  hAB.existsUnique_unitsMap_algebraMap_eq_iff h.injective u
