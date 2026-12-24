/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.Perfect

import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.Perfect.Pi

/-!
# The category of perfect `𝔽_p`-algebras

`TauCeti.PerfAlg p` is the category of perfect commutative rings in which `p = 0`, with all ring
homomorphisms. It contains the zero ring. These are the test rings for the functors of points of
perfect schemes, such as the Witt vector affine Grassmannian and its Schubert varieties. The prime
field, in an arbitrary universe, is `TauCeti.Fp p`.

## Main declarations

* `TauCeti.PerfAlg p`: the category of perfect rings in which `p = 0`.
* `TauCeti.isPerfectFpAlgebra_pi`: a product of such rings is one.
* `TauCeti.PerfAlg.eq_of_forall_isField`: maps to perfect fields detect equality of elements.
* `TauCeti.Fp p`: the field with `p` elements in an arbitrary universe.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 3.2 and Definition 8.1.
-/

public section

open CategoryTheory

universe v u

namespace TauCeti

variable {p : ℕ}

/-- The category of perfect commutative rings in which `p = 0`, including the zero ring. -/
abbrev PerfAlg (p : ℕ) := (isPerfectFpAlgebra.{u} p).FullSubcategory

/-- The prime field `ℤ/p`, in an arbitrary universe. -/
abbrev Fp (p : ℕ) : Type u := ULift.{u} (ZMod p)

/-- A product of perfect rings in which `p = 0` is a perfect ring in which `p = 0`. -/
theorem isPerfectFpAlgebra_pi {κ : Type v} {B : κ → CommRingCat.{u}}
    (hB : ∀ k, isPerfectFpAlgebra p (B k)) :
    isPerfectFpAlgebra p (.of (∀ k, B k)) :=
  have (k : κ) : PerfectRing (B k) p := (isPerfectFpAlgebra_iff.mp (hB k)).1
  isPerfectFpAlgebra_iff.mpr ⟨Pi.perfectRing (fun k ↦ B k) p,
    funext fun k ↦ (isPerfectFpAlgebra_iff.mp (hB k)).2⟩

namespace PerfAlg

/-- An object of `TauCeti.PerfAlg p` is a perfect ring. -/
instance perfectRing (A : PerfAlg.{u} p) : PerfectRing A.obj p :=
  (isPerfectFpAlgebra_iff.mp A.property).1

/-- In an object of `TauCeti.PerfAlg p` we have `p = 0`. -/
theorem natCast_eq_zero (A : PerfAlg.{u} p) : (p : A.obj) = 0 :=
  (isPerfectFpAlgebra_iff.mp A.property).2

/-- An object of `TauCeti.PerfAlg p` is a reduced ring. -/
instance isReduced (A : PerfAlg.{u} p) : IsReduced A.obj :=
  isReduced_of_perfectRing_of_natCast_eq_zero A.natCast_eq_zero

/-- **Perfect fields detect equality of elements of a perfect ring**: two elements are equal if
they have the same image under every map to a perfect field. -/
theorem eq_of_forall_isField [Fact p.Prime] {A : PerfAlg.{u} p} {a b : A.obj}
    (h : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (φ : A ⟶ K), φ.hom.hom a = φ.hom.hom b) :
    a = b := by
  refine sub_eq_zero.mp (eq_zero_of_forall_map_perfectField_eq_zero p A.natCast_eq_zero
    fun K _ _ _ φ ↦ ?_)
  rw [map_sub, sub_eq_zero]
  exact h ⟨.of K, isPerfectFpAlgebra_iff.mpr ⟨‹_›, CharP.cast_eq_zero K p⟩⟩ (Field.toIsField K)
    (ObjectProperty.homMk (CommRingCat.ofHom φ))

end PerfAlg

end TauCeti
