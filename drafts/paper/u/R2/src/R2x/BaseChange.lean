/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.RingHom.VCover

import TauCeti.RingTheory.RingHom.VCover.Pi
import TauCeti.RingTheory.RingHom.VCover.ValuativeLift

/-!
# Base change of finite v-covering families

Let `A → B k` be a finite family of ring homomorphisms which is jointly a v-cover, that is,
`A → ∏ k, B k` is a v-cover. For every `A`-algebra `C` the family `C → C ⊗[A] B k` is again jointly
a v-cover (`RingHom.IsVCover.pi_algebraMap_tensorProduct`). For a single homomorphism this is
`RingHom.IsVCover.isStableUnderBaseChange`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 2.1.
-/

public section

open TensorProduct

universe u

/-- **Base change of finite v-covering families.** If the finite family `A → B k` is jointly a
v-cover, then so is the family `C → C ⊗[A] B k`, for every `A`-algebra `C`. -/
theorem RingHom.IsVCover.pi_algebraMap_tensorProduct {A C : Type u} [CommRing A] [CommRing C]
    [Algebra A C] {κ : Type} [_root_.Finite κ] {B : κ → Type u} [∀ k, CommRing (B k)]
    [∀ k, Algebra A (B k)] (h : (RingHom.pi fun k ↦ algebraMap A (B k)).IsVCover) :
    (RingHom.pi fun k ↦ algebraMap C (C ⊗[A] B k)).IsVCover := by
  refine (isVCover_iff_forall_hasValuativeLift _).mpr fun V _ _ _ φ ↦ ?_
  obtain ⟨k, hk⟩ := hasValuativeLift_pi_iff.mp
    ((isVCover_iff_forall_hasValuativeLift _).mp h V (φ.comp (algebraMap A C)))
  exact hasValuativeLift_pi_iff.mpr ⟨k, hk.tensorProduct⟩
