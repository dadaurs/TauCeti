/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.RingTheory.RingHom.VCover
import TauCeti.RingTheory.RingHom.VCover.Pi

/-!
# Ideals and v-covers

If a finite family of ring homomorphisms `f k : A → B k` is jointly a v-cover, then an ideal of `A`
which generates the unit ideal of every `B k` is the unit ideal. On spectra: a closed subset of
`Spec A` whose preimages in all `Spec (B k)` are empty is empty.

## Main statements

* `RingHom.IsVCover.eq_top_of_forall_map_eq_top`

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 2.1.
-/

public section

universe u

/-- Let `f k : A → B k` be a finite family of ring homomorphisms such that `A → ∏ B k` is a v-cover.
An ideal of `A` which generates the unit ideal of every `B k` is the unit ideal. -/
theorem RingHom.IsVCover.eq_top_of_forall_map_eq_top {κ : Type} [_root_.Finite κ] {A : Type u}
    [CommRing A] {B : κ → Type u} [∀ k, CommRing (B k)] {f : ∀ k, A →+* B k}
    (hf : (RingHom.pi f).IsVCover) {I : Ideal A} (hI : ∀ k, I.map (f k) = ⊤) : I = ⊤ := by
  by_contra h
  obtain ⟨m, hm, hIm⟩ := I.exists_le_maximal h
  let _ := Ideal.Quotient.field m
  -- The residue field of a maximal ideal containing `I` lifts to some `B k`.
  obtain ⟨k, h⟩ := RingHom.hasValuativeLift_pi_iff.mp
    ((RingHom.isVCover_iff_forall_hasValuativeLift _).mp hf (A ⧸ m) (Ideal.Quotient.mk m))
  obtain ⟨W, _, _, _, e, ψ, -, -, hψ⟩ := (RingHom.hasValuativeLift_iff _ _).mp h
  refine RingHom.ker_ne_top ψ (top_le_iff.mp ((hI k).ge.trans (Ideal.map_le_iff_le_comap.mpr ?_)))
  intro a ha
  exact congr($hψ a).trans (by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (hIm ha), map_zero])
