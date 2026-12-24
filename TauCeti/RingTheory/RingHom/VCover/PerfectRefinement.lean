/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsPerfectClosure
public import TauCeti.RingTheory.RingHom.VCover

import TauCeti.RingTheory.Perfect.IsPRadical.Pi
import TauCeti.RingTheory.RingHom.VCover.IsPRadical

/-!
# Refinement of v-covers by perfect rings

Let `A → B k` be a finite family of ring homomorphisms which is jointly a v-cover, such that `p = 0`
in every `B k`, for a prime number `p`. The perfections `B k → C k` are `p`-radical homomorphisms,
hence v-covers, so the family `A → C k` is again jointly a v-cover. Consequently a statement that is
local for the v-topology and stable under base change can be checked on families of perfect rings.

## Main result

* `RingHom.IsVCover.exists_perfectRing_isPRadical`: a finite v-covering family is refined by a
  v-covering family of perfect rings, through `p`-radical homomorphisms.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 2.
-/

public section

universe u

variable (p : ℕ) [Fact p.Prime]

/-- A ring in which `p = 0` has a `p`-radical homomorphism to a perfect ring: its perfection. -/
private theorem exists_perfectRing_isPRadical {B : Type u} [CommRing B] (hB : (p : B) = 0) :
    ∃ (C : Type u) (_ : CommRing C) (_ : PerfectRing C p) (j : B →+* C), IsPRadical j p := by
  -- Mathlib's `PerfectClosure` needs `CharP B p`, which excludes the zero ring.
  cases subsingleton_or_nontrivial B
  · exact ⟨B, _, ⟨Function.injective_of_subsingleton _, fun x ↦ ⟨x, Subsingleton.elim _ _⟩⟩,
      .id B, ⟨fun x ↦ ⟨0, x, Subsingleton.elim _ _⟩, fun x _ ↦ by
        rw [Subsingleton.elim x 0]
        exact zero_mem _⟩⟩
  · have : CharP B p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hB
    exact ⟨PerfectClosure B p, inferInstance, inferInstance, PerfectClosure.of B p, inferInstance⟩

/-- **Refinement by perfect rings.** Let `f k : A →+* B k` be a finite family which is jointly a
v-cover, with `p = 0` in every `B k`. There are perfect rings `C k` and `p`-radical homomorphisms
`j k : B k →+* C k` such that the family of the composites `A → B k → C k` is jointly a v-cover. -/
theorem RingHom.IsVCover.exists_perfectRing_isPRadical {A : Type u} [CommRing A] {ι : Type}
    [_root_.Finite ι] {B : ι → Type u} [∀ k, CommRing (B k)] {f : ∀ k, A →+* B k}
    (hf : (RingHom.pi f).IsVCover) (hB : ∀ k, (p : B k) = 0) :
    ∃ (C : ι → Type u) (_ : ∀ k, CommRing (C k)) (_ : ∀ k, PerfectRing (C k) p)
      (j : ∀ k, B k →+* C k), (∀ k, IsPRadical (j k) p) ∧
        (RingHom.pi fun k ↦ (j k).comp (f k)).IsVCover := by
  choose C _ _ j _ using fun k ↦ _root_.exists_perfectRing_isPRadical p (hB k)
  have := IsPRadical.pi j p
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact ⟨C, _, ‹_›, j, ‹_›, hf.comp
    (.of_isPRadical (RingHom.pi fun k ↦ (j k).comp (Pi.evalRingHom B k)) p)⟩
