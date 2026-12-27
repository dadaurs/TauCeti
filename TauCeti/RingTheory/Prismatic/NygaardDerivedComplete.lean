/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient
public import TauCeti.RingTheory.Prismatic.Nygaard
public import TauCeti.RingTheory.Prismatic.Prism

import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Derived completeness of Nygaard ideals

For a lift of Frobenius, each Nygaard ideal is the kernel of the composite
with reduction modulo a power of the prism ideal. Restriction of scalars
along this composite gives derived completeness of the kernel. It follows
that each graded module and each finite quotient is derived complete.
This does not assert completeness for the Nygaard filtration itself.
-/

public section

open Ideal

namespace TauCeti

variable {A B : Type*} [CommRing A] [CommRing B] {I J : Ideal A}

/-- The kernel of a ring map is derived complete when source and target are,
using the extended ideal on the target. -/
theorem IsDerivedComplete.ker_ringHom (hA : IsDerivedComplete I A) (f : A →+* B)
    (hB : IsDerivedComplete (I.map f) B) : IsDerivedComplete I (RingHom.ker f) := by
  let := f.toAlgebra
  exact hA.ker (isDerivedComplete_map_iff.mp hB) (Algebra.linearMap A B)

/-- Pullback of a finitely generated ideal along a continuous endomorphism
defines a derived complete module. -/
theorem IsDerivedComplete.comap_of_fg (hA : IsDerivedComplete I A) (hJ : J.FG)
    {f : A →+* A} (hf : I.map f ≤ I) : IsDerivedComplete I (J.comap f) := by
  have h : IsDerivedComplete (I.map (Ideal.Quotient.mk J)) (A ⧸ J) :=
    isDerivedComplete_map_iff.mpr (hA.quotient_of_fg hA hJ)
  have he : J.comap f = RingHom.ker ((Ideal.Quotient.mk J).comp f) := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]
  rw [he]
  apply hA.ker_ringHom
  rw [← Ideal.map_map]
  exact h.of_le (Ideal.map_mono hf)

namespace Prismatic.Nygaard

open DeltaRing

variable {p : ℕ} {φ : A →+* A} (hφ : IsFrobeniusLift p φ)
  (hI : IsDerivedComplete I A) (hp : (p : A) ∈ I) (hJ : J.FG)

include hφ hI hp hJ

/-- Every Nygaard ideal is derived complete for the ambient ideal. -/
theorem isDerivedComplete_fil (n : ℕ) : IsDerivedComplete I (fil φ J n) := by
  rw [fil_def]
  exact hI.comap_of_fg (Ideal.FG.pow hJ) ((hφ.map_le_sup_span_natCast I).trans
    (sup_le le_rfl ((span_singleton_le_iff_mem _).mpr hp)))

/-- Derived completeness of finite Nygaard quotients. -/
theorem isDerivedComplete_quotient_fil (n : ℕ) : IsDerivedComplete I (A ⧸ fil φ J n) := by
  have h := (isDerivedComplete_fil hφ hI hp hJ n).quotient_range hI (fil φ J n).subtype
  rwa [Submodule.range_subtype] at h

/-- Derived completeness of all graded pieces. -/
theorem isDerivedComplete_gr (n : ℕ) : IsDerivedComplete I (gr φ J n) := by
  have h := isDerivedComplete_fil hφ hI hp hJ
  have h' := (h (n + 1)).quotient_range (h n)
    (Submodule.inclusion (fil_antitone (φ := φ) (J := J) n.le_succ))
  rw [Submodule.range_inclusion] at h'
  exact h'

end Prismatic.Nygaard

namespace Prism

open Prismatic.Nygaard DeltaRing

variable {p : ℕ} [Fact p.Prime] [DeltaRing p A] (P : Prism p A)

local notation "I₀" => span {(p : A)} ⊔ P.ideal
local notation "φ" => frobenius p A

/-- Each Nygaard ideal of a prism is derived complete at its ideal of definition. -/
theorem isDerivedComplete_nygaard (n : ℕ) : IsDerivedComplete (I₀) (fil φ P.ideal n) :=
  isDerivedComplete_fil (isFrobeniusLift_frobenius p A) P.isDerivedComplete
    (mem_sup_left (mem_span_singleton_self _)) P.fg_ideal n

/-- Finite Nygaard quotients are derived complete at the prism's ideal of definition. -/
theorem isDerivedComplete_quotient_nygaard (n : ℕ) :
    IsDerivedComplete (I₀) (A ⧸ fil φ P.ideal n) :=
  isDerivedComplete_quotient_fil (isFrobeniusLift_frobenius p A) P.isDerivedComplete
    (mem_sup_left (mem_span_singleton_self _)) P.fg_ideal n

/-- Graded Nygaard pieces are derived complete at the prism's ideal of definition. -/
theorem isDerivedComplete_nygaard_gr (n : ℕ) : IsDerivedComplete (I₀) (gr φ P.ideal n) :=
  isDerivedComplete_gr (isFrobeniusLift_frobenius p A) P.isDerivedComplete
    (mem_sup_left (mem_span_singleton_self _)) P.fg_ideal n

end Prism

end TauCeti
