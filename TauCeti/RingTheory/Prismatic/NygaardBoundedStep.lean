/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardFlatTransport
public import TauCeti.RingTheory.Prismatic.NygaardBoundedClosure
public import TauCeti.RingTheory.Prismatic.NygaardStepGeneration
import TauCeti.RingTheory.Prismatic.NygaardInductiveDetection

-- Compute the canonical transport on the given orientation.
import all TauCeti.RingTheory.Prismatic.NygaardPrismBaseChange

/-!
# Bounded steps in the twisted prism reduction

If a generator admits a Frobenius preimage, the preimage kills the
twisted reduction. For a bounded prism all submodules of this reduction
have bounded `p`-power torsion. For quotients the boundedness hypothesis
is separate. It gives separatedness for derived complete quotients and
lower bounds after completely flat transport.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A : Type u} [CommRing A] {I : Ideal A} {p e : A} {X : Type u}
  [AddCommGroup X] [Module A X]

/-- The second generator acts trivially, so separatedness for the first
parameter suffices. -/
theorem isHausdorff_of_pair (hi : I ≤ span {p} ⊔ span {e})
    (he : ∀ x : X, e • x = 0) (hx : IsHausdorff (span {p}) X) :
    IsHausdorff I X := by
  have he' : span {e} • (⊤ : Submodule A X) = ⊥ := by
    rw [← Submodule.le_annihilator_iff, Submodule.annihilator_top]
    exact (span_singleton_le_iff_mem _).mpr (Module.mem_annihilator.mpr he)
  constructor
  intro x h
  apply hx.haus
  intro n
  rw [SModEq.zero]
  have h' := h (n + 1)
  rw [SModEq.zero] at h'
  have hle : I ^ (n + 1) ≤ span {p} ^ n ⊔ span {e} ^ 1 :=
    (Ideal.pow_right_mono hi _).trans Ideal.sup_pow_add_le_pow_sup_pow
  have hh := Submodule.smul_mono hle (le_refl (⊤ : Submodule A X)) h'
  rwa [pow_one, Submodule.sup_smul, he', sup_bot_eq] at hh

end TauCeti.Prismatic.Nygaard

namespace TauCeti.Prism.Orientation

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A] {P : Prism p A}
  (d : P.Orientation) {e : A} (he : DeltaRing.frobenius p A e = d.gen)
  (C : Submodule A (twist (DeltaRing.frobenius p A) (A ⧸ span {d.gen})))

local notation "I" => (span (singleton (p : A)) ⊔ P.ideal)
local notation "φ" => DeltaRing.frobenius p A
local notation "V" => twist φ (A ⧸ span (singleton d.gen))

include he in
theorem le_sup_preimage : I ≤ span {(p : A)} ⊔ span {e} := by
  rw [d.ideal_eq, ← he]
  refine sup_le le_sup_left ((span_singleton_le_iff_mem _).mpr ?_)
  rw [← Ideal.span_union, Set.singleton_union]
  exact (DeltaRing.isFrobeniusLift_frobenius p A).mem_span_natCast_self e

include he in
theorem smul_twist_zero (x : V) : e • x = 0 := by
  change Ideal.Quotient.mk (span {d.gen}) (φ e) * (show A ⧸ span {d.gen} from x) = 0
  rw [he, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), zero_mul]

include he in
theorem smul_twist_quotient_zero (x : V ⧸ C) : e • x = 0 := by
  obtain ⟨x, rfl⟩ := C.mkQ_surjective x
  rw [← map_smul, d.smul_twist_zero he, map_zero]

/-- The torsion bound on the prism descends to submodules of the twist. -/
theorem bounded_twist_submodule (hP : P.IsBounded) :
    ∃ k : ℕ, ∀ x : C, (p : A) ^ (k + 1) • x = 0 → (p : A) ^ k • x = 0 := by
  obtain ⟨k, hk⟩ := P.isBounded_iff.mp hP
  rw [d.ideal_eq] at hk
  refine ⟨k, fun x hx ↦ Subtype.ext ?_⟩
  have heq (n : ℕ) : (p : A) ^ n • (x : V) =
      (p : A ⧸ span {d.gen}) ^ n * (show A ⧸ span {d.gen} from x.val) := by
    change Ideal.Quotient.mk (span {d.gen}) (φ ((p : A) ^ n)) *
      (show A ⧸ span {d.gen} from x.val) = _
    rw [map_pow, map_natCast, map_pow, map_natCast]
  have ht : (p : A) ^ (k + 1) • (x : V) = 0 := congrArg Subtype.val hx
  rw [heq] at ht
  exact (heq k).trans (hk _ ⟨k + 1, ht⟩)

include he in
theorem isHausdorff_twist_quotient (hc : IsDerivedComplete I C) {k : ℕ}
    (ht : ∀ x : V ⧸ C, (p : A) ^ (k + 1) • x = 0 → (p : A) ^ k • x = 0) :
    IsHausdorff I (V ⧸ C) := by
  have hv := isDerivedComplete_twist_quotient P.isDerivedComplete P.le_comap_frobenius d.gen
  have hq := hc.quotient_range hv C.subtype
  rw [Submodule.range_subtype] at hq
  exact isHausdorff_of_pair (d.le_sup_preimage he) (d.smul_twist_quotient_zero he C)
    ((hq.of_le le_sup_left).isHausdorff_span_singleton_of_bounded_torsion ht)

end TauCeti.Prism.Orientation

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard TauCeti.DerivedDeRham
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B] {P : Prism p A} {Q : Prism p B}
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (f : Hom P Q) (d : P.Orientation) [IsIso ((homologyFunctor (ModuleCat B) 0).map
    f.completedFrobenius)]
  {C : Submodule A (twist (DeltaRing.frobenius p A) (A ⧸ span {d.gen}))}
  {D : Submodule B (twist (DeltaRing.frobenius p B) (B ⧸ span {(d.map f).gen}))}

local notation "I" => (span (singleton (p : A)) ⊔ P.ideal)
local notation "J" => (span (singleton (p : B)) ⊔ Q.ideal)
local notation "φ" => DeltaRing.frobenius p A
local notation "V" => twist φ (A ⧸ span (singleton d.gen))

/-- Under complete flatness, generation modulo `p` suffices when the
ambient twisted quotient has bounded torsion. -/
def compareBoundedStep (hP : P.IsBounded)
    (hf : IsCompletelyFlatModule A I ((ModuleCat.restrictScalars f.toRingHom).obj (.of B B)))
    {e : A} (he : φ e = d.gen) (hD : IsDerivedComplete J D)
    (hle : ∀ x : C, twistQuotientMap f.comp_frobenius d.gen x.val ∈ D)
    (hspan : (⊤ : Submodule B D) ≤ Submodule.span B (Set.range (fun x : C ↦
      (show D from stepMap f.comp_frobenius d.gen (C := C) (D := D) hle x))) ⊔
        (p : B) • (⊤ : Submodule B D))
    {k : ℕ} (ht : ∀ x : V ⧸ C, (p : A) ^ (k + 1) • x = 0 → (p : A) ^ k • x = 0) :
    StepComparison (f.nygaardTransport d) d.isRegular C D := by
  have hp : (p : B) ∈ J := Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
  have h := isGE_transport_of_completelyFlat ((Submodule.fg_span_singleton _).sup Q.fg_ideal)
    f.toRingHom hf f.map_completionIdeal p hp e (d.le_sup_preimage he)
  refine StepComparison.ofSpan f.comp_frobenius _ Q.isDerivedComplete Q.le_comap_frobenius
    d.gen d.isRegular hD hle hp hspan
    ?_
    (h (.of A (V ⧸ C)) (d.smul_twist_quotient_zero he C) k ht)
  obtain ⟨m, hm⟩ := d.bounded_twist_submodule C hP
  exact h (.of A C) (fun x ↦ Subtype.ext (d.smul_twist_zero he x.val)) m hm

end TauCeti.Prism.Hom
