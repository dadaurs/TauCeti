/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardStepTransport

/-!
# Completed transport of a good filtration

We use the image and injectivity conditions of Bhatt–Scholze,
Proposition 12.8, for a specified family of steps in the twisted
reduction. Recognition implies monotonicity and multiplicativity.
For an arbitrary good filtration the image after transport is good
and the entire derived completed tensor product identifies with that
image ideal, in degree zero.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A : Type u} [CommRing A] {φ : A →+* A} {d : A}

/-- Goodness relative to a specified family of conjugate steps. Only
the image is compared with the step, using the twisted scalar action. -/
structure GoodForSteps (hd : IsRegular d) (M : ℕ → Ideal A)
    (C : ℕ → Submodule A (twist φ (A ⧸ span {d}))) : Prop where
  zero : M 0 = ⊤
  le_fil : ∀ n, M n ≤ fil φ (span {d}) n
  inj : ∀ n, Function.Injective (grDividedFrobeniusOfLE φ hd M le_fil n)
  image : ∀ n, Set.range (grDividedFrobeniusOfLE φ hd M le_fil n) =
    (C n : Set (twist φ (A ⧸ span {d})))

variable {hd : IsRegular d} {M : ℕ → Ideal A} {C : ℕ → Submodule A (twist φ (A ⧸ span {d}))}

theorem GoodForSteps.eq_fil (h : GoodForSteps hd M C) : M = fil φ (span {d}) :=
  (eq_fil_iff_grDividedFrobeniusOfLE_injective φ hd M h.le_fil h.zero).mpr h.inj

theorem GoodForSteps.antitone (h : GoodForSteps hd M C) : Antitone M :=
  h.eq_fil.symm ▸ fil_antitone

theorem GoodForSteps.mul_le (h : GoodForSteps hd M C) (i j : ℕ) :
    M i * M j ≤ M (i + j) := by
  rw [h.eq_fil]
  exact fil_mul_le i j

/-- Recognition separates the underlying ideals from the conjugate image condition. -/
theorem goodForSteps_iff :
    GoodForSteps hd M C ↔ M = fil φ (span {d}) ∧
      ∀ i, (gradeToTwist φ hd i).hom.range = C i := by
  constructor
  · intro h
    exact ⟨h.eq_fil, fun i ↦ SetLike.coe_injective
      ((range_of_eq hd h.eq_fil h.le_fil i).trans (h.image i))⟩
  · rintro ⟨rfl, h⟩
    have hl : ∀ i, fil φ (span {d}) i ≤ fil φ (span {d}) i := fun _ ↦ le_rfl
    refine ⟨fil_zero, hl, (eq_fil_iff_grDividedFrobeniusOfLE_injective φ hd _ hl fil_zero).mp
      rfl, fun i ↦ ?_⟩
    rw [← h i, ← range_of_eq hd rfl hl]
    rfl

end TauCeti.Prismatic.Nygaard

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B] {P : Prism p A} {Q : Prism p B}
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (f : Hom P Q) (d : P.Orientation)
  [IsIso ((homologyFunctor (ModuleCat B) 0).map f.completedFrobenius)]

local notation "J" => (span (singleton (p : B)) ⊔ Q.ideal)
local notation "φ" => DeltaRing.frobenius p A
local notation "ψ" => DeltaRing.frobenius p B

local notation "T" => f.completedExtension
local notation "a" => f.nygaardTransport d
local notation "M" => fil φ P.ideal
local notation "N" => fil ψ Q.ideal
local notation "S" => singleFunctor (ModuleCat B) 0

variable {C : ℕ → Submodule A (twist (DeltaRing.frobenius p A) (A ⧸ span {d.gen}))}
  {D : ℕ → Submodule B (twist (DeltaRing.frobenius p B) (B ⧸ span {(d.map f).gen}))}
  {L : ℕ → Ideal A} (h : GoodForSteps d.isRegular L C)
  (e : ∀ i, StepComparison (f.nygaardTransport d) d.isRegular (C i) (D i))

/-- The family of actual image ideals on the target. -/
abbrev transportedIdeals (L : ℕ → Ideal A) : ℕ → Ideal B :=
  transportIdeal T (a).unit ∘ L

include h e in
theorem transportedIdeals_eq : f.transportedIdeals d L = N := by
  have hL := h.eq_fil
  rw [← d.ideal_eq] at hL
  rw [hL]
  exact funext (f.transportIdeal_nygaard d (goodForSteps_iff.mp h).2 e)

include h e in
/-- Property (3) for the system of specified steps, without faithful flatness. -/
theorem good_transportedIdeals :
    GoodForSteps (d.map f).isRegular (f.transportedIdeals d L) D := by
  refine goodForSteps_iff.mpr ⟨?_, f.image_of_step_comparison d (goodForSteps_iff.mp h).2 e⟩
  rw [f.transportedIdeals_eq d h e, ← (d.map f).ideal_eq]

/-- In particular the completed derived tensor of each source ideal
is discrete, with its image in the target ring as underlying module. -/
def goodTransportIso (n : ℕ) :
    (transport T).obj (.of A (L n)) ≅ (S).obj (.of B (f.transportedIdeals d L n)) := by
  have hL := h.eq_fil
  rw [← d.ideal_eq] at hL
  rw [f.transportedIdeals_eq d h e, hL]
  exact f.nygaardStepIso d (goodForSteps_iff.mp h).2 e n

end TauCeti.Prism.Hom
