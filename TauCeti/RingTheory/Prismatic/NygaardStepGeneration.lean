/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardStepReduction
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.BaseChangeDensity

/-!
# Identifying a conjugate step from generators

Given lower bounds for the transported step and ambient quotient,
the canonical comparison is an isomorphism if the ordinary images
span the target step modulo one parameter. This does not require
the derived special fibre of the step to be discrete.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

open scoped Pointwise

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  {f : A →+* B} {φ : A →+* A} {ψ : B →+* B} {I : Ideal B}
  (hf : f.comp φ = ψ.comp f) (hI : I.FG) (hB : IsDerivedComplete I B)
  (hψ : I ≤ I.comap ψ) (d : A)
  {C : Submodule A (twist φ (A ⧸ span {d}))}
  {D : Submodule B (twist ψ (B ⧸ span {f d}))}

local notation "R" => ModuleCat.restrictScalars f

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  [IsIso ((homologyFunctor (ModuleCat B) 0).map
    (completedRelativeFrobenius hf hI hB hψ))]
  (hd : IsRegular d) (hD : IsDerivedComplete I D)
  (hle : ∀ x : C, twistQuotientMap hf d x.val ∈ D)

local notation "T" => derivedCompletedBaseChange I hI f
local notation "a" => canonicalFrobeniusTransport hf hI hB hψ d
local notation "g" => stepMap hf d (C := C) (D := D) hle
local notation "u₀" => completedLiftH0 f hI (Y := ModuleCat.of B D) hD g
local notation "G" => transportH0 T

/-- Compatibility on H⁰ of the canonical map on steps, before proving bijectivity. -/
theorem completedStepH0_comm :
    u₀ ≫ ModuleCat.ofHom D.subtype =
      (G).map (ModuleCat.ofHom C.subtype) ≫ ((a).modEquiv hd).toModuleIso.hom := by
  have hW := isDerivedComplete_twist_quotient hB hψ (f d)
  have he : g ≫ (R).map (ModuleCat.ofHom D.subtype) =
      ModuleCat.ofHom C.subtype ≫ twistQuotientMap hf d := by ext; rfl
  rw [completedLiftH0_post _ _ _ _ hW, he, ← completedTwistQuotientMap_homology]
  unfold completedLiftH0 completedTwistQuotientMap
  rw [← derivedCompletedLift_pre, Functor.map_comp, Category.assoc]
  rfl

/-- The target step is determined by its ordinary generators modulo `b`.
The lower bounds supply discreteness and injectivity, respectively. -/
def StepComparison.ofSpan {b : B} (hb : b ∈ I)
    (hspan : (⊤ : Submodule B D) ≤ Submodule.span B (Set.range (fun x ↦ (show D from g x))) ⊔
      b • (⊤ : Submodule B D))
    (hc : ((transport T).obj (.of A C)).IsGE 0)
    (hq : ((transport T).obj (.of A (twist φ (A ⧸ span {d}) ⧸ C))).IsGE 0) :
    StepComparison a hd C D := by
  have : Epi u₀ := epi_completedLiftH0_of_span f hI hD g hb hspan
  have : Mono ((G).map (ModuleCat.ofHom C.subtype)) :=
    (shortExact_transportH0 T C.shortExact_quotientShortComplex hq).mono_f
  have : Mono u₀ := mono_of_mono_fac (completedStepH0_comm hf hI hB hψ d hd hD hle)
  have : IsIso u₀ := isIso_of_mono_of_epi _
  have := isIso_derivedCompletedLift_of_isoH0 f hI hD g hc
  exact StepComparison.ofMap hf hI hB hψ d hd hD g (by ext; rfl)

end TauCeti.Prismatic.Nygaard
