/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardGoodTransport
public import TauCeti.RingTheory.Prismatic.NygaardInductiveDetection

/-!
# Detecting goodness of an ideal family after completed extension

For Bhatt–Scholze, Proposition 12.8 (4), begin with a family satisfying
the divisibility bound. Goodness of the target family gives the target
image calculation. Inductive detection first recovers the source images
for the Nygaard filtration, so the transported Nygaard ideals embed in
the target ring on H⁰. Surjectivity onto these ideals now descends to
the given family. No discreteness assumption on its transport is needed.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe w w' v v' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  {I : Ideal A} {J : Ideal B} (hI : I.FG) (hJ : J.FG) (f : A →+* B)
  [HasDerivedCategory.{v} (ModuleCat.{u} (A ⧸ I))]
  [HasDerivedCategory.{v'} (ModuleCat.{u} (B ⧸ J))]

local notation "T" => derivedCompletedBaseChange J hJ f
local notation "G" => transportH0 T

include hI in
/-- Detect equality of nested derived complete ideals when the larger
one still embeds on H⁰ and the two transported images coincide. -/
theorem eq_of_transportIdeal_eq (red : FaithfulReduction f I J)
    (u : (G).obj (.of A A) ≅ ModuleCat.of B B) {K L : Ideal A} (h : K ≤ L)
    (hk : IsDerivedComplete I K) (hl : IsDerivedComplete I L)
    (hinj : Function.Injective ((G).map (ModuleCat.ofHom L.subtype)))
    (he : transportIdeal T u K = transportIdeal T u L) : K = L := by
  let _ := red.alg
  have := red.flat
  let j := ModuleCat.ofHom (Submodule.inclusion h)
  have hepi : Epi ((G).map j) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro y
    have hy : transportInclusion T u L y ∈ transportIdeal T u K := by
      rw [he]
      exact ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, hinj ?_⟩
    rw [← ModuleCat.comp_apply, ← Functor.map_comp]
    exact u.toLinearEquiv.injective hx
  have hs := (ModuleCat.epi_iff_surjective j).mp
    (epi_of_completed_extension hI hJ f red.comm j hk hl hepi)
  refine le_antisymm h fun x hx ↦ ?_
  obtain ⟨y, hy⟩ := hs ⟨x, hx⟩
  exact (show (y : A) = x from congrArg Subtype.val hy) ▸ y.property

end TauCeti.Prismatic.Nygaard

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B] {P : Prism p A} {Q : Prism p B}
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  [HasDerivedCategory.{v} (ModuleCat.{u} (A ⧸ (span {(p : A)} ⊔ P.ideal)))]
  [HasDerivedCategory.{v'} (ModuleCat.{u} (B ⧸ (span {(p : B)} ⊔ Q.ideal)))]
  (f : Hom P Q) (d : P.Orientation)
  [IsIso ((homologyFunctor (ModuleCat B) 0).map f.completedFrobenius)]

local notation "I" => (span (singleton (p : A)) ⊔ P.ideal)
local notation "J" => (span (singleton (p : B)) ⊔ Q.ideal)
local notation "φ" => DeltaRing.frobenius p A
local notation "ψ" => DeltaRing.frobenius p B

open TauCeti.DerivedDeRham

/-- Detection of both injectivity and image for a derived complete family
satisfying Frobenius divisibility. -/
theorem goodForSteps_iff_transport
    (hf : IsCompletelyFaithfullyFlatModule A I
      ((ModuleCat.restrictScalars f.toRingHom).obj (.of B B)))
    {C : ℕ → Submodule A (twist φ (A ⧸ span {d.gen}))}
    {D : ℕ → Submodule B (twist ψ (B ⧸ span {(d.map f).gen}))}
    (e : ∀ i, StepComparison (f.nygaardTransport d) d.isRegular (C i) (D i))
    (hc : ∀ i, IsDerivedComplete I (C i))
    (hs : ∀ i, IsHausdorff I (twist φ (A ⧸ span {d.gen}) ⧸ C i))
    (L : ℕ → Ideal A) (hl : ∀ i, L i ≤ fil φ P.ideal i)
    (hL : ∀ i, IsDerivedComplete I (L i)) :
    GoodForSteps d.isRegular L C ↔
      GoodForSteps (d.map f).isRegular (f.transportedIdeals d L) D := by
  refine ⟨fun h ↦ f.good_transportedIdeals d h e, fun h ↦ ?_⟩
  obtain ⟨heq, hi⟩ := goodForSteps_iff.mp h
  have hg := (f.all_grade_images_iff d hf e hc hs).mpr hi
  rw [← (d.map f).ideal_eq] at heq
  refine goodForSteps_iff.mpr ⟨?_, hg⟩
  rw [← d.ideal_eq]
  have red := FaithfulReduction.of_complete hf f.map_completionIdeal 1
  rw [pow_one, pow_one] at red
  funext n
  refine eq_of_transportIdeal_eq ((Submodule.fg_span_singleton _).sup P.fg_ideal)
    ((Submodule.fg_span_singleton _).sup Q.fg_ideal) f.toRingHom red
    (f.nygaardTransport d).unit (hl n) (hL n) (P.isDerivedComplete_nygaard n) ?_ ?_
  · exact (shortExact_transportH0_step f.completedExtension (fil φ P.ideal)
      fil_zero fil_antitone (f.isGE_transport_nygaard_gr d hg e) n).moduleCat_injective_f
  · exact (congrFun heq n).trans (f.transportIdeal_nygaard d hg e n).symm

end TauCeti.Prism.Hom
