/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.FaithfulDetection
public import TauCeti.RingTheory.Prismatic.NygaardConjugateComparison

/-!
# Detecting the image of divided Frobenius after completed base change

Suppose the image is contained in a given conjugate filtration step. When
the grade and the step are derived complete, the reverse inclusion can be
tested after completed extension to a cover faithfully flat on special fibres.
A compatible comparison of the conjugate step suffices to identify its image
inside the twisted reduction. This is the image detection argument for
Bhatt–Scholze, Proposition 12.8 (4).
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
  [Algebra (A ⧸ I) (B ⧸ J)] [Module.FaithfullyFlat (A ⧸ I) (B ⧸ J)]
  (hsq : (algebraMap (A ⧸ I) (B ⧸ J)).comp (Ideal.Quotient.mk I) =
    (Ideal.Quotient.mk J).comp f)

local notation "G" => transportH0 (derivedCompletedBaseChange J hJ f)

include hI hsq in
/-- Detect equality of images when the comparison submodule still embeds after
transport. Neither the ambient module nor the extension need be flat. -/
theorem range_eq_of_completed_extension {M V : ModuleCat.{u} A} (g : M ⟶ V)
    (C : Submodule A V) (hM : IsDerivedComplete I M) (hC : IsDerivedComplete I C)
    (hle : g.hom.range ≤ C) (hinj : Function.Injective ((G).map (ModuleCat.ofHom C.subtype)))
    (he : ((G).map g).hom.range = ((G).map (ModuleCat.ofHom C.subtype)).hom.range) :
    g.hom.range = C := by
  let u : M ⟶ ModuleCat.of A C :=
    ModuleCat.ofHom (g.hom.codRestrict C (fun x ↦ hle ⟨x, rfl⟩))
  have h : u ≫ ModuleCat.ofHom C.subtype = g := by ext; rfl
  have hepi : Epi ((G).map u) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro y
    have hy : (G).map (ModuleCat.ofHom C.subtype) y ∈ ((G).map g).hom.range :=
      he.symm ▸ (show _ ∈ ((G).map (ModuleCat.ofHom C.subtype)).hom.range from ⟨y, rfl⟩)
    rw [← h, Functor.map_comp] at hy
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, hinj hx⟩
  have hs := (ModuleCat.epi_iff_surjective u).mp
    (epi_of_completed_extension hI hJ f hsq u hM hC hepi)
  refine le_antisymm hle fun y hy ↦ ?_
  obtain ⟨x, hx⟩ := hs ⟨y, hy⟩
  exact ⟨x, congrArg Subtype.val hx⟩

variable {φ : A →+* A} {ψ : B →+* B} {d : A} {b : B}

include hI hsq in
/-- The source image equals the conjugate step precisely when the divided
Frobenius transported to H⁰ has the specified target step as its image. -/
theorem range_gradeToTwist_iff_completed
    (a : FrobeniusTransport (transportH0 (derivedCompletedBaseChange J hJ f)) φ ψ d b)
    (hd : IsRegular d) (i : ℕ) (C : Submodule A (twist φ (A ⧸ span {d})))
    (D : Submodule B (twist ψ (B ⧸ span {b}))) (e : StepComparison a hd C D)
    (hg : IsDerivedComplete I (gr φ (span {d}) i)) (hc : IsDerivedComplete I C)
    (hle : (gradeToTwist φ hd i).hom.range ≤ C) :
    (gradeToTwist φ hd i).hom.range = C ↔
      Set.range (fun x ↦ a.modEquiv hd ((G).map (gradeToTwist φ hd i) x)) =
        (D : Set (twist ψ (B ⧸ span {b}))) := by
  rw [← e.range]
  constructor
  · intro he
    let l := ((LinearEquiv.ofInjective (gradeToTwist φ hd i).hom
      (grDividedFrobenius_injective φ hd i)).trans (LinearEquiv.ofEq _ _ he)).toModuleIso
    have hl : gradeToTwist φ hd i = l.hom ≫ ModuleCat.ofHom C.subtype := by ext; rfl
    rw [hl, Functor.map_comp]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨z, rfl⟩ := ((G).mapIso l).toLinearEquiv.surjective x
      exact ⟨z, rfl⟩
  · intro he
    have : Mono (ModuleCat.ofHom D.subtype) :=
      (ModuleCat.mono_iff_injective _).mpr D.subtype_injective
    have hm : Mono ((G).map (ModuleCat.ofHom C.subtype)) := mono_of_mono_fac e.comm
    refine range_eq_of_completed_extension hI hJ f hsq _ _ hg hc hle
      ((ModuleCat.mono_iff_injective _).mp hm) ?_
    apply SetLike.coe_injective
    apply Set.image_injective.mpr (a.modEquiv hd).injective
    change (a.modEquiv hd) '' Set.range ((G).map (gradeToTwist φ hd i)) =
      (a.modEquiv hd) '' Set.range ((G).map (ModuleCat.ofHom C.subtype))
    rw [← Set.range_comp, ← Set.range_comp]
    exact he

include hI hsq in
/-- Under the lower bounds on the transported grades and their ambient quotients,
the image criterion for goodness can be checked on the target. The source image
is only assumed to land in the proposed step. -/
theorem range_gradeToTwist_iff_target
    (a : FrobeniusTransport (transportH0 (derivedCompletedBaseChange J hJ f)) φ ψ d b)
    (hd : IsRegular d) (hb : IsRegular b)
    (hgr : ∀ n, ((transport (derivedCompletedBaseChange J hJ f)).obj
      (.of A (gr φ (span {d}) n))).IsGE 0)
    (hq : ∀ n, ((transport (derivedCompletedBaseChange J hJ f)).obj
      (.of A (twist φ (A ⧸ span {d}) ⧸ (gradeToTwist φ hd n).hom.range))).IsGE 0)
    (i : ℕ) (C : Submodule A (twist φ (A ⧸ span {d})))
    (D : Submodule B (twist ψ (B ⧸ span {b}))) (e : StepComparison a hd C D)
    (hg : IsDerivedComplete I (gr φ (span {d}) i)) (hc : IsDerivedComplete I C)
    (hle : (gradeToTwist φ hd i).hom.range ≤ C) :
    (gradeToTwist φ hd i).hom.range = C ↔ (gradeToTwist ψ hb i).hom.range = D := by
  rw [range_gradeToTwist_iff_completed hI hJ f hsq a hd i C D e hg hc hle]
  have he := a.eq_fil hd hb hgr
    (injective_transport_grade hd (fun n ↦ (gradeToTwist φ hd n).hom.range) (fun _ ↦ rfl) hq)
  have hr := (range_of_eq hb he (a.le_fil hd) i).trans (a.range_grade hd hb hgr i)
  change Set.range (fun x ↦ (show B ⧸ span {b} from
    a.modEquiv hd ((G).map (gradeToTwist φ hd i) x))) = _ ↔ _
  rw [← hr]
  constructor
  · exact fun h ↦ SetLike.coe_injective h
  · intro h
    subst D
    rfl

end TauCeti.Prismatic.Nygaard
