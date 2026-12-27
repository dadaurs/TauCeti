/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardPrismBaseChange

/-!
# From conjugate base change to Nygaard base change

For Bhatt–Scholze, Proposition 12.8 (3), suppose the completed relative
Frobenius is invertible and the conjugate steps have compatible derived
base change isomorphisms. Compatibility means that the inclusions into
the twisted reductions commute on H⁰. Regularity of the generator then
gives the necessary bound on the conjugate quotients. We deduce the
completed comparison for Nygaard and the precise image statement in
the target. The conjugate steps here are specified submodules, with
the scalar twist included in their ambient module.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure Ideal

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  {φ : A →+* A} {ψ : B →+* B} {d : A} {b : B}
  {F : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B)}
  [F.CommShift ℤ] [F.IsTriangulated] [F.RightTExact t t]

/-- The isomorphism on H⁰ induced by a comparison to a discrete target. -/
abbrev discreteH0 {X : ModuleCat.{u} A} {Y : ModuleCat.{u} B}
    (e : (transport F).obj X ≅ (singleFunctor _ 0).obj Y) :
    (transportH0 F).obj X ≅ Y :=
  (homologyFunctor _ 0).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso _ 0).app _

/-- Derived base change of a submodule of the twisted reduction, compatible with
its inclusion. This definition makes no reference to Nygaard ideals. -/
structure StepComparison (a : FrobeniusTransport (transportH0 F) φ ψ d b)
    (hd : IsRegular d) (C : Submodule A (twist φ (A ⧸ span {d})))
    (D : Submodule B (twist ψ (B ⧸ span {b}))) where
  iso : (transport F).obj (.of A C) ≅ (singleFunctor _ 0).obj (.of B D)
  comm : (transportH0 F).map (ModuleCat.ofHom C.subtype) ≫ (a.modEquiv hd).toModuleIso.hom =
    (discreteH0 iso).hom ≫ ModuleCat.ofHom D.subtype

namespace StepComparison

variable {a : FrobeniusTransport (transportH0 F) φ ψ d b} {hd : IsRegular d}
  {C : Submodule A (twist φ (A ⧸ span {d}))} {D : Submodule B (twist ψ (B ⧸ span {b}))}
  (e : StepComparison a hd C D)

include e in
theorem isGE : ((transport F).obj (.of A C)).IsGE 0 :=
  t.isGE_of_iso e.iso.symm 0

include e in
theorem isGE_quotient (hb : IsRegular b) (ht : ((transport F).obj (twist φ A)).IsGE 0) :
    ((transport F).obj (.of A (twist φ (A ⧸ span {d}) ⧸ C))).IsGE 0 := by
  have : Mono (ModuleCat.ofHom D.subtype) :=
    (ModuleCat.mono_iff_injective _).mpr D.subtype_injective
  exact isGE_transport_of_mono F C.shortExact_quotientShortComplex e.isGE
    (a.isGE_twistMod hd hb ht) (mono_of_mono_fac e.comm)

include e in
theorem range :
    Set.range (fun x ↦ (show B ⧸ span {b} from
      a.modEquiv hd ((transportH0 F).map (ModuleCat.ofHom C.subtype) x))) =
        (D : Set (twist ψ (B ⧸ span {b}))) := by
  have eq (x) : a.modEquiv hd ((transportH0 F).map (ModuleCat.ofHom C.subtype) x) =
      ((discreteH0 e.iso).hom x).val :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e.comm) x
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact Eq.mpr (congrArg (· ∈ D) (eq x)) ((discreteH0 e.iso).hom x).property
  · intro hy
    obtain ⟨x, hx⟩ := (discreteH0 e.iso).toLinearEquiv.surjective ⟨y, hy⟩
    exact ⟨x, (eq x).trans (congrArg Subtype.val hx)⟩

end StepComparison

end TauCeti.Prismatic.Nygaard

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B] {P : Prism p A} {Q : Prism p B}
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]

/-- Shift comparison for an arbitrary ideal of completion. -/
abbrev baseChangeShift (I : Ideal B) (hI : I.FG) (g : A →+* B) :
    (derivedCompletedBaseChange I hI g).CommShift ℤ := inferInstance

private theorem baseChangeTriangulated (I : Ideal B) (hI : I.FG) (g : A →+* B) :
    (derivedCompletedBaseChange I hI g).IsTriangulated := inferInstance

instance completedExtensionCommShift (f : Hom P Q) : f.completedExtension.CommShift ℤ :=
  baseChangeShift _ _ f.toRingHom

instance completedExtensionTriangulated (f : Hom P Q) :
    f.completedExtension.IsTriangulated :=
  baseChangeTriangulated _ _ f.toRingHom

instance completedExtensionRightTExact (f : Hom P Q) :
    f.completedExtension.RightTExact t t :=
  derivedCompletedBaseChangeRightTExact _ _ f.toRingHom

variable (f : Hom P Q) (d : P.Orientation) [IsIso f.completedFrobenius]
  {C : ℕ → Submodule A (twist (DeltaRing.frobenius p A) (A ⧸ span {d.gen}))}
  {D : ℕ → Submodule B (twist (DeltaRing.frobenius p B) (B ⧸ span {(d.map f).gen}))}
  (hC : ∀ i, (gradeToTwist (DeltaRing.frobenius p A) d.isRegular i).hom.range = C i)
  (e : ∀ i, StepComparison (f.nygaardTransport d) d.isRegular (C i) (D i))

local notation "φ" => DeltaRing.frobenius p A
local notation "ψ" => DeltaRing.frobenius p B

/-- The relative Frobenius comparison gives discreteness of the transported twist. -/
theorem isGE_completedTwist :
    ((transport f.completedExtension).obj (twist φ A)).IsGE 0 :=
  t.isGE_of_iso (asIso f.completedFrobenius).symm 0

/-- The target Nygaard ideal is the derived completed base change of the source ideal
when the conjugate filtration steps satisfy compatible derived base change. -/
def completedNygaardIsoOfSteps (i : ℕ) :
    (transport f.completedExtension).obj (.of A (fil φ P.ideal i)) ≅
      (singleFunctor _ 0).obj (ModuleCat.of B (fil ψ Q.ideal i)) :=
  f.completedNygaardIso d C hC (fun j ↦ (e j).isGE)
    (fun j ↦ (e j).isGE_quotient (d.map f).isRegular f.isGE_completedTwist) i

include hC e in
/-- The target divided Frobenius on the grade has image the specified target
conjugate step, in the twisted module structure. -/
theorem range_gradeToTwist_of_steps (i : ℕ) :
    (gradeToTwist ψ (d.map f).isRegular i).hom.range = D i := by
  apply SetLike.coe_injective
  exact (range_grDividedFrobenius_transport d.isRegular C hC (f.nygaardTransport d)
    (d.map f).isRegular (fun j ↦ (e j).isGE)
    (fun j ↦ (e j).isGE_quotient (d.map f).isRegular f.isGE_completedTwist) i).trans (e i).range

end TauCeti.Prism.Hom
