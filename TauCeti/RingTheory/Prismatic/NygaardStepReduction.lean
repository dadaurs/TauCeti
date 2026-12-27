/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardTwistedReduction
public import TauCeti.RingTheory.Prismatic.NygaardStepTransport
public import TauCeti.RingTheory.Prismatic.NygaardFiniteBaseChange

-- Identify the chosen prism orientation and the canonical Frobenius transport.
import all TauCeti.RingTheory.Prismatic.NygaardPrismBaseChange

/-!
# Checking the conjugate step comparison on the derived special fibre

It suffices to know that the ordinary quotient map carries the proposed
steps into one another and induces isomorphisms on their derived special
fibres. The required compatibility with the twisted ambient module follows
from the calculation of the canonical map on that quotient.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe w w' v v' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  {f : A →+* B} {φ : A →+* A} {ψ : B →+* B} {I : Ideal B}
  (hf : f.comp φ = ψ.comp f) (hI : I.FG) (hB : IsDerivedComplete I B)
  (hψ : I ≤ I.comap ψ) (d : A)
  {C : Submodule A (twist φ (A ⧸ span {d}))}
  {D : Submodule B (twist ψ (B ⧸ span {f d}))}

local notation "R" => ModuleCat.restrictScalars f

/-- Restrict the canonical quotient map to a pair of steps. -/
@[expose] def stepMap (hle : ∀ x : C, twistQuotientMap hf d x.val ∈ D) :
    ModuleCat.of A C ⟶ (R).obj (.of B D) :=
  ModuleCat.ofHom (X := ModuleCat.of A C) (Y := (R).obj (.of B D))
    { toFun := fun x ↦ ⟨twistQuotientMap hf d x.val, hle x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (twistQuotientMap hf d).hom x.val y.val)
      map_smul' := fun r x ↦ Subtype.ext (map_smul (twistQuotientMap hf d).hom r x.val) }

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  [HasDerivedCategory.{v} (ModuleCat.{u} (B ⧸ I))]

local notation "L" => derivedExtendScalars (Ideal.Quotient.mk I)

/-- Detect invertibility of the completed lift by reducing the uncompleted
map. The derived tensor products at the special fibre are unrestricted. -/
theorem isIso_derivedCompletedLift_iff {X : ModuleCat.{u} A} {Y : ModuleCat.{u} B}
    (hY : IsDerivedComplete I Y) (g : X ⟶ (R).obj Y) :
    IsIso (derivedCompletedLift f hI hY g) ↔ IsIso ((L).map (scalarLift g)) := by
  rw [isIso_from_completion_iff hI _ (derivedComplete_singleFunctor_iff.mpr hY) 0
    (isLE_transport (derivedCompletedBaseChange I hI f) X) inferInstance]
  exact iff_of_eq (congrArg (fun u ↦ IsIso ((L).map u)) (unit_comp_lift hI hY g))

variable [IsIso ((homologyFunctor (ModuleCat B) 0).map
  (completedRelativeFrobenius hf hI hB hψ))]

/-- Construct the compatible step isomorphism from its special fibre. -/
def StepComparison.ofReduction (hd : IsRegular d) (hD : IsDerivedComplete I D)
    (hle : ∀ x : C, twistQuotientMap hf d x.val ∈ D)
    (hr : IsIso ((L).map (scalarLift (stepMap hf d (C := C) (D := D) hle)))) :
    StepComparison (canonicalFrobeniusTransport hf hI hB hψ d) hd C D := by
  let g := stepMap hf d (C := C) (D := D) hle
  have := (isIso_derivedCompletedLift_iff hI (Y := ModuleCat.of B D) hD g).mpr hr
  exact StepComparison.ofMap hf hI hB hψ d hd hD g (by ext; rfl)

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
  (hc : ∀ i, (gradeToTwist (DeltaRing.frobenius p A) d.isRegular i).hom.range = C i)
  (hD : ∀ i, IsDerivedComplete (span {(p : B)} ⊔ Q.ideal) (D i))
  (hle : ∀ (i : ℕ) (x : C i), twistQuotientMap f.comp_frobenius d.gen x.val ∈ D i)
  [HasDerivedCategory.{v} (ModuleCat.{u} (B ⧸ (span {(p : B)} ⊔ Q.ideal)))]

local notation "L" => derivedExtendScalars (Ideal.Quotient.mk J)
local notation "g" i => stepMap f.comp_frobenius d.gen (C := C i) (D := D i) (hle i)

/-- The compatible comparisons of conjugate steps from derived reduction. -/
def compareStepsOfReduction (hr : ∀ i, IsIso ((L).map (scalarLift (g i)))) (n : ℕ) :
    StepComparison a d.isRegular (C n) (D n) :=
  StepComparison.ofReduction f.comp_frobenius _ Q.isDerivedComplete Q.le_comap_frobenius
    d.gen d.isRegular (hD n) (hle n) (hr n)

/-- The completed Nygaard comparison obtained by testing the proposed
steps on the derived special fibre. -/
def nygaardIsoOfReduction (hr : ∀ i, IsIso ((L).map (scalarLift (g i)))) (n : ℕ) :
    (transport T).obj (.of A (M n)) ≅ (S).obj (.of B (N n)) :=
  f.nygaardStepIso d hc (f.compareStepsOfReduction d hD hle hr) n

local notation "m" => derivedFilMap f.comp_frobenius f.map_ideal_le

include hc hD in
/-- The canonical map is an isomorphism after derived reduction at every power. -/
theorem isIso_power_of_step_reduction (hr : ∀ i, IsIso ((L).map (scalarLift (g i))))
    (r n : ℕ) [HasDerivedCategory.{v'} (ModuleCat.{u} (B ⧸ J ^ r))] :
    IsIso ((derivedExtendScalars (Ideal.Quotient.mk (J ^ r))).map (m n)) := by
  rw [f.derivedFilMap_eq_of_steps d hc (f.compareStepsOfReduction d hD hle hr)]
  exact isIso_map_from_completion ((Submodule.fg_span_singleton _).sup Q.fg_ideal)
    (Ideal.Quotient.mk (J ^ r)) (n := r) (by rw [Ideal.mk_ker]) _

include hc hD in
/-- The induced map on the iterated derived limits for the parameters
`p` and the prism generator is an isomorphism. -/
theorem isIso_limit_of_step_reduction (hr : ∀ i, IsIso ((L).map (scalarLift (g i))))
    [HasDerivedCategory.{v'} (ModuleTower.{u} B)] (n : ℕ) :
    IsIso ((powerQuotientLimit (p : B) ⋙ powerQuotientLimit (d.map f).gen).map (m n)) := by
  have h : IsIso ((derivedCompletion J
      ((Submodule.fg_span_singleton _).sup Q.fg_ideal)).map (m n)) := by
    rw [f.derivedFilMap_eq_of_steps d hc (f.compareStepsOfReduction d hD hle hr), Functor.map_comp]
    erw [← derivedCompletionUnit_app_derivedCompletion_obj, isIso_comp_right_iff,
      isIso_derivedCompletionUnit_app_iff]
    exact derivedComplete_derivedCompletion_obj _ _ _
  have aux (K : Ideal B) (hK : K.FG) (hk : K = span {(p : B)} ⊔ span {(d.map f).gen})
      (h : IsIso ((derivedCompletion K hK).map (m n))) :
      IsIso ((powerQuotientLimit (p : B) ⋙ powerQuotientLimit (d.map f).gen).map (m n)) := by
    subst K
    exact (NatIso.isIso_map_iff (derivedCompletionPairIsoLimit _ _ hK) _).mp h
  exact aux J _ (by rw [(d.map f).ideal_eq]) h

end TauCeti.Prism.Hom
