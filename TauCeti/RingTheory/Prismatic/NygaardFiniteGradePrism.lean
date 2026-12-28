/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardFiniteGradeStep

-- Identify the canonical transport of the unit with that of the prism map.
import all TauCeti.RingTheory.Prismatic.NygaardPrismBaseChange
import all TauCeti.RingTheory.Prismatic.NygaardCompletedFrobenius

/-!
# The canonical grade and quotient comparisons of oriented prisms

A source grade identification and compatible conjugate step comparisons
give the canonical maps on grades and on the Nygaard quotient tower after
derived completion. The comparison on H⁰ of the relative Frobenius suffices.
This applies in the situation of Bhatt–Scholze, Proposition 12.8 (3).
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe w w' v u

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B] {P : Prism p A} {Q : Prism p B}
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (f : Hom P Q)

local notation "J" => (span (singleton (p : B)) ⊔ Q.ideal)
local notation "hJ" => Submodule.FG.sup (Submodule.fg_span_singleton (p : B)) Q.fg_ideal
local notation "φ" => DeltaRing.frobenius p A
local notation "ψ" => DeltaRing.frobenius p B
local notation "T" => f.completedExtension
local notation "M" => fil φ P.ideal
local notation "N" => fil ψ Q.ideal
local notation "S" => singleFunctor (ModuleCat B) 0
local notation "U" => derivedCompletedBaseChangeUnitIso J hJ f.toRingHom Q.isDerivedComplete
local notation "η" => derivedCompletionUnit J hJ

/-- The canonical completed grade map exists for any morphism of prisms. -/
abbrev completedGrMap (n : ℕ) :=
  derivedCompletedLift f.toRingHom hJ (Y := ModuleCat.of B (gr ψ Q.ideal n))
    (Q.isDerivedComplete_nygaard_gr n) (grMap f.comp_frobenius f.map_ideal_le n)

variable (d : P.Orientation)
  [IsIso ((homologyFunctor (ModuleCat B) 0).map f.completedFrobenius)]
  {C : ℕ → Submodule A (twist (DeltaRing.frobenius p A) (A ⧸ span {d.gen}))}
  {D : ℕ → Submodule B (twist (DeltaRing.frobenius p B) (B ⧸ span {(d.map f).gen}))}
  (hc : ∀ i, (gradeToTwist (DeltaRing.frobenius p A) d.isRegular i).hom.range = C i)
  (e : ∀ i, StepComparison (f.nygaardTransport d) d.isRegular (C i) (D i))

include hc e in
/-- The target step identification follows from the comparison on steps. -/
theorem isIso_completedGrMap_of_steps (n : ℕ) : IsIso (f.completedGrMap n) := by
  suffices ∀ (L : Ideal A) (K : Ideal B) (h : L.map f.toRingHom ≤ K)
      (hg : IsDerivedComplete J (gr ψ K n)), L = span {d.gen} → K = span {(d.map f).gen} →
      IsIso (derivedCompletedLift f.toRingHom hJ (Y := ModuleCat.of B (gr ψ K n)) hg
        (grMap f.comp_frobenius h n)) from
    this _ _ _ _ d.ideal_eq (d.map f).ideal_eq
  rintro _ _ _ hg rfl rfl
  exact isIso_completedGrMap_of_step f.comp_frobenius hJ Q.isDerivedComplete
    Q.le_comap_frobenius d.isRegular (d.map f).isRegular hc
    (f.image_of_step_comparison d hc e) n (e n) hg

/-- The isomorphism on grades induced by the ordinary map on the rings. -/
def nygaardGradeIsoOfSteps (n : ℕ) :
    (transport T).obj (.of A (gr φ P.ideal n)) ≅ (S).obj (ModuleCat.of B (gr ψ Q.ideal n)) :=
  have := f.isIso_completedGrMap_of_steps d hc e n
  asIso (f.completedGrMap n)

local notation "G" => f.nygaardGradeIsoOfSteps d hc e
local notation "E" => f.nygaardStepIso d hc e

theorem derivedGrMap_eq_of_steps (n : ℕ) :
    derivedGrMap f.comp_frobenius f.map_ideal_le n = (η).app _ ≫ (G n).hom :=
  (unit_comp_lift hJ (Y := ModuleCat.of B (gr ψ Q.ideal n))
    (Q.isDerivedComplete_nygaard_gr n) (grMap f.comp_frobenius f.map_ideal_le n)).symm

/-- The grade isomorphism respects projection from the Nygaard ideal. -/
theorem nygaardGradeIsoOfSteps_proj (n : ℕ) :
    (transport T).map (grProj φ P.ideal n) ≫ (G n).hom =
      (E n).hom ≫ (S).map (grProj ψ Q.ideal n) := by
  have ht : derivedComplete J ((S).obj (.of B (gr ψ Q.ideal n))) :=
    derivedComplete_singleFunctor_iff.mpr (Q.isDerivedComplete_nygaard_gr n)
  apply (ht.bijective_derivedCompletionUnit_app_comp hJ
    ((derivedExtendScalars f.toRingHom).obj ((singleFunctor _ 0).obj (.of A (M n))))).injective
  change (η).app _ ≫ (transport T).map _ ≫ _ = (η).app _ ≫ (E n).hom ≫ _
  rw [← Category.assoc, ← Category.assoc ((η).app _), ← f.derivedFilMap_eq_of_steps d hc e]
  refine (congrArg (· ≫ (G n).hom) ((η).naturality
    ((transport (derivedExtendScalars f.toRingHom)).map (grProj φ P.ideal n))).symm).trans ?_
  erw [Category.assoc, ← f.derivedGrMap_eq_of_steps d hc e]
  exact derivedGrMap_proj f.comp_frobenius f.map_ideal_le n

/-- The tower comparison obtained from the same step data. -/
def nygaardQuotientIsoOfSteps (n : ℕ) :
    (transport T).obj (.of A (A ⧸ M n)) ≅ (S).obj (ModuleCat.of B (B ⧸ N n)) :=
  transportQuotientIso T U (f.transportIdeal_nygaard d hc e n)
    (isGE_transport_quotient T M fil_zero fil_antitone (f.isGE_transport_nygaard_gr d hc e) n)

local notation "V" => f.nygaardQuotientIsoOfSteps d hc e

/-- The quotient comparison respects projection from the prism. -/
theorem nygaardQuotientIsoOfSteps_mkQ (n : ℕ) :
    (transport T).map (ModuleCat.ofHom (M n).mkQ) ≫ (V n).hom =
      (U).hom ≫ (S).map (ModuleCat.ofHom (N n).mkQ) :=
  transportQuotientIso_mkQ T U _ _

/-- The quotient comparison respects all transition maps. -/
theorem nygaardQuotientIsoOfSteps_naturality {m n : ℕ} (hmn : m ≤ n) :
    (transport T).map (ModuleCat.ofHom (Submodule.factor
        (show M n ≤ M m from fil_antitone hmn))) ≫ (V m).hom =
      (V n).hom ≫ (S).map (ModuleCat.ofHom (Submodule.factor
        (show N n ≤ N m from fil_antitone hmn))) :=
  transportQuotientIso_naturality T U _ _ _ _ _ _

/-- The quotient comparison respects the graded inclusion. -/
theorem nygaardQuotientIsoOfSteps_grade (n : ℕ) :
    (transport T).map (grToFilQuotient φ P.ideal n) ≫ (V (n + 1)).hom =
      (G n).hom ≫ (S).map (grToFilQuotient ψ Q.ideal n) := by
  apply transport_mkQ_ext T (Submodule.comap (M n).subtype (M (n + 1)))
  change (transport T).map (grProj φ P.ideal n) ≫ _ =
    (transport T).map (grProj φ P.ideal n) ≫ _
  rw [← Category.assoc, ← Functor.map_comp, grProj_grToFilQuotient, Functor.map_comp,
    Category.assoc, nygaardQuotientIsoOfSteps_mkQ, ← Category.assoc,
    ← nygaardStepIso_subtype f d hc e, Category.assoc, ← Functor.map_comp,
    ← grProj_grToFilQuotient, Functor.map_comp, ← Category.assoc,
    ← nygaardGradeIsoOfSteps_proj, Category.assoc]

/-- The canonical derived quotient map factors by the quotient comparison. -/
theorem derivedFilQuotientMap_eq_of_steps (n : ℕ) :
    derivedFilQuotientMap f.comp_frobenius f.map_ideal_le n = (η).app _ ≫ (V n).hom := by
  have : (derivedExtendScalars f.toRingHom).RightTExact TStructure.t TStructure.t :=
    Functor.RightTExact.mk _ _ _ fun X hX ↦ isLE_derivedExtendScalars f.toRingHom X 0 hX
  apply transport_mkQ_ext (derivedExtendScalars f.toRingHom) (M n)
  rw [derivedFilQuotientMap_mkQ, ← unit_comp_lift hJ (Y := ModuleCat.of B B) Q.isDerivedComplete]
  erw [derivedCompletedLift_unit, Category.assoc, ← nygaardQuotientIsoOfSteps_mkQ f d hc e,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (V n).hom) ((η).naturality _).symm

end TauCeti.Prism.Hom
