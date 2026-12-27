/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Completion
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.DerivedLimit
public import TauCeti.CategoryTheory.ObjectProperty.Reflective

/-!
# Derived completion at two generators by iterated derived limits

In the prismatic application of Bhatt–Scholze, Proposition 12.8 (3), the
ideal of completion has generators `p` and `d`. Completing successively at
their powers computes this reflection. Each tower uses derived quotients
and a derived limit, so the formula retains higher Tor and derived limit
terms even without regularity of the sequence.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe w w' u

namespace TauCeti

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]
  (x y : A) (hI : (span {x} ⊔ span {y}).FG)

local notation "Cx" => derivedCompletionAt (Submonoid.powers x)
local notation "Cy" => derivedCompletionAt (Submonoid.powers y)
local notation "ux" => derivedCompletionAtUnit (Submonoid.powers x)
local notation "uy" => derivedCompletionAtUnit (Submonoid.powers y)

private theorem complete_pair (M : DerivedCategory (ModuleCat.{u} A)) :
    derivedComplete (span {x} ⊔ span {y}) ((Cy).obj ((Cx).obj M)) := by
  rw [derivedComplete_sup, ← derivedCompleteAt_powers, ← derivedCompleteAt_powers]
  exact ⟨derivedCompleteAt_derivedCompletionAt_obj_of_derivedCompleteAt _ _
    (derivedCompleteAt_derivedCompletionAt_obj _ _), derivedCompleteAt_derivedCompletionAt_obj _ _⟩

private theorem local_pair (M : DerivedCategory (ModuleCat.{u} A)) :
    (derivedComplete (span {x} ⊔ span {y})).isLocal
      ((ux).app M ≫ (uy).app ((Cx).obj M)) := by
  intro N hN
  rw [derivedComplete_sup, ← derivedCompleteAt_powers, ← derivedCompleteAt_powers] at hN
  obtain ⟨hx, hy⟩ := hN
  have h := (derivedCompleteAt.bijective_derivedCompletionAtUnit_app_comp M hx).comp
    (derivedCompleteAt.bijective_derivedCompletionAtUnit_app_comp ((Cx).obj M) hy)
  simpa only [Category.assoc, Function.comp_def] using h

/-- Derived completion at `(x,y)` is the composite of the two principal completions. -/
def derivedCompletionPairIso :
    derivedCompletion (span {x} ⊔ span {y}) hI ≅ Cx ⋙ Cy :=
  NatIso.ofComponents (fun M ↦ (derivedCompletionAdjunction _ hI).isoOfIsLocal _
    (local_pair x y M) (complete_pair x y M)) fun {M N} f ↦ by
      apply (derivedCompletionAdjunction _ hI).map_comp_isoOfIsLocal_hom
      rw [Category.assoc, Functor.comp_map, derivedCompletionAtUnit_app_comp_map,
        ← Category.assoc, derivedCompletionAtUnit_app_comp_map, Category.assoc]

@[reassoc]
theorem derivedCompletionPairIso_unit (M : DerivedCategory (ModuleCat.{u} A)) :
    (derivedCompletionUnit _ hI).app M ≫ (derivedCompletionPairIso x y hI).hom.app M =
      (ux).app M ≫ (uy).app ((Cx).obj M) :=
  (derivedCompletionAdjunction _ hI).unit_app_comp_isoOfIsLocal_hom _ (local_pair x y M)
    (complete_pair x y M)

open Finset ModuleTower CategoryTheory.Functor

variable [HasDerivedCategory.{w'} (ModuleTower.{u} A)]

omit [HasDerivedCategory (ModuleCat A)] [HasDerivedCategory (ModuleTower A)] in
private theorem powers_cofinal (i : ℕ) (s : A) (hs : s ∈ Submonoid.powers x) :
    ∃ j ≥ i, s ∣ ∏ _k ∈ Ico i j, x := by
  obtain ⟨n, rfl⟩ := hs
  exact ⟨i + n, by lia, by simp⟩

/-- Derived inverse limit over the tower of derived quotients by powers of `x`. -/
abbrev powerQuotientLimit :=
  derivedQuotientTower (fun _ ↦ x) ⋙ derivedLimit A

/-- Comparison with the derived limit of the power quotient tower. -/
def completionAtPowersIsoLimit :
    derivedCompletionAt (Submonoid.powers x) ≅ powerQuotientLimit x :=
  derivedCompletionAtIsoDerivedLimit _ _ (fun _ ↦ Submonoid.mem_powers _) (powers_cofinal x)

/-- The two-generator completion is computed by iterated derived limits over
the derived quotient towers, first for `x` and then for `y`. -/
def derivedCompletionPairIsoLimit :
    derivedCompletion (span {x} ⊔ span {y}) hI ≅ powerQuotientLimit x ⋙ powerQuotientLimit y :=
  derivedCompletionPairIso x y hI ≪≫
    isoWhiskerRight (completionAtPowersIsoLimit x) _ ≪≫
    isoWhiskerLeft _ (completionAtPowersIsoLimit y)

@[reassoc]
theorem completionAtPowersIsoLimit_unit (M : DerivedCategory (ModuleCat.{u} A)) :
    (ux).app M ≫ (completionAtPowersIsoLimit x).hom.app M =
      (toDerivedLimitQuotientTower (fun _ ↦ x)).app M :=
  derivedCompletionAtUnit_app_comp_derivedCompletionAtIsoDerivedLimit_hom_app _ _ _ _ M

/-- The comparison sends the completion unit to the two canonical tower maps. -/
@[reassoc]
theorem derivedCompletionPairIsoLimit_unit (M : DerivedCategory (ModuleCat.{u} A)) :
    (derivedCompletionUnit _ hI).app M ≫ (derivedCompletionPairIsoLimit x y hI).hom.app M =
      (toDerivedLimitQuotientTower (fun _ ↦ x)).app M ≫
        (toDerivedLimitQuotientTower (fun _ ↦ y)).app ((powerQuotientLimit x).obj M) := by
  simp only [derivedCompletionPairIsoLimit, Iso.trans_hom, NatTrans.comp_app,
    isoWhiskerRight_hom, isoWhiskerLeft_hom, whiskerRight_app, whiskerLeft_app]
  rw [← Category.assoc, derivedCompletionPairIso_unit, Category.assoc, ← Category.assoc
    ((uy).app _), derivedCompletionAtUnit_app_comp_map, Category.assoc,
    completionAtPowersIsoLimit_unit, ← Category.assoc, completionAtPowersIsoLimit_unit]

end TauCeti
