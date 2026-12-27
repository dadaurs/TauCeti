/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardCompletedBaseChange
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.BaseChangeLift

/-!
# The canonical completed relative Frobenius

For an equivariant map of rings, adjunction gives a canonical morphism
from the derived completed base change of the twisted source to the
twisted target. Its compatibility with the ring Frobenius and with
multiplication by a generator uses only naturality. An isomorphism
on H⁰ therefore gives the twisted comparison for Nygaard base change.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  {f : A →+* B} {φ : A →+* A} {ψ : B →+* B} {I : Ideal B}
  (hf : f.comp φ = ψ.comp f) (hI : I.FG) (hB : IsDerivedComplete I B)
  (hψ : I ≤ I.comap ψ)

/-- The given ring map as a linear map between twists. -/
def twistMap : twist φ A ⟶ (ModuleCat.restrictScalars f).obj (twist ψ B) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars f).obj (twist ψ B))
    (X := twist φ A)
    { toFun := f
      map_add' := map_add f
      map_smul' := fun r x ↦ (map_mul f (φ r) x).trans
        (congrArg (· * f x) (RingHom.congr_fun hf r)) }

include hB hψ in
/-- The twisted ring remains derived complete if Frobenius preserves the ideal. -/
theorem isDerivedComplete_twist : IsDerivedComplete I (twist ψ B) :=
  isDerivedComplete_iff.mpr fun r hr ↦ by
    have he : ⇑(telescope (twist ψ B) r) = ⇑(telescope B (ψ r)) := by
      funext x n
      rw [telescope_apply]
      exact (telescope_apply (ψ r) (show ℕ → B from x) n).symm
    rw [he]
    exact hB.bijective (hψ hr)

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]

local notation "T" => derivedCompletedBaseChange I hI f
local notation "S" => singleFunctor (ModuleCat B) 0
local notation "H" => homologyFunctor (ModuleCat B) 0

/-- Relative Frobenius from the derived completed tensor product. -/
def completedRelativeFrobenius :
    (transport T).obj (twist φ A) ⟶ (S).obj (twist ψ B) :=
  derivedCompletedLift f hI (isDerivedComplete_twist hB hψ) (twistMap hf)

theorem completedRelativeFrobenius_comm :
    (transport T).map (toTwist φ) ≫ completedRelativeFrobenius hf hI hB hψ =
      (derivedCompletedBaseChangeUnitIso I hI f hB).hom ≫ (S).map (toTwist ψ) := by
  have he : toTwist φ ≫ twistMap hf =
      Functor.LaxMonoidal.ε (ModuleCat.restrictScalars f) ≫
        (ModuleCat.restrictScalars f).map (toTwist ψ) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change f (toTwist φ x) = toTwist ψ (Functor.LaxMonoidal.ε (ModuleCat.restrictScalars f) x)
    rw [ModuleCat.restrictScalars_η]
    exact (congrArg f (toTwist_apply φ x)).trans
      ((RingHom.congr_fun hf x).trans (toTwist_apply ψ (f x)).symm)
  unfold completedRelativeFrobenius transport
  rw [← derivedCompletedLift_unit, derivedCompletedLift_post _ _ _ _
    (isDerivedComplete_twist hB hψ), Functor.comp_map, derivedCompletedLift_pre, he]

theorem completedRelativeFrobenius_mul (d : A) :
    (transport T).map (twistMul φ d) ≫ completedRelativeFrobenius hf hI hB hψ =
      completedRelativeFrobenius hf hI hB hψ ≫ (S).map (twistMul ψ (f d)) := by
  have he : twistMul φ d ≫ twistMap hf =
      twistMap hf ≫ (ModuleCat.restrictScalars f).map (twistMul ψ (f d)) := by
    ext x
    exact map_mul f d x
  unfold completedRelativeFrobenius transport
  rw [derivedCompletedLift_post _ _ _ _ (isDerivedComplete_twist hB hψ),
    Functor.comp_map, derivedCompletedLift_pre, he]

private theorem homology_square {X Y : DerivedCategory (ModuleCat.{u} B)}
    {P Q : ModuleCat.{u} B} {g : X ⟶ Y} {i : X ⟶ (S).obj P} {j : Y ⟶ (S).obj Q}
    {k : P ⟶ Q} (h : g ≫ j = i ≫ (S).map k) :
    (H).map g ≫ (H).map j ≫ (singleFunctorCompHomologyFunctorIso _ 0).hom.app Q =
      ((H).map i ≫ (singleFunctorCompHomologyFunctorIso _ 0).hom.app P) ≫ k := by
  rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc,
    Category.assoc]
  exact congrArg (_ ≫ ·) ((singleFunctorCompHomologyFunctorIso _ 0).hom.naturality k)

/-- The canonical twisted comparison only requires invertibility on H⁰. -/
def canonicalFrobeniusTransport (d : A)
    [IsIso ((H).map (completedRelativeFrobenius hf hI hB hψ))] :
    FrobeniusTransport (transportH0 T) φ ψ d (f d) where
  unit := (H).mapIso (derivedCompletedBaseChangeUnitIso I hI f hB) ≪≫
    (singleFunctorCompHomologyFunctorIso _ 0).app _
  twisted := asIso ((H).map (completedRelativeFrobenius hf hI hB hψ)) ≪≫
    (singleFunctorCompHomologyFunctorIso _ 0).app _
  comm := homology_square (completedRelativeFrobenius_comm hf hI hB hψ)
  mul := homology_square (completedRelativeFrobenius_mul hf hI hB hψ d)

end TauCeti.Prismatic.Nygaard
