/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardCompletedFrobenius
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.ReductionDetection

/-!
# Canonical derived maps for Nygaard base change

We construct the map on Nygaard ideals directly from the structure map,
before any completeness, Tor or Frobenius comparison hypotheses. We identify
its completed lift with the derived isomorphism of the filtration steps.
The relative Frobenius comparison can itself be tested on a derived
special fibre. These maps concern Bhatt–Scholze, Proposition 12.8 (3).
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe w w' v u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  {f : A →+* B} {φ : A →+* A} {ψ : B →+* B} (hf : f.comp φ = ψ.comp f)
  {J : Ideal A} {K : Ideal B} (hJK : J.map f ≤ K)

/-- The structure map restricted to Nygaard ideals. -/
def filMap (n : ℕ) : ModuleCat.of A (fil φ J n) ⟶
    (ModuleCat.restrictScalars f).obj (ModuleCat.of B (fil ψ K n)) :=
  ModuleCat.ofHom (X := ModuleCat.of A (fil φ J n))
    (Y := (ModuleCat.restrictScalars f).obj (ModuleCat.of B (fil ψ K n)))
    { toFun := fun x ↦ ⟨f x, fil_le_comap_fil hf hJK n x.property⟩
      map_add' := fun x y ↦ Subtype.ext (map_add f (x : A) (y : A))
      map_smul' := fun r x ↦ Subtype.ext (map_mul f r (x : A)) }

theorem filMap_subtype (n : ℕ) :
    filMap hf hJK n ≫ (ModuleCat.restrictScalars f).map (ModuleCat.ofHom (fil ψ K n).subtype) =
      ModuleCat.ofHom (fil φ J n).subtype ≫
        Functor.LaxMonoidal.ε (ModuleCat.restrictScalars f) := by
  ext x
  change f (x : A) = Functor.LaxMonoidal.ε (ModuleCat.restrictScalars f) (x : A)
  rw [ModuleCat.restrictScalars_η]

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]

local notation "S" => singleFunctor (ModuleCat B) 0
local notation "R" => ModuleCat.restrictScalars f

/-- Derived scalar extension of a semilinear map, before completion. -/
def scalarLift {X : ModuleCat.{u} A} {Y : ModuleCat.{u} B} (g : X ⟶ (R).obj Y) :
    (transport (derivedExtendScalars f)).obj X ⟶ (S).obj Y :=
  ((derivedExtendScalarsAdj f).homEquiv _ _).symm
    ((singleFunctor _ 0).map g ≫ ((R).mapDerivedCategorySingleFunctor 0).inv.app Y)

/-- The canonical map on derived base change of a filtration step. -/
abbrev derivedFilMap (n : ℕ) := scalarLift (filMap hf hJK n)

/-- Relative Frobenius on the derived tensor, before completion. -/
abbrev derivedRelativeFrobenius := scalarLift (twistMap hf)

variable {I : Ideal B} (hI : I.FG) (hB : IsDerivedComplete I B) (hψ : I ≤ I.comap ψ)

theorem unit_comp_lift {X : ModuleCat.{u} A} {Y : ModuleCat.{u} B}
    (hY : IsDerivedComplete I Y) (g : X ⟶ (R).obj Y) :
    (derivedCompletionUnit I hI).app _ ≫ derivedCompletedLift f hI hY g = scalarLift g := by
  apply ((derivedExtendScalarsAdj f).homEquiv _ _).injective
  rw [scalarLift, Equiv.apply_symm_apply]
  rw [← derivedCompletedHomEquiv_apply _ _ _ (derivedComplete_singleFunctor_iff.mpr hY)
    (derivedCompletedLift f hI hY g), derivedCompletedHomEquiv_lift]

/-- Invertibility of the completed relative Frobenius is equivalent to
invertibility of the uncompleted map on the derived special fibre. -/
theorem isIso_completedRelativeFrobenius_iff
    [HasDerivedCategory.{v} (ModuleCat.{u} (B ⧸ I))] :
    IsIso (completedRelativeFrobenius hf hI hB hψ) ↔
      IsIso ((derivedExtendScalars (Ideal.Quotient.mk I)).map (derivedRelativeFrobenius hf)) := by
  rw [isIso_from_completion_iff hI _ (derivedComplete_singleFunctor_iff.mpr
    (isDerivedComplete_twist hB hψ)) 0
    (isLE_transport (derivedCompletedBaseChange I hI f) (twist φ A)) inferInstance]
  exact iff_of_eq (congrArg (fun u ↦ IsIso ((derivedExtendScalars (Ideal.Quotient.mk I)).map u))
    (unit_comp_lift hI (isDerivedComplete_twist hB hψ) (twistMap hf)))

omit [HasDerivedCategory (ModuleCat A)] [HasDerivedCategory (ModuleCat B)] in
/-- Image of a principal ideal under the structure map. -/
theorem map_span_le (f : A →+* B) (d : A) : (span {d}).map f ≤ span {f d} := by
  rw [Ideal.map_span, Set.image_singleton]

variable [IsIso ((homologyFunctor (ModuleCat B) 0).map
    (completedRelativeFrobenius hf hI hB hψ))]
  {d : A} (hd : IsRegular d) (hb : IsRegular (f d))
  (C : ℕ → Submodule A (twist φ (A ⧸ span {d})))
  (hC : ∀ i, (gradeToTwist φ hd i).hom.range = C i)
  (hc : ∀ i, ((transport (derivedCompletedBaseChange I hI f)).obj (.of A (C i))).IsGE 0)
  (hq : ∀ i, ((transport (derivedCompletedBaseChange I hI f)).obj
    (.of A (twist φ (A ⧸ span {d}) ⧸ C i))).IsGE 0)

local notation "E" => completedFilIso hd C hC f I hI
  (canonicalFrobeniusTransport hf hI hB hψ d) hb hc hq hB
local notation "T" => derivedCompletedBaseChange I hI f

/-- The comparison constructed by recognition is the canonical map
from scalar extension, factored through completion. -/
theorem derivedFilMap_eq (n : ℕ) :
    derivedFilMap hf (map_span_le f d) n =
      (derivedCompletionUnit I hI).app _ ≫ (E n).hom := by
  have ht : IsDerivedComplete I (fil ψ (span {f d}) n) :=
    derivedComplete_singleFunctor_iff.mp ((derivedComplete I).prop_of_iso (E n)
      (derivedComplete_derivedCompletion_obj _ _ _))
  rw [derivedFilMap, ← unit_comp_lift hI (Y := ModuleCat.of B (fil ψ (span {f d}) n)) ht]
  congr 1
  have : ((T).obj ((singleFunctor _ 0).obj (.of A (fil φ (span {d}) n)))).IsLE 0 :=
    isLE_transport T (.of A (fil φ (span {d}) n))
  let j := ModuleCat.ofHom (fil ψ (span {f d}) n).subtype
  have : Mono j := (ModuleCat.mono_iff_injective _).mpr (Submodule.subtype_injective _)
  apply (homAddEquivOfIsLE _).injective
  apply (cancel_mono j).mp
  rw [← homAddEquivOfIsLE_comp, ← homAddEquivOfIsLE_comp]
  congr 1
  dsimp only [j]
  rw [completedFilIso_subtype, derivedCompletedLift_post _ _ _ _ (Y' := ModuleCat.of B B) hB,
    filMap_subtype, ← derivedCompletedLift_unit, Functor.comp_map, derivedCompletedLift_pre]

end TauCeti.Prismatic.Nygaard
