/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardFiniteGradeQuotient
public import TauCeti.RingTheory.Prismatic.NygaardStepTransport
public import TauCeti.RingTheory.Prismatic.NygaardTwistedReduction

-- Compute the given ring map on the filtration steps and on the twists.
import all TauCeti.RingTheory.Prismatic.NygaardDerivedMap
import all TauCeti.RingTheory.Prismatic.NygaardCompletedFrobenius

/-!
# Comparing the canonical Nygaard grade map with a conjugate step

The ordinary map on grades commutes with divided Frobenius. Its completed
lift therefore agrees, via the two divided maps, with any compatible
comparison on conjugate filtration steps. This uses the relative Frobenius
only on H⁰, and imposes no bound on the derived transport of the quotients
by those steps. This is the grade comparison of Bhatt–Scholze,
Proposition 12.8 (3), for steps with a given compatible base change.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure Ideal

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  {f : A →+* B} {φ : A →+* A} {ψ : B →+* B} (hf : f.comp φ = ψ.comp f)
  {I : Ideal B} (hI : I.FG) (hB : IsDerivedComplete I B) (hψ : I ≤ I.comap ψ)
  {d : A} (hd : IsRegular d) (hb : IsRegular (f d))

local notation "R" => ModuleCat.restrictScalars f
local notation "M" => span (singleton d)
local notation "N" => span (singleton (f d))

/-- Dividing by the chosen generator commutes with the ring homomorphism. -/
theorem filMap_divided (n : ℕ) :
    filMap hf (map_span_le f d) n ≫ (R).map (dividedToTwist ψ hb n) =
      dividedToTwist φ hd n ≫ twistMap hf := by
  ext x
  change dividedFrobenius ψ hb n ⟨f x, fil_le_comap_fil hf (map_span_le f d) n x.property⟩ =
    f (dividedFrobenius φ hd n x)
  rw [dividedFrobenius_eq_iff, ← map_pow, ← map_mul, pow_mul_dividedFrobenius]
  exact RingHom.congr_fun hf x

/-- The ordinary grade map preserves the divided map into the twisted reduction. -/
theorem grMap_gradeToTwist (n : ℕ) :
    grMap hf (map_span_le f d) n ≫ (R).map (gradeToTwist ψ hb n) =
      gradeToTwist φ hd n ≫ twistQuotientMap hf d := by
  have proj (E : Type u) [CommRing E] (σ : E →+* E) {b : E} (hr : IsRegular b) :
      grProj σ (span {b}) n ≫ gradeToTwist σ hr n = dividedToTwist σ hr n ≫ twistMod σ b := by
    ext x
    exact grDividedFrobenius_mk σ hr x
  have : Epi (grProj φ M n) := (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
  apply (cancel_epi (grProj φ M n)).mp
  rw [← Category.assoc, grProj_grMap, Category.assoc, ← Functor.map_comp, proj,
    Functor.map_comp, ← Category.assoc, filMap_divided hf hd hb, Category.assoc,
    ← twistQuotientMap_comm, ← Category.assoc, ← proj, Category.assoc]

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]

local notation "T" => derivedCompletedBaseChange I hI f
local notation "S" => singleFunctor (ModuleCat B) 0
local notation "H" => homologyFunctor (ModuleCat B) 0
local notation "L" => completedTwistQuotientMap hf hI hB hψ d

/-- The same square commutes in the derived category after completion. -/
theorem completedGrMap_gradeToTwist (n : ℕ) (hg : IsDerivedComplete I (gr ψ N n)) :
    derivedCompletedLift f hI (Y := ModuleCat.of B (gr ψ N n)) hg
        (grMap hf (map_span_le f d) n) ≫ (S).map (gradeToTwist ψ hb n) =
      (transport T).map (gradeToTwist φ hd n) ≫ L := by
  unfold completedTwistQuotientMap transport
  rw [derivedCompletedLift_post _ _ _ _ (isDerivedComplete_twist_quotient hB hψ (f d)),
    Functor.comp_map, derivedCompletedLift_pre, grMap_gradeToTwist]

variable [IsIso ((homologyFunctor (ModuleCat B) 0).map
  (completedRelativeFrobenius hf hI hB hψ))]

local notation "a" => canonicalFrobeniusTransport hf hI hB hψ d

/-- Compatibility of a step comparison on H⁰ determines the derived square. -/
theorem StepComparison.derived_comm {C : Submodule A (twist φ (A ⧸ M))}
    {D : Submodule B (twist ψ (B ⧸ N))} (e : StepComparison a hd C D) :
    (transport T).map (ModuleCat.ofHom C.subtype) ≫ L =
      e.iso.hom ≫ (S).map (ModuleCat.ofHom D.subtype) := by
  have := isLE_transport T (.of A C)
  apply (homAddEquivOfIsLE _).injective
  rw [homAddEquivOfIsLE_comp, homAddEquivOfIsLE_apply, Functor.map_comp, Category.assoc,
    completedTwistQuotientMap_homology hf hI hB hψ d hd, homAddEquivOfIsLE_apply]
  exact e.comm

variable {C : ℕ → Submodule A (twist φ (A ⧸ span {d}))}
  {D : ℕ → Submodule B (twist ψ (B ⧸ span {f d}))}
  (hC : ∀ n, (gradeToTwist φ hd n).hom.range = C n)
  (hD : ∀ n, (gradeToTwist ψ hb n).hom.range = D n)
  (n : ℕ) (e : StepComparison (canonicalFrobeniusTransport hf hI hB hψ d) hd (C n) (D n))
  (hg : IsDerivedComplete I (gr ψ (span {f d}) n))

local notation "G" => derivedCompletedLift f hI (Y := ModuleCat.of B (gr ψ N n)) hg
  (grMap hf (map_span_le f d) n)

/-- Through the graded divided Frobenius maps the completed lift of the
ordinary grade map is precisely the given comparison on conjugate steps. -/
theorem completedGrMap_step :
    G ≫ (S).map (gradeStepIso hb D hD n).hom =
      (transport T).map (gradeStepIso hd C hC n).hom ≫ e.iso.hom := by
  have : ((T).obj ((singleFunctor _ 0).obj (.of A (gr φ M n)))).IsLE 0 :=
    isLE_transport T (.of A (gr φ M n))
  have : Mono (ModuleCat.ofHom (D n).subtype) :=
    (ModuleCat.mono_iff_injective _).mpr (D n).subtype_injective
  apply (homAddEquivOfIsLE _).injective
  apply (cancel_mono (ModuleCat.ofHom (D n).subtype)).mp
  rw [← homAddEquivOfIsLE_comp, ← homAddEquivOfIsLE_comp]
  congr 1
  rw [Category.assoc, ← Functor.map_comp, gradeStepIso_hom_comp_subtype,
    completedGrMap_gradeToTwist hf hI hB hψ hd hb, ← gradeStepIso_hom_comp_subtype hd C hC,
    Functor.map_comp, Category.assoc, StepComparison.derived_comm hf hI hB hψ hd e,
    Category.assoc]

include hC hD e in
/-- A comparison of the steps yields invertibility of the canonical graded lift. -/
theorem isIso_completedGrMap_of_step : IsIso G := by
  rw [← isIso_comp_right_iff _ ((S).map (gradeStepIso hb D hD n).hom),
    completedGrMap_step hf hI hB hψ hd hb hC hD n e]
  infer_instance

end TauCeti.Prismatic.Nygaard
