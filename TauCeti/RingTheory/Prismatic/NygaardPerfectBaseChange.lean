/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardConjugateComparison

/-!
# Nygaard base change between perfect prisms

We verify the completed comparison of Bhatt–Scholze, Proposition 12.8 (3),
for maps of perfect prisms with a chosen orientation. Frobenius identifies
both twists with the unit, so its completed relative comparison is invertible.
The divided Frobenius fills the whole twisted reduction. The needed Tor bound
then follows from regularity of the target generator.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure Ideal

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  {φ : A →+* A} {ψ : B →+* B} {d : A}

/-- Surjective Frobenius suffices to make every divided image the whole reduction. -/
theorem range_gradeToTwist_of_surjective (hs : Function.Surjective φ) (hd : IsRegular d)
    (i : ℕ) : (gradeToTwist φ hd i).hom.range = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  intro y
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (show A ⧸ span {d} from y)
  obtain ⟨a, ha⟩ := hs (d ^ i * z)
  have hx : a ∈ fil φ (span {d}) i := mem_fil_span_singleton_iff.mpr ⟨z, ha⟩
  refine ⟨Submodule.Quotient.mk (⟨a, hx⟩ : fil φ (span {d}) i), ?_⟩
  change grDividedFrobenius φ hd i (Submodule.Quotient.mk _) = _
  rw [grDividedFrobenius_mk, (dividedFrobenius_eq_iff hd).mpr (show d ^ i * z = φ a from ha.symm)]
  exact hz

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  {f : A →+* B} {I : Ideal B} (hf : f.comp φ = ψ.comp f) (hI : I.FG)
  (hB : IsDerivedComplete I B) (hψ : I ≤ I.comap ψ)

/-- If both Frobenius maps are bijective, the canonical completed relative
Frobenius is invertible, even for a nonflat ring map. -/
theorem isIso_completedRelativeFrobenius_of_bijective (h₁ : Function.Bijective φ)
    (h₂ : Function.Bijective ψ) : IsIso (completedRelativeFrobenius hf hI hB hψ) := by
  have aux {D : Type u} [CommRing D] (σ : D →+* D) (hs : Function.Bijective σ) :
      IsIso (toTwist σ) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (show D → D from ⇑(toTwist σ))
    rw [show (show D → D from ⇑(toTwist σ)) = ⇑σ from funext (toTwist_apply σ)]
    exact hs
  have := aux φ h₁
  have := aux ψ h₂
  rw [← isIso_comp_left_iff
    ((transport (derivedCompletedBaseChange I hI f)).map (toTwist φ)),
    completedRelativeFrobenius_comm]
  infer_instance

end TauCeti.Prismatic.Nygaard

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B] {P : Prism p A} {Q : Prism p B}
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (f : Hom P Q) (d : P.Orientation)

local notation "φ" => DeltaRing.frobenius p A
local notation "ψ" => DeltaRing.frobenius p B
local notation "V" => twist φ (A ⧸ span (singleton d.gen))

section Surjective

variable [IsIso f.completedFrobenius]

private theorem isGE_top_step :
    ((transport f.completedExtension).obj (.of A (⊤ : Submodule A V))).IsGE 0 := by
  have := (f.nygaardTransport d).isGE_twistMod d.isRegular (d.map f).isRegular
    f.isGE_completedTwist
  exact t.isGE_of_iso ((transport f.completedExtension).mapIso
    (Submodule.topEquiv (R := A) (M := V)).toModuleIso.symm) 0

omit [IsIso f.completedFrobenius] in
private theorem isGE_top_quotient :
    ((transport f.completedExtension).obj (.of A (V ⧸ (⊤ : Submodule A V)))).IsGE 0 := by
  apply t.isGE_of_isZero
  apply (transport f.completedExtension).map_isZero
  exact ModuleCat.isZero_of_subsingleton _

/-- No conjugate comparison is needed for surjective source Frobenius. -/
def completedNygaardIsoOfSurjective (hs : Function.Surjective φ) (i : ℕ) :
    (transport f.completedExtension).obj (.of A (fil φ P.ideal i)) ≅
      (singleFunctor _ 0).obj (ModuleCat.of B (fil ψ Q.ideal i)) :=
  f.completedNygaardIso d (fun _ ↦ ⊤) (range_gradeToTwist_of_surjective hs d.isRegular)
    (fun _ ↦ f.isGE_top_step d) (fun _ ↦ f.isGE_top_quotient d) i

end Surjective

/-- Completed comparison for a map between perfect prisms. -/
def completedNygaardIsoOfPerfect (hA : DeltaRing.IsPerfect p A)
    (hB : DeltaRing.IsPerfect p B) (i : ℕ) :
    (transport f.completedExtension).obj (.of A (fil φ P.ideal i)) ≅
      (singleFunctor _ 0).obj (ModuleCat.of B (fil ψ Q.ideal i)) :=
  have : IsIso f.completedFrobenius := isIso_completedRelativeFrobenius_of_bijective
    f.comp_frobenius ((Submodule.fg_span_singleton _).sup Q.fg_ideal)
    Q.isDerivedComplete Q.le_comap_frobenius hA.bijective hB.bijective
  f.completedNygaardIsoOfSurjective d hA.bijective.surjective i

end TauCeti.Prism.Hom
