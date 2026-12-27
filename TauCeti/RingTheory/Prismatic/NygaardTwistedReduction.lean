/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardDerivedMap
public import TauCeti.RingTheory.Prismatic.NygaardConjugateComparison
public import TauCeti.RingTheory.Prismatic.NygaardDerivedComplete

-- Compute the underlying ring map and the twisted component of transport.
import all TauCeti.RingTheory.Prismatic.NygaardCompletedFrobenius

/-!
# Canonical comparison on the twisted reduction

The comparison obtained by cancellation of the prism generator agrees
on H⁰ with the map induced by scalar extension along the ordinary
quotient map. This makes the compatibility required of conjugate
steps checkable on elements before derived base change.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure Ideal

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  {f : A →+* B} {φ : A →+* A} {ψ : B →+* B} {I : Ideal B}
  (hf : f.comp φ = ψ.comp f) (hI : I.FG) (hB : IsDerivedComplete I B)
  (hψ : I ≤ I.comap ψ) (d : A)

local notation "R" => ModuleCat.restrictScalars f
local notation "V" => twist φ (A ⧸ span (singleton d))
local notation "W" => twist ψ (B ⧸ span (singleton (f d)))

/-- The ordinary map of the twisted quotient modules. -/
@[expose] def twistQuotientMap : V ⟶ (R).obj W := by
  let g := Ideal.quotientMap (span {f d}) f (Ideal.map_le_iff_le_comap.mp (map_span_le f d))
  refine ModuleCat.ofHom (X := V) (Y := (R).obj W)
    { toFun := g
      map_add' := map_add g
      map_smul' := ?_ }
  intro r x
  change g (Ideal.Quotient.mk (span {d}) (φ r) * (show A ⧸ span {d} from x)) =
    Ideal.Quotient.mk (span {f d}) (ψ (f r)) * g x
  rw [map_mul]
  exact congrArg (fun z ↦ Ideal.Quotient.mk _ z * g x) (RingHom.congr_fun hf r)

theorem twistQuotientMap_comm :
    twistMod φ d ≫ twistQuotientMap hf d = twistMap hf ≫ (R).map (twistMod ψ (f d)) := by
  ext x
  rfl

include hB hψ in
theorem isDerivedComplete_twist_quotient (b : B) :
    IsDerivedComplete I (twist ψ (B ⧸ span {b})) := by
  have h := hB.quotient_of_fg hB (Submodule.fg_span_singleton b)
  apply isDerivedComplete_iff.mpr
  intro r hr
  have he : ⇑(telescope (twist ψ (B ⧸ span {b})) r) =
      ⇑(telescope (B ⧸ span {b}) (ψ r)) := by
    funext x n
    rw [telescope_apply]
    exact (telescope_apply (ψ r) (show ℕ → (B ⧸ span {b}) from x) n).symm
  rw [he]
  exact h.bijective (hψ hr)

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]

local notation "T" => derivedCompletedBaseChange I hI f
local notation "S" => singleFunctor (ModuleCat B) 0
local notation "H" => homologyFunctor (ModuleCat B) 0
local notation "G" => transportH0 T

/-- Derived lift of the twisted quotient map. -/
abbrev completedTwistQuotientMap : (transport T).obj V ⟶ (S).obj W :=
  derivedCompletedLift f hI (isDerivedComplete_twist_quotient hB hψ (f d))
    (twistQuotientMap hf d)

theorem completedTwistQuotientMap_comm :
    (transport T).map (twistMod φ d) ≫ completedTwistQuotientMap hf hI hB hψ d =
      completedRelativeFrobenius hf hI hB hψ ≫ (S).map (twistMod ψ (f d)) := by
  unfold completedTwistQuotientMap completedRelativeFrobenius transport
  rw [derivedCompletedLift_post _ _ _ _ (isDerivedComplete_twist_quotient hB hψ (f d)),
    Functor.comp_map, derivedCompletedLift_pre, twistQuotientMap_comm]

variable [IsIso ((homologyFunctor (ModuleCat B) 0).map
  (completedRelativeFrobenius hf hI hB hψ))] (hd : IsRegular d)

local notation "a" => canonicalFrobeniusTransport hf hI hB hψ d

/-- On degree zero, the canonical comparison induced by the ordinary
quotient map is the identification used in the calculation of divided images. -/
theorem completedTwistQuotientMap_homology :
    (H).map (completedTwistQuotientMap hf hI hB hψ d) ≫
      (singleFunctorCompHomologyFunctorIso _ 0).hom.app W =
        ((a).modEquiv hd).toModuleIso.hom := by
  have hs :
      ((mulQuotientSpanSingletonShortComplex d).map (ModuleCat.restrictScalars φ)).ShortExact :=
    ModuleCat.shortComplex_shortExact _ (Ideal.exact_mulLeft_mkₐ_span_singleton d) hd.left
      (Ideal.Quotient.mkₐ_surjective A (span {d}))
  have he : Epi ((G).map (twistMod φ d)) :=
    (ModuleCat.epi_iff_surjective _).mpr (rightExact_transportH0 T hs).2
  apply (cancel_epi ((G).map (twistMod φ d))).mp
  refine (homology_square (completedTwistQuotientMap_comm hf hI hB hψ d)).trans ?_
  ext x
  exact ((a).modEquiv_apply hd x).symm

/-- A comparison of steps induced by an ordinary map into a complete
target. Commutativity is checked before taking any derived tensors. -/
def StepComparison.ofMap {C : Submodule A (twist φ (A ⧸ span {d}))}
    {D : Submodule B (twist ψ (B ⧸ span {f d}))}
    (hD : IsDerivedComplete I D) (g : ModuleCat.of A C ⟶ (R).obj (.of B D))
    (hg : ModuleCat.ofHom C.subtype ≫ twistQuotientMap hf d =
      g ≫ (R).map (ModuleCat.ofHom D.subtype))
    [IsIso (derivedCompletedLift f hI (Y := ModuleCat.of B D) hD g)] :
    StepComparison a hd C D where
  iso := asIso (derivedCompletedLift f hI (Y := ModuleCat.of B D) hD g)
  comm := by
    rw [← completedTwistQuotientMap_homology]
    apply homology_square
    change (T).map ((singleFunctor _ 0).map (ModuleCat.ofHom C.subtype)) ≫
        completedTwistQuotientMap hf hI hB hψ d =
      derivedCompletedLift f hI (Y := ModuleCat.of B D) hD g ≫ (S).map (ModuleCat.ofHom D.subtype)
    unfold completedTwistQuotientMap
    rw [derivedCompletedLift_pre,
      derivedCompletedLift_post _ _ _ _ (isDerivedComplete_twist_quotient hB hψ (f d)), hg]

end TauCeti.Prismatic.Nygaard
