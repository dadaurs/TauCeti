/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardDerivedMap
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.IteratedLimit
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.ExtendScalarsComp

/-!
# Derived finite level and inverse limit comparisons for Nygaard ideals

Under the conjugate bounds and the Frobenius comparison of Bhatt–Scholze,
Proposition 12.8 (3), the canonical map is invertible after derived reduction
modulo any power of the ideal of completion. These comparisons commute with
further scalar extension. For a two-generator ideal, the canonical map also
induces an isomorphism of the iterated derived limits of the two towers of
derived quotients. No identification of ordinary and derived quotients is used.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe w w' v v' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  {f : A →+* B} {φ : A →+* A} {ψ : B →+* B} (hf : f.comp φ = ψ.comp f)
  {I : Ideal B} (hI : I.FG) (hB : IsDerivedComplete I B) (hψ : I ≤ I.comap ψ)
  [hF : IsIso ((homologyFunctor (ModuleCat B) 0).map
    (completedRelativeFrobenius hf hI hB hψ))]
  {d : A} (hd : IsRegular d) (hb : IsRegular (f d))
  (C : ℕ → Submodule A (twist φ (A ⧸ span {d})))
  (hC : ∀ i, (gradeToTwist φ hd i).hom.range = C i)
  (hc : ∀ i, ((transport (derivedCompletedBaseChange I hI f)).obj (.of A (C i))).IsGE 0)
  (hq : ∀ i, ((transport (derivedCompletedBaseChange I hI f)).obj
    (.of A (twist φ (A ⧸ span {d}) ⧸ C i))).IsGE 0)

local notation "M" => derivedFilMap hf (map_span_le f d)

section Finite

variable {D E : Type u} [CommRing D] [CommRing E]
  [HasDerivedCategory.{v} (ModuleCat.{u} D)] (g : B →+* D)

include hF hC hc hq hb in
/-- Any reduction killing a power of the ideal gives an isomorphism on derived tensors. -/
theorem isIso_reduction_derivedFilMap {r : ℕ} (hg : I ^ r ≤ RingHom.ker g) (n : ℕ) :
    IsIso ((derivedExtendScalars g).map (M n)) := by
  rw [derivedFilMap_eq hf hI hB hψ hd hb C hC hc hq]
  exact isIso_map_from_completion hI g hg _

omit [HasDerivedCategory (ModuleCat D)] in
include hF hC hc hq hb in
/-- In particular, every derived reduction modulo a power is an isomorphism. -/
theorem isIso_power_derivedFilMap (r n : ℕ)
    [HasDerivedCategory.{v} (ModuleCat.{u} (B ⧸ I ^ r))] :
    IsIso ((derivedExtendScalars (Ideal.Quotient.mk (I ^ r))).map (M n)) :=
  isIso_reduction_derivedFilMap hf hI hB hψ hd hb C hC hc hq _
    (r := r) (by rw [Ideal.mk_ker]) n

variable [HasDerivedCategory.{v'} (ModuleCat.{u} E)]

omit hF in
/-- Compatibility with further reduction, in particular along maps between
successive power quotients. -/
theorem reduction_derivedFilMap_comp (k : D →+* E) (n : ℕ) :
    (derivedExtendScalars (k.comp g)).map (M n) ≫ (derivedExtendScalarsComp g k).hom.app _ =
      (derivedExtendScalarsComp g k).hom.app _ ≫
        (derivedExtendScalars k).map ((derivedExtendScalars g).map (M n)) :=
  (derivedExtendScalarsComp g k).hom.naturality _

end Finite

include hF hC hc hq hb in
/-- The canonical map becomes invertible after completing both sides. -/
theorem isIso_completion_derivedFilMap (n : ℕ) :
    IsIso ((derivedCompletion I hI).map (M n)) := by
  rw [derivedFilMap_eq hf hI hB hψ hd hb C hC hc hq, Functor.map_comp,
    ← derivedCompletionUnit_app_derivedCompletion_obj, isIso_comp_right_iff,
    isIso_derivedCompletionUnit_app_iff]
  exact derivedComplete_derivedCompletion_obj _ _ _

include hF hC hc hq hb in
/-- For `I = (x,y)`, the map induces an isomorphism on the derived limits
of the successive power quotient towers. -/
theorem isIso_limit_derivedFilMap [HasDerivedCategory.{v} (ModuleTower.{u} B)]
    (x y : B) (he : I = span {x} ⊔ span {y}) (n : ℕ) :
    IsIso ((powerQuotientLimit x ⋙ powerQuotientLimit y).map (M n)) := by
  have h := isIso_completion_derivedFilMap hf hI hB hψ hd hb C hC hc hq n
  subst I
  exact (NatIso.isIso_map_iff (derivedCompletionPairIsoLimit x y hI) _).mp h

end TauCeti.Prismatic.Nygaard
