/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Removing acyclic complements after principal décalage

For a split inclusion whose complementary projector factors through a complex
with acyclic décalage, the inclusion and retraction induce inverse isomorphisms
on the homology of principal décalage.
-/

public section

namespace CochainComplex

open CategoryTheory HomologicalComplex

variable {R : Type*} [CommRing R] {a : R} {A B C : CochainComplex (ModuleCat R) ℤ}
  (hA : ∀ i, IsSMulRegular (A.X i) a) (hB : ∀ i, IsSMulRegular (B.X i) a)
  (hC : ∀ i, IsSMulRegular (C.X i) a)

/-- Principal décalage preserves addition of maps. -/
lemma principalDecalageMap_add (u v : A ⟶ B) :
    principalDecalageMap hA hB (u + v) =
      principalDecalageMap hA hB u + principalDecalageMap hA hB v := by
  ext i : 1
  rw [← cancel_mono (B.principalDecalageι a hB i), add_f_apply, Preadditive.add_comp,
    principalDecalageMap_f_comp_principalDecalageι, principalDecalageMap_f_comp_principalDecalageι,
    principalDecalageMap_f_comp_principalDecalageι, add_f_apply, Preadditive.comp_add]

/-- A split inclusion and its retraction are quasi-isomorphisms after décalage if the
complementary projector factors through a complex with acyclic décalage. -/
lemma quasiIso_principalDecalageMap_of_split (u : A ⟶ B) (v : B ⟶ A) (s : B ⟶ C) (t : C ⟶ B)
    (hu : u ≫ v = 𝟙 A) (hv : v ≫ u + s ≫ t = 𝟙 B)
    (hc : (C.principalDecalage a hC).Acyclic) :
    QuasiIso (principalDecalageMap hA hB u) ∧ QuasiIso (principalDecalageMap hB hA v) := by
  have left (n : ℤ) : homologyMap (principalDecalageMap hA hB u) n ≫
      homologyMap (principalDecalageMap hB hA v) n = 𝟙 _ := by
    rw [← homologyMap_comp, ← principalDecalageMap_comp, hu, principalDecalageMap_id,
      homologyMap_id]
  have right (n : ℤ) : homologyMap (principalDecalageMap hB hA v) n ≫
      homologyMap (principalDecalageMap hA hB u) n = 𝟙 _ := by
    have hz := (exactAt_iff_isZero_homology _ _).mp (hc n)
    have h := congrArg (fun f ↦ homologyMap (principalDecalageMap hB hB f) n) hv
    rw [principalDecalageMap_add, principalDecalageMap_comp hB hA,
      principalDecalageMap_comp hB hC, homologyMap_add, homologyMap_comp, homologyMap_comp,
      hz.eq_of_tgt (homologyMap (principalDecalageMap hB hC s) n) 0, Limits.zero_comp, add_zero,
      principalDecalageMap_id, homologyMap_id] at h
    exact h
  exact ⟨⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ⟨_, left n, right n⟩⟩,
    ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ⟨_, right n, left n⟩⟩⟩

end CochainComplex
