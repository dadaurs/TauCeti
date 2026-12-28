/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Connective

/-!
# Transition morphisms for principal décalage

For nonnegative complexes the comparison to the original complex is monic.
Divisibility of regular parameters therefore induces unique compatible
transition morphisms, with no choice of a compatible family of quotients.
-/

public noncomputable section

namespace CochainComplex

open CategoryTheory Limits

universe u v

variable {R : Type u} [CommRing R] {C D : CochainComplex (ModuleCat.{v} R) ℤ} {f g k : R}
  (hf : ∀ i, IsSMulRegular (C.X i) f) (hg : ∀ i, IsSMulRegular (C.X i) g)
  (hk : ∀ i, IsSMulRegular (C.X i) k) (hc : ∀ i : ℤ, i < 0 → IsZero (C.X i))

instance mono_principalDecalageComparison_f (i : ℤ) :
    Mono ((principalDecalageComparison hf hc).f i) := by
  rw [ModuleCat.mono_iff_injective]
  have hpow (n : ℕ) : IsSMulRegular (C.X i) (f ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro x y e
      simp only [pow_succ, mul_smul] at e
      exact hf i (ih e)
  intro x y e
  rw [principalDecalageComparison_f_apply, principalDecalageComparison_f_apply] at e
  exact Subtype.ext (hpow _ e)

instance mono_principalDecalageComparison : Mono (principalDecalageComparison hf hc) :=
  HomologicalComplex.mono_of_mono_f _ fun _ ↦ inferInstance

variable (h : f ∣ g)

/-- Degreewise map induced by the quotient of the two parameters. -/
def principalDecalageTransitionF (i : ℤ) :
    (C.principalDecalage g hg).X i ⟶ (C.principalDecalage f hf).X i :=
  h.choose ^ i.toNat • ModuleCat.ofHom (Submodule.inclusion (show
    C.decalageSubmodule g i ≤ C.decalageSubmodule f i from by
      intro x hx
      obtain ⟨y, hy⟩ := (C.mem_decalageSubmodule_iff g).mp hx
      rw [h.choose_spec, mul_smul] at hy
      exact (C.mem_decalageSubmodule_iff f).mpr ⟨_, hy⟩))

@[reassoc]
theorem principalDecalageTransitionF_comparison (i : ℤ) :
    principalDecalageTransitionF hf hg h i ≫ (principalDecalageComparison hf hc).f i =
      (principalDecalageComparison hg hc).f i := by
  ext x
  rw [ModuleCat.comp_apply, principalDecalageComparison_f_apply,
    principalDecalageComparison_f_apply]
  change f ^ i.toNat • (h.choose ^ i.toNat • x.val) = _
  rw [← mul_smul, ← mul_pow, ← h.choose_spec]

/-- Transition from décalage at a multiple to décalage at a divisor. -/
def principalDecalageTransition (hc : ∀ i : ℤ, i < 0 → IsZero (C.X i)) (h : f ∣ g) :
    C.principalDecalage g hg ⟶ C.principalDecalage f hf where
  f := principalDecalageTransitionF hf hg h
  comm' i j _ := by
    rw [← cancel_mono ((principalDecalageComparison hf hc).f j), Category.assoc,
      Category.assoc, ← (principalDecalageComparison hf hc).comm,
      principalDecalageTransitionF_comparison,
      principalDecalageTransitionF_comparison_assoc, HomologicalComplex.Hom.comm]

@[reassoc]
theorem principalDecalageTransition_comparison :
    principalDecalageTransition hf hg hc h ≫ principalDecalageComparison hf hc =
      principalDecalageComparison hg hc := by
  apply HomologicalComplex.hom_ext
  exact fun i ↦ principalDecalageTransitionF_comparison hf hg hc h i

@[simp]
theorem principalDecalageTransition_refl :
    principalDecalageTransition hf hf hc (dvd_refl f) = 𝟙 _ := by
  rw [← cancel_mono (principalDecalageComparison hf hc), principalDecalageTransition_comparison,
    Category.id_comp]

@[reassoc]
theorem principalDecalageTransition_trans (h' : g ∣ k) :
    principalDecalageTransition hg hk hc h' ≫ principalDecalageTransition hf hg hc h =
      principalDecalageTransition hf hk hc (h.trans h') := by
  rw [← cancel_mono (principalDecalageComparison hf hc), Category.assoc,
    principalDecalageTransition_comparison, principalDecalageTransition_comparison,
    principalDecalageTransition_comparison]

@[reassoc]
theorem principalDecalageTransition_naturality (hf' : ∀ i, IsSMulRegular (D.X i) f)
    (hg' : ∀ i, IsSMulRegular (D.X i) g) (hd : ∀ i : ℤ, i < 0 → IsZero (D.X i)) (φ : C ⟶ D) :
    principalDecalageMap hg hg' φ ≫ principalDecalageTransition hf' hg' hd h =
      principalDecalageTransition hf hg hc h ≫ principalDecalageMap hf hf' φ := by
  rw [← cancel_mono (principalDecalageComparison hf' hd), Category.assoc, Category.assoc,
    principalDecalageTransition_comparison, principalDecalageComparison_naturality hg hc,
    principalDecalageComparison_naturality hf hc, principalDecalageTransition_comparison_assoc]

end CochainComplex
