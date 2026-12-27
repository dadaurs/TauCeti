/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.AdicDilationPower
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Transition

/-!
# Composition of the logarithmic Frobenius maps

After the comparison from décalage, substitution in degree i is weighted
by the i-th power of the q-integer of the dilation factor. The weighted
maps compose strictly after identifying the parameters.
-/

public noncomputable section

namespace TauCeti.QTorus

open CategoryTheory Limits AddMonoidAlgebra QCrys CochainComplex

variable {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
  (ι : Type*) (q : Rˣ) (m n : ℕ)

local notation "B" => I.extendedIdealCompletion (AddMonoidAlgebra R (ι → ℤ))

omit [IsAdicComplete I R] in
theorem adicDilation_mul (x : B) :
    adicDilation I m ι (adicDilation I n ι x) = adicDilation I (m * n) ι x := by
  have e : scaleExponent (m * n) ι = (scaleExponent m ι).comp (scaleExponent n ι) := by
    ext z i
    simp only [AddMonoidHom.comp_apply, scaleExponent_apply, Nat.cast_mul, mul_assoc]
  rw [adicDilation_apply, adicDilation_apply, adicDilation_apply, e,
    mapDomainAlgHom_comp, Ideal.extendedIdealCompletionMap_comp, AlgHom.comp_apply]

variable [LinearOrder ι]

theorem isZero_completedLogComplex_X (i : ℤ) (hi : i < 0) :
    IsZero ((completedLogComplex I q ι).X i) := by
  unfold completedLogComplex
  erw [koszulCochainComplex_X, koszulCochainsInt_eq_bot hi, ModuleCat.isZero_iff_subsingleton]
  infer_instance

variable (hm : m ≠ 0) (ha : IsSMulRegular R (laurentQInteger q (m : ℤ)))

/-- The map from the complex at q' to the complex at q when q' = q^m. -/
def adicLogFrobenius (hm : m ≠ 0) (ha : IsSMulRegular R (laurentQInteger q (m : ℤ)))
    {q' : Rˣ} (e : q' = q ^ m) : completedLogComplex I q' ι ⟶ completedLogComplex I q ι :=
  eqToHom (congrArg (fun t ↦ completedLogComplex I t ι) e) ≫
    adicDilationMap I q m ι ha hm ≫
    principalDecalageComparison _ (isZero_completedLogComplex_X I ι q)

theorem adicLogFrobenius_apply {q' : Rˣ} (e : q' = q ^ m)
    (i : ℤ) (x : (completedLogComplex I q' ι).X i) (J : Finset ι) :
    ((adicLogFrobenius I ι q m hm ha e).f i x).val J =
      laurentQInteger q m ^ i.toNat • adicDilation I m ι (x.val J) := by
  subst q'
  simp only [adicLogFrobenius, eqToHom_refl, Category.id_comp, HomologicalComplex.comp_f,
    ModuleCat.comp_apply]
  erw [principalDecalageComparison_f_apply]
  change laurentQInteger q m ^ i.toNat • (((adicDilationMap I q m ι ha hm).f i x).val.val J) = _
  rw [adicDilationMap_apply]

theorem adicLogFrobenius_comp (hn : n ≠ 0) {q' q'' : Rˣ} (e : q' = q ^ m)
    (e' : q'' = q' ^ n) (hb : IsSMulRegular R (laurentQInteger q' n))
    (hc : IsSMulRegular R (laurentQInteger q (↑(m * n) : ℤ))) :
    adicLogFrobenius I ι q' n hn hb e' ≫ adicLogFrobenius I ι q m hm ha e =
      adicLogFrobenius I ι q (m * n) (mul_ne_zero hm hn) hc
        (e'.trans (by rw [e, pow_mul])) := by
  apply HomologicalComplex.hom_ext
  intro i
  ext x
  apply Subtype.ext
  funext J
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, adicLogFrobenius_apply,
    adicLogFrobenius_apply, adicLogFrobenius_apply, map_smul, adicDilation_mul,
    ← mul_smul, ← mul_pow, Nat.cast_mul, laurentQInteger_mul, zpow_natCast, ← e]

omit [LinearOrder ι] in
theorem adicDilation_one (x : B) : adicDilation I 1 ι x = x := by
  apply completedCoeff_ext I
  intro z
  have e : scaleExponent 1 ι z = z := by ext; simp [scaleExponent_apply]
  rw [adicDilation_apply]
  exact (congrArg (fun y ↦ completedCoeff I y
    (I.extendedIdealCompletionMap (mapDomainAlgHom R R (scaleExponent 1 ι)) x)) e.symm).trans
      (completedCoeff_mapDomain I _ (scaleExponent_injective 1 ι one_ne_zero) z _)

theorem adicLogFrobenius_one (h : IsSMulRegular R (laurentQInteger q (↑(1 : ℕ) : ℤ))) :
    adicLogFrobenius I ι q 1 one_ne_zero h (pow_one q).symm = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro i
  ext x
  apply Subtype.ext
  funext J
  rw [adicLogFrobenius_apply, adicDilation_one, laurentQInteger_natCast,
    show qInteger (q : R) 1 = 1 by simp [qInteger_eq_sum],
    one_pow, one_smul]
  rfl

theorem laurentQInteger_dvd_mul :
    laurentQInteger q m ∣ laurentQInteger q (↑(m * n) : ℤ) := by
  rw [Nat.cast_mul, laurentQInteger_mul]
  exact dvd_mul_right _ _

@[reassoc]
theorem adicDilationMap_comparison :
    adicDilationMap I q m ι ha hm ≫
      principalDecalageComparison _ (isZero_completedLogComplex_X I ι q) =
        adicLogFrobenius I ι q m hm ha rfl := by
  simp [adicLogFrobenius]

@[reassoc]
theorem adicDilationMap_transition (hn : n ≠ 0)
    (hb : IsSMulRegular R (laurentQInteger (q ^ m) n))
    (hc : IsSMulRegular R (laurentQInteger q (↑(m * n) : ℤ))) :
    adicDilationMap I q (m * n) ι hc (mul_ne_zero hm hn) ≫
      principalDecalageTransition
        (isSMulRegular_koszulCochainComplex_X (adicLogDerivative I q (ι := ι))
          (fun i j _ ↦ adicLogDerivative_commute I q i j) (isSMulRegular_completed I ha))
        _ (isZero_completedLogComplex_X I ι q) (laurentQInteger_dvd_mul q m n) =
    adicLogFrobenius I ι (q ^ m) n hn hb (pow_mul q m n) ≫ adicDilationMap I q m ι ha hm := by
  rw [← cancel_mono (principalDecalageComparison
    (isSMulRegular_koszulCochainComplex_X (adicLogDerivative I q (ι := ι))
      (fun i j _ ↦ adicLogDerivative_commute I q i j) (isSMulRegular_completed I ha))
    (isZero_completedLogComplex_X I ι q)), Category.assoc, Category.assoc,
    principalDecalageTransition_comparison, adicDilationMap_comparison,
    adicDilationMap_comparison, adicLogFrobenius_comp I ι q m n hm ha hn rfl _ hb hc]

end TauCeti.QTorus
