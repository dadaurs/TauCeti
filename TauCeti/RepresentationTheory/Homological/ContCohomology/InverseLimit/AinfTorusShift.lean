/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.AinfTorusComparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.AdicRootShift
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Level

/-!
# Cyclotomic décalage and completeness for continuous toric cochains

The second parameter is the Frobenius translate of ξ. The resulting complex
is the integral logarithmic complex with parameter [ε]^p. Completeness for
(p, μ) also implies completeness for (p, ξ) since the two ideals have equal
radicals.
-/

public noncomputable section

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  (ε : S)

local notation "A" => _root_.WittVector p S

theorem mu_dvd_xiTilde_sub_natCast : mu p ε ∣ xiTilde p ε - (p : A) := by
  have h := map_dvd (_root_.WittVector.frobeniusEquiv p S)
    (frobeniusEquiv_symm_mu_dvd_xi_sub_natCast p ε)
  rwa [RingEquiv.apply_symm_apply, map_sub, map_natCast, ← xiTilde_eq] at h

theorem xi_pow_mem_span_natCast_mu :
    xi p ε ^ p ∈ Ideal.span {(p : A), mu p ε} := by
  let J := Ideal.span {(p : A), mu p ε}
  have hp : (p : A) ∈ J := Ideal.subset_span (by simp)
  have hm : mu p ε ∈ J := Ideal.subset_span (by simp)
  have ht := J.mem_of_dvd (mu_dvd_xiTilde_sub_natCast p ε) hm
  have hd := J.mem_of_dvd (natCast_dvd_xiTilde_sub_xi_pow p ε) hp
  simpa only [sub_add_cancel, sub_sub_cancel] using J.sub_mem (J.add_mem ht hp) hd

theorem radical_span_natCast_xi_eq_mu :
    (Ideal.span {(p : A), xi p ε}).radical = (Ideal.span {(p : A), mu p ε}).radical := by
  refine le_antisymm ?_ (Ideal.radical_mono ?_)
  · rw [← Ideal.radical_idem (Ideal.span {(p : A), mu p ε})]
    apply Ideal.radical_mono
    apply Ideal.span_le.mpr
    rintro x (rfl | hx)
    · exact Ideal.le_radical (Ideal.subset_span (by simp))
    · rw [Set.mem_singleton_iff] at hx
      exact hx.symm ▸ (show xi p ε ∈ (Ideal.span {(p : A), mu p ε}).radical from
        ⟨p, xi_pow_mem_span_natCast_mu p ε⟩)
  · apply Ideal.span_le.mpr
    rintro x (rfl | hx)
    · exact Ideal.subset_span (by simp)
    · rw [Set.mem_singleton_iff] at hx
      rw [hx, mu_eq_xi_mul_frobeniusEquiv_symm]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

end TauCeti.Perfectoid

namespace PreTilt.IsPrimitiveRootSystem

open CategoryTheory PadicInt TauCeti TauCeti.Perfectoid TauCeti.IntegerLattice TauCeti.QTorus

universe w z

variable {B : Type} [CommRing B] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : B)]
  [IsAdicComplete (Ideal.span {(p : B)}) B] {ε : PreTilt B p}
  (h : IsPrimitiveRootSystem ε) (d : ℕ)

local notation "A" => _root_.WittVector p (PreTilt B p)

/-- The logarithmic complex with the Frobenius-translated parameter. -/
abbrev toricShiftedLogComplex : CochainComplex (ModuleCat.{0} A) ℤ := by
  have := h.toricUnit_complete
  exact completedLogComplex (wittRootIdeal p h.toricUnit) (h.toricRoot 0 ^ p) (Fin d)

theorem toricRoot_mul_xiTilde :
    ((h.toricRoot 0 : A) - 1) * xiTilde p ε = (↑(h.toricRoot 0 ^ p) : A) - 1 := by
  rw [toricRoot_sub_one, mul_comm, ← frobeniusEquiv_mu_eq_xiTilde_mul,
    Units.val_pow_eq_pow_val, toricRoot_val, mu_eq]
  simp

variable [IsDomain B]

include h in
theorem toricXiTilde_regular : IsRegular (xiTilde p ε) :=
  IsRegular.of_ne_zero (xiTilde_ne_zero p h.ne_one)

variable [HasDerivedCategory.{w} (ModuleTower.{0} (_root_.WittVector p (PreTilt B p)))]
  [HasDerivedCategory.{z} (ModuleCat.{0} (_root_.WittVector p (PreTilt B p)))]

/-- Applying décalage by φ(ξ) changes the Teichmüller parameter to its p-th power. -/
def toricLogShift :
    (DerivedCategory.principalDecalage h.toricXiTilde_regular).obj
      (DerivedCategory.Q.obj (h.toricLogComplex d)) ≅
        DerivedCategory.Q.obj (h.toricShiftedLogComplex d) := by
  have := h.toricUnit_complete
  let _ := (wittRootIdeal p h.toricUnit).adicTopology
  have : T2Space A :=
    (IsAdic.isHausdorff_iff (I := wittRootIdeal p h.toricUnit) rfl).mp inferInstance
  exact logComplexShift d (wittAdicRoots p h.toricUnit) rfl (wittRootIdeal_fg p h.toricUnit)
    (wittAdicRoots_regular p h.toricUnit h.toricUnit_ne_one) h.toricXiTilde_regular
    h.toricRoot_mul_xiTilde

theorem derivedComplete_toricDerivedDecalage_xi :
    derivedComplete (Ideal.span {(p : A), xi p ε})
      ((DerivedCategory.principalDecalage h.toricMu_regular).obj (h.toricDerivedCochains d)) := by
  rw [← derivedComplete_radical_iff, radical_span_natCast_xi_eq_mu, derivedComplete_radical_iff]
  exact h.derivedComplete_toricDerivedDecalage d

end PreTilt.IsPrimitiveRootSystem
