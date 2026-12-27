/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.PeriodIntersection
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.InvertedTwist

/-!
# Integral solutions of BKF Frobenius equations

A Frobenius equation with coefficients in the localization away from the shifted
cyclotomic generator propagates integrality at the de Rham period map to every
forward period map. Intersecting these conditions recovers integral coefficients.
-/

public section

noncomputable section

namespace TauCeti.Perfectoid

private theorem transfer_system {A W B ι : Type*} [CommRing A] [CommRing W] [CommRing B]
    [Fintype ι] (s t : A) (φ : A →+* A) (ht : φ t = s * t)
    (w : A →+* W) (hw : Function.Injective w) (b : A →+* B)
    (m : Localization.Away s →+* W) (u u' : Localization.Away t →+* W)
    (n : Localization.Away s →+* B) (v v' : Localization.Away t →+* B)
    (hm : m.comp (algebraMap A _) = w) (hu : u.comp (algebraMap A _) = w)
    (hu' : u'.comp (algebraMap A _) = w.comp φ)
    (hn : n.comp (algebraMap A _) = b) (hv : v.comp (algebraMap A _) = b)
    (hv' : v'.comp (algebraMap A _) = b.comp φ)
    (c : ι → Localization.Away s) (x : ι → Localization.Away t) (y : Localization.Away t)
    (h : u' y = ∑ j, m (c j) * u (x j)) : v' y = ∑ j, n (c j) * v (x j) := by
  let D := Localization.Away (s * t)
  let a := algebraMap A D
  have ha : IsUnit (a (s * t)) := IsLocalization.Away.algebraMap_isUnit _
  have hs : IsUnit (a s) := IsLocalization.Away.isUnit_of_dvd (s * t) (dvd_mul_right _ _)
  have htu : IsUnit (a t) := IsLocalization.Away.isUnit_of_dvd (s * t) (dvd_mul_left _ _)
  let f := IsLocalization.Away.lift (S := Localization.Away s) s hs
  let g := IsLocalization.Away.lift (S := Localization.Away t) t htu
  let k := IsLocalization.Away.lift (S := Localization.Away t) t
    (g := a.comp φ) (by rwa [RingHom.comp_apply, ht])
  have hwst : IsUnit (w (s * t)) := by
    rw [← ht, ← RingHom.comp_apply, ← hu', RingHom.comp_apply]
    exact (IsLocalization.Away.algebraMap_isUnit _).map _
  have hbst : IsUnit (b (s * t)) := by
    rw [← ht, ← RingHom.comp_apply, ← hv', RingHom.comp_apply]
    exact (IsLocalization.Away.algebraMap_isUnit _).map _
  let l := IsLocalization.Away.lift (S := D) (s * t) hwst
  let r := IsLocalization.Away.lift (S := D) (s * t) hbst
  have hl : l.comp a = w := IsLocalization.Away.lift_comp _ _
  have hr : r.comp a = b := IsLocalization.Away.lift_comp _ _
  have hi : Function.Injective l := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (s * t))]
    refine fun z z' ↦ ⟨fun e ↦ congrArg _ e, fun e ↦ ?_⟩
    have hinj : Function.Injective (l.comp a) := hl.symm ▸ hw
    exact congrArg a (hinj e)
  have hf : f.comp (algebraMap A _) = a := IsLocalization.Away.lift_comp _ _
  have hg : g.comp (algebraMap A _) = a := IsLocalization.Away.lift_comp _ _
  have hk : k.comp (algebraMap A _) = a.comp φ := IsLocalization.Away.lift_comp _ _
  have hm' : l.comp f = m := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    rw [RingHom.comp_assoc, hf, hl, hm]
  have hu₀ : l.comp g = u := by
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    rw [RingHom.comp_assoc, hg, hl, hu]
  have hu₁ : l.comp k = u' := by
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    rw [RingHom.comp_assoc, hk, ← RingHom.comp_assoc, hl, hu']
  have hn' : r.comp f = n := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    rw [RingHom.comp_assoc, hf, hr, hn]
  have hv₀ : r.comp g = v := by
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    rw [RingHom.comp_assoc, hg, hr, hv]
  have hv₁ : r.comp k = v' := by
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    rw [RingHom.comp_assoc, hk, ← RingHom.comp_assoc, hr, hv']
  have he : k y = ∑ j, f (c j) * g (x j) := by
    apply hi
    rw [← hm', ← hu₀, ← hu₁] at h
    simpa only [map_sum, map_mul, RingHom.comp_apply] using h
  rw [← hn', ← hv₀, ← hv₁]
  simp only [RingHom.comp_apply, he, map_sum, map_mul]

open scoped BDeRham
open _root_.Ideal (span)

variable {p : ℕ} [Fact p.Prime] {C : Type*} [Field C] [CharZero C] [IsAlgClosed C]
  {R : ValuationSubring C} [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  {ε : PreTilt R p} (hε : ε.untilt = 1)
  (hker : RingHom.ker (WittVector.fontaineTheta R p) = span {xi p ε})
  {k : Type*} [Field k] [CharP k p] [PerfectRing k p] (f : PreTilt R p →+* k)
  (hf : Function.Injective f) (hne : f ε ≠ 1) {ι : Type*} [Fintype ι]

/-- The integral period map on the coefficient ring of the BKF Frobenius. -/
def xiTildePeriodMap (i : ℕ) : Localization.Away (xiTilde p ε) →+* BDeRhamPlus R p :=
  IsLocalization.Away.lift (xiTilde p ε)
    (g := (toBDeRhamPlus R p).comp
      ((WittVector.frobeniusEquiv p (PreTilt R p) : _ →+* _) ^ i))
    (by
      rw [RingHom.comp_apply, RingHom.coe_pow]
      exact isUnit_toBDeRhamPlus_iterate_xiTilde hε i)

include hf in
/-- The equation in the Witt extension induces a recurrence between successive periods. -/
theorem muPeriodMap_succ_of_frobenius_eq
    (A : ι → Localization.Away (xiTilde p ε)) (x : ι → Localization.Away (mu p ε))
    (y : Localization.Away (mu p ε))
    (h : WittVector.frobenius (muWittMap p f hne y) =
      ∑ j, xiTildeWittMap p f hne (A j) * muWittMap p f hne (x j)) (i : ℕ) :
    muPeriodMap hε hker (i + 1) y =
      ∑ j, algebraMap (BDeRhamPlus R p) (BDeRham R p) (xiTildePeriodMap hε i (A j)) *
        muPeriodMap hε hker i (x j) := by
  let φ := (WittVector.frobeniusEquiv p (PreTilt R p)).toRingHom
  let j := algebraMap (BDeRhamPlus R p) (BDeRham R p)
  let b := j.comp ((toBDeRhamPlus R p).comp (φ ^ i))
  refine transfer_system (xiTilde p ε) (mu p ε) φ (frobeniusEquiv_mu_eq_xiTilde_mul p ε)
    (WittVector.map f) (WittVector.map_injective f hf) b
    (xiTildeWittMap p f hne) (muWittMap p f hne)
    (WittVector.frobenius.comp (muWittMap p f hne))
    (j.comp (xiTildePeriodMap hε i)) (muPeriodMap hε hker i) (muPeriodMap hε hker (i + 1))
    (xiTildeWittMap_comp p f hne) (muWittMap_comp p f hne) ?_ ?_ ?_ ?_ A x y h
  · rw [RingHom.comp_assoc, muWittMap_comp]
    exact RingHom.ext fun a ↦ (WittVector.map_frobenius f a).symm
  · rw [RingHom.comp_assoc, xiTildePeriodMap, IsLocalization.Away.lift_comp]
    rfl
  · ext a
    rw [RingHom.comp_apply, muPeriodMap_algebraMap]
    simp only [b, RingHom.comp_apply, RingHom.coe_pow]
    rfl
  · ext a
    rw [RingHom.comp_apply, muPeriodMap_algebraMap, Function.iterate_succ_apply]
    simp only [b, RingHom.comp_apply, RingHom.coe_pow]
    rfl

include hf in
/-- A single integral de Rham specialization of a solution of a BKF Frobenius system
forces all its coordinates to lie in the original Witt ring. -/
theorem mem_range_of_frobenius_eq_of_muPeriodMap
    (hR : ∀ ⦃x d : R⦄, ¬IsUnit x → d ≠ 0 → ∃ n, d ∣ x ^ n)
    (hζ : IsPrimitiveRoot (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt R p) p).symm ε)) p)
    (A : ι → ι → Localization.Away (xiTilde p ε)) (x : ι → Localization.Away (mu p ε))
    (h : ∀ i, WittVector.frobenius (muWittMap p f hne (x i)) =
      ∑ j, xiTildeWittMap p f hne (A i j) * muWittMap p f hne (x j))
    (h₀ : ∀ i, muPeriodMap hε hker 0 (x i) ∈
      Set.range (algebraMap (BDeRhamPlus R p) (BDeRham R p))) (i : ι) :
    x i ∈ Set.range (algebraMap (WittVector p (PreTilt R p)) (Localization.Away (mu p ε))) := by
  apply (mem_range_iff_forall_muPeriodMap hker hR hζ (x i)).mpr
  intro n
  induction n generalizing i with
  | zero => exact h₀ i
  | succ n ih =>
    rw [muPeriodMap_succ_of_frobenius_eq _ hker f hf hne (A i) x (x i) (h i)]
    choose y hy using ih
    refine ⟨∑ j, xiTildePeriodMap hε n (A i j) * y j, ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, hy]

end TauCeti.Perfectoid
