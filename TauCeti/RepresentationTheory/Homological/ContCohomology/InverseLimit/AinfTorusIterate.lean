/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.AinfTorusFrobeniusMap
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.AdicRootIterate

/-!
# The finite Frobenius levels of the continuous torus comparison

At level r, restriction along the inverse r-th Frobenius power implements
scalar pullback. Its logarithmic complex has parameter [ε]^(p^r), and it
computes décalage by the product φ(ξ)⋯φ^r(ξ). The case r = 0 is included.
-/

public noncomputable section

namespace PreTilt.IsPrimitiveRootSystem

open CategoryTheory PadicInt TauCeti TauCeti.Perfectoid TauCeti.IntegerLattice TauCeti.QTorus

universe w z

private theorem ringEquiv_pow_apply {R : Type*} [CommRing R] (e : R ≃+* R) (r : ℕ) (x : R) :
    (e ^ r) x = e^[r] x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', Function.iterate_succ_apply', ← ih]
    rfl

private theorem comap_radical_pow {R : Type*} [CommRing R] {I : Ideal R} (e : R ≃+* R)
    (he : I ≤ I.radical.comap e.toRingHom) (r : ℕ) :
    I ≤ I.radical.comap (e ^ r).toRingHom := by
  have h : I.radical ≤ I.radical.comap e.toRingHom := by
    rw [Ideal.comap_radical] at he ⊢
    exact (Ideal.radical_mono he).trans_eq (Ideal.radical_idem _)
  induction r with
  | zero => exact Ideal.le_radical
  | succ r ih =>
    rw [pow_succ']
    exact fun _ ha ↦ h (ih ha)

variable {B : Type} [CommRing B] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : B)]
  [IsAdicComplete (Ideal.span {(p : B)}) B] {ε : PreTilt B p}
  (h : IsPrimitiveRootSystem ε) (d r : ℕ)

local notation "A" => _root_.WittVector p (PreTilt B p)
local notation "Φ" => _root_.WittVector.frobeniusEquiv p (PreTilt B p)
local notation "𝔞" => wittRootIdeal p h.toricUnit
local notation "q" => h.toricRoot 0
local notation "F" => ModuleCat.restrictScalars (RingEquiv.toRingHom (RingEquiv.symm (Φ ^ r)))

theorem toricRoot_frobenius_pow : (Φ ^ r) ((q) : A) = (↑((q) ^ (p ^ r)) : A) := by
  induction r with
  | zero => rw [pow_zero, pow_zero, pow_one]; rfl
  | succ r ih =>
    rw [pow_succ]
    change (Φ ^ r) ((Φ) ((q) : A)) = _
    rw [toricRoot_frobenius, Units.val_pow_eq_pow_val, map_pow, ih, ← Units.val_pow_eq_pow_val,
      ← pow_mul, pow_succ]

theorem toricRoot_mul_xiTildeLevel :
    ((q : A) - 1) * xiTildeLevel p ε r = (↑((q) ^ (p ^ r)) : A) - 1 := by
  rw [toricRoot_sub_one, mul_comm, ← iterate_frobeniusEquiv_mu_eq_xiTildeLevel_mul,
    ← ringEquiv_pow_apply, ← h.toricRoot_sub_one, map_sub, map_one, toricRoot_frobenius_pow]

/-- The integral logarithmic complex at the r-th Frobenius power. -/
abbrev toricLevelLogComplex : CochainComplex (ModuleCat.{0} A) ℤ := by
  have := h.toricUnit_complete
  exact completedLogComplex (𝔞) ((q) ^ (p ^ r)) (Fin d)

/-- Coefficientwise inverse Frobenius to the r-th power on the logarithmic complex. -/
def toricLevelLogFrobenius :
    h.toricLevelLogComplex d r ≅
      ((F).mapHomologicalComplex _).obj (h.toricLogComplex d) := by
  have := h.toricUnit_complete
  refine completedLogChangeIso ((q) ^ (p ^ r)) (q) (𝔞) (𝔞) (wittRootIdeal_fg p h.toricUnit)
    (Fin d) (Φ ^ r).symm ?_ (wittRootIdeal_fg p h.toricUnit) ?_ ?_
  · have e : (Φ ^ r).symm = (Φ).symm ^ r := (inv_pow (Φ) r).symm
    rw [h.toricIdeal_eq, e]
    exact comap_radical_pow _ (inverse_frobenius_span_natCast_mu p ε) _
  · rw [h.toricIdeal_eq, RingEquiv.symm_symm]
    exact comap_radical_pow _ (frobenius_span_natCast_mu p ε) _
  · rw [← h.toricRoot_frobenius_pow, RingEquiv.symm_apply_apply]

theorem toricLevelLogFrobenius_inv_coeff
    [IsAdicComplete (wittRootIdeal p h.toricUnit) (_root_.WittVector p (PreTilt B p))]
    (i : ℤ) (x : (h.toricLogComplex d).X i) (J : Finset (Fin d)) (m : Fin d → ℤ) :
    AddMonoidAlgebra.completedCoeff (𝔞) m (((h.toricLevelLogFrobenius d r).inv.f i x).val J) =
      (Φ ^ r) (AddMonoidAlgebra.completedCoeff (𝔞) m (x.val J)) := by
  have := h.toricUnit_complete
  unfold toricLevelLogFrobenius
  apply completedLogChangeIso_inv_coeff

variable [IsDomain B]

include h in
theorem toricXiTildeLevel_regular : IsRegular (xiTildeLevel p ε r) :=
  IsRegular.of_ne_zero (xiTildeLevel_ne_zero p h.ne_one r)

variable [HasDerivedCategory.{w} (ModuleTower.{0} (_root_.WittVector p (PreTilt B p)))]
  [HasDerivedCategory.{z} (ModuleCat.{0} (_root_.WittVector p (PreTilt B p)))]

local notation "K" => Functor.obj (DerivedCategory.principalDecalage (toricMu_regular h))
  (toricDerivedCochains h d)
local notation "η" => DerivedCategory.principalDecalage (toricXiTildeLevel_regular h r)

/-- The product décalage replaces q by q^(p^r). -/
def toricLevelLogShift :
    (η).obj (DerivedCategory.Q.obj (h.toricLogComplex d)) ≅
      DerivedCategory.Q.obj (h.toricLevelLogComplex d r) := by
  have := h.toricUnit_complete
  let _ := (𝔞).adicTopology
  have : T2Space A := (IsAdic.isHausdorff_iff (I := 𝔞) rfl).mp inferInstance
  exact logComplexIterate d (wittAdicRoots p h.toricUnit) rfl (wittRootIdeal_fg p h.toricUnit) r
    (wittAdicRoots_regular p h.toricUnit h.toricUnit_ne_one) (h.toricXiTildeLevel_regular r)
    (h.toricRoot_mul_xiTildeLevel r)

/-- Frobenius pullback for every finite level of the continuous toric calculation. -/
def toricDerivedFrobeniusLevel : (F).mapDerivedCategory.obj (K) ≅ (η).obj (K) :=
  (F).mapDerivedCategory.mapIso (h.toricDerivedComparison d) ≪≫
    (F).mapDerivedCategoryFactors.app (h.toricLogComplex d) ≪≫
    DerivedCategory.Q.mapIso (h.toricLevelLogFrobenius d r).symm ≪≫
    (h.toricLevelLogShift d r).symm ≪≫
    (η).mapIso (h.toricDerivedComparison d).symm

end PreTilt.IsPrimitiveRootSystem
