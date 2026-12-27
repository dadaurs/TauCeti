/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.GaloisAction

/-!
# The integral Galois multiplier on the Breuil–Kisin–Fargues twist

In the basis in which Frobenius acts by the inverse of the shifted cyclotomic
generator, the Galois multiplier is the unit χ(g) μ / g(μ). It is congruent
to one modulo μ and satisfies the cocycle identity over the integral Witt ring.
-/

public section

noncomputable section

open TauCeti.Perfectoid TauCeti.WittVector
open scoped NormedField Valued

namespace PreTilt

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsPerfectoidTateRing p C] [Fact ¬IsUnit (p : 𝒪[C])]
  {G : Type*} [Group G] [MulSemiringAction G 𝒪[C]]
  (ε : PreTilt 𝒪[C] p) (hε : IsPrimitiveRoot
    (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt 𝒪[C] p) p).symm ε)) p)

include hε in
theorem associated_smul_mu (g : G) : Associated (g • mu p ε) (mu p ε) :=
  associated_of_dvd_dvd
    (by
      simpa only [MulSemiringAction.toRingHom_apply, smul_inv_smul] using
        map_dvd (MulSemiringAction.toRingHom G _ g) (mu_dvd_smul_mu ε hε g⁻¹))
    (mu_dvd_smul_mu ε hε g)

/-- The integral unit correcting the Galois action in the BKF twist basis. -/
def twistMultiplier (g : G) : (WittVector p (PreTilt 𝒪[C] p))ˣ :=
  (associated_smul_mu ε hε g).choose *
    Units.map (padicIntHom p (PreTilt 𝒪[C] p)).toMonoidHom
      (cyclotomicCharacter 𝒪[C] p (MulSemiringAction.toRingEquiv G 𝒪[C] g))

theorem smul_mu_mul_twistMultiplier (g : G) :
    (g • mu p ε) * ↑(twistMultiplier ε hε g) =
      mu p ε * padicIntHom p (PreTilt 𝒪[C] p)
        (cyclotomicCharacter 𝒪[C] p (MulSemiringAction.toRingEquiv G 𝒪[C] g)) := by
  unfold twistMultiplier
  rw [Units.val_mul, ← mul_assoc]
  exact congrArg (· * _) (associated_smul_mu ε hε g).choose_spec

theorem mu_dvd_twistMultiplier_sub_one (g : G) :
    mu p ε ∣ (↑(twistMultiplier ε hε g) : WittVector p (PreTilt 𝒪[C] p)) - 1 := by
  have hz := mu_ne_zero p (ε.ne_one_of_isPrimitiveRoot hε)
  have hd := mu_sq_dvd_smul_mu_sub ε hε g
  rw [mul_comm (padicIntHom _ _ _), ← smul_mu_mul_twistMultiplier ε hε g] at hd
  have h : (g • mu p ε) * mu p ε ∣
      (g • mu p ε) * (↑(twistMultiplier ε hε g) - 1) := by
    rw [mul_sub, mul_one, ← neg_sub, dvd_neg]
    refine dvd_trans ?_ hd
    rw [pow_two]
    exact mul_dvd_mul (associated_smul_mu ε hε g).dvd dvd_rfl
  exact (mul_dvd_mul_iff_left ((smul_ne_zero_iff_ne g).mpr hz)).mp h

theorem twistMultiplier_mul (g h : G) :
    (↑(twistMultiplier ε hε (g * h)) : WittVector p (PreTilt 𝒪[C] p)) =
      (g • (↑(twistMultiplier ε hε h) : WittVector p (PreTilt 𝒪[C] p))) *
        ↑(twistMultiplier ε hε g) := by
  have hz := mu_ne_zero p (ε.ne_one_of_isPrimitiveRoot hε)
  apply mul_left_cancel₀ (show (g * h) • mu p ε ≠ 0 from (smul_ne_zero_iff_ne _).mpr hz)
  rw [smul_mu_mul_twistMultiplier, mul_smul, ← mul_assoc, ← smul_mul',
    smul_mu_mul_twistMultiplier, smul_mul']
  have hfix (z : ℤ_[p]) : g • padicIntHom p (PreTilt 𝒪[C] p) z =
      padicIntHom p (PreTilt 𝒪[C] p) z := by
    rw [WittVector.smul_def, map_padicIntHom]
  rw [hfix, mul_right_comm (g • mu p ε), smul_mu_mul_twistMultiplier, map_mul,
    map_mul, Units.val_mul, map_mul, mul_assoc]

/-- Compatibility of the Galois multiplier with the localized Frobenius. -/
theorem frobenius_twistMultiplier_mul_smul_xiTilde (g : G) :
    WittVector.frobenius (↑(twistMultiplier ε hε g) : WittVector p (PreTilt 𝒪[C] p)) *
      (g • xiTilde p ε) = ↑(twistMultiplier ε hε g) * xiTilde p ε := by
  have hz := mu_ne_zero p (ε.ne_one_of_isPrimitiveRoot hε)
  have hf : WittVector.frobenius (mu p ε) = xiTilde p ε * mu p ε :=
    frobeniusEquiv_mu_eq_xiTilde_mul p ε
  have h := congrArg WittVector.frobenius (smul_mu_mul_twistMultiplier ε hε g)
  rw [map_mul, WittVector.frobenius_smul, hf, smul_mul', map_mul, hf,
    frobenius_padicIntHom] at h
  apply mul_right_cancel₀ (show g • mu p ε ≠ 0 from (smul_ne_zero_iff_ne _).mpr hz)
  rw [mul_assoc, mul_comm (WittVector.frobenius _), h, mul_assoc, ← smul_mu_mul_twistMultiplier ε hε g]
  ac_rfl

@[simp]
theorem twistMultiplier_one : twistMultiplier ε hε (1 : G) = 1 := by
  apply Units.ext
  have h := smul_mu_mul_twistMultiplier ε hε (1 : G)
  rw [one_smul, map_one, map_one, Units.val_one, map_one] at h
  exact mul_left_cancel₀ (mu_ne_zero p (ε.ne_one_of_isPrimitiveRoot hε)) h

/-- The integral multiplier is trivial on the Hodge–Tate specialization. -/
@[simp]
theorem fontaineTheta_twistMultiplier (g : G) :
    WittVector.fontaineTheta 𝒪[C] p (twistMultiplier ε hε g) = 1 := by
  have h := map_dvd (WittVector.fontaineTheta 𝒪[C] p) (mu_dvd_twistMultiplier_sub_one ε hε g)
  rwa [fontaineTheta_mu_eq_zero ε (ε.untilt_eq_one_of_isPrimitiveRoot hε), zero_dvd_iff,
    map_sub, map_one, sub_eq_zero] at h

end PreTilt
