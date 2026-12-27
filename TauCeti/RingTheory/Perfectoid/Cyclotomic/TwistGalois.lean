/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.TwistRealization
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.TwistAction

/-!
# Cyclotomic action on the étale realization of a BKF twist

The action on the Witt coordinate is the semilinear action on coefficients corrected by
the integral twist multiplier. It preserves the invariant line and acts by the corresponding
power of the cyclotomic character on it.
-/

public section

noncomputable section

open TauCeti.Perfectoid TauCeti.WittVector TauCeti.BKFModule
open scoped NormedField Valued

universe u

namespace PreTilt

variable {p : ℕ} [Fact p.Prime] {C : Type u} [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsPerfectoidTateRing p C] [Fact ¬IsUnit (p : 𝒪[C])]
  {G : Type*} [Group G] [MulSemiringAction G 𝒪[C]]
  {k : Type u} [Field k] [CharP k p] [MulSemiringAction G k]
  (f : PreTilt 𝒪[C] p →+* k) (hf : ∀ (g : G) (r : PreTilt 𝒪[C] p), f (g • r) = g • f r)
  {ε : PreTilt 𝒪[C] p} (hε : IsPrimitiveRoot
    (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt 𝒪[C] p) p).symm ε)) p)
  (hμ : f ε ≠ 1)

include hf in
/-- The corrected action on the generator of the invariant line, in every degree. -/
theorem smul_map_mu_zpow_mul_map_twistMultiplier (n : ℤ) (g : G) :
    (g • (↑((isUnit_map_mu p f hμ).unit ^ n) : WittVector p k)) *
        WittVector.map f (↑(twistMultiplier ε hε g ^ n)) =
      padicConstants p k
        (↑(cyclotomicCharacter 𝒪[C] p (MulSemiringAction.toRingEquiv G 𝒪[C] g) ^ n)) *
          (↑((isUnit_map_mu p f hμ).unit ^ n) : WittVector p k) := by
  let a := (isUnit_map_mu p f hμ).unit
  let b := twistMultiplier ε hε g
  let c := cyclotomicCharacter 𝒪[C] p (MulSemiringAction.toRingEquiv G 𝒪[C] g)
  let σ := Units.map (MulSemiringAction.toRingHom G (WittVector p k) g).toMonoidHom
  let j := Units.map (WittVector.map (p := p) f).toMonoidHom
  let ι := Units.map (padicConstants p k).toMonoidHom
  have h : σ a * j b = ι c * a := by
    apply Units.ext
    change (g • WittVector.map f (mu p ε)) * WittVector.map f ↑b =
      padicConstants p k ↑c * WittVector.map f (mu p ε)
    rw [← WittVector.map_smul_of_map_smul hf, ← map_mul, smul_mu_mul_twistMultiplier,
      map_mul, mul_comm]
    exact congrArg (· * WittVector.map f (mu p ε))
      (RingHom.congr_fun (ringHom_eq_padicConstants
        ((WittVector.map f).comp (padicIntHom p (PreTilt 𝒪[C] p)))) ↑c)
  exact congrArg Units.val (show σ (a ^ n) * j (b ^ n) = ι (c ^ n) * a ^ n by
    rw [map_zpow, map_zpow, map_zpow, ← mul_zpow, ← mul_zpow, h])

variable [IsAlgClosed k]

include hf in
/-- On the actual integral realization of the BKF twist, the semilinear action in
the original Witt coordinate agrees with scalar multiplication by χ to the twist degree. -/
theorem etaleRealization_twist_cyclotomic (n : ℤ) (g : G) :
    let j := xiTildeWittMap p f hμ
    let hj := xiTildeWittMap_frobenius p f hμ
    let M := twist WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p (PreTilt 𝒪[C] p)) (xiTilde p ε) n
    let t := rankOneSpecialization (j.comp (algebraMap (WittVector p (PreTilt 𝒪[C] p))
      (Localization.Away (xiTilde p ε))))
    let χ := cyclotomicCharacter 𝒪[C] p (MulSemiringAction.toRingEquiv G 𝒪[C] g)
    ∀ x : (etaleRealization j hj).obj M,
      (g • t.symm (etaleRealizationι j hj M x)) * WittVector.map f ↑(twistMultiplier ε hε g ^ n) =
        t.symm (etaleRealizationι j hj M ((↑(χ ^ n) : ℤ_[p]) • x)) := by
  intro j hj M t χ x
  obtain ⟨e, he⟩ := exists_etaleRealization_twist_equiv p f hμ n
  obtain ⟨z, rfl⟩ := e.surjective x
  rw [← e.map_smul, he, he, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    smul_mul', WittVector.smul_padicConstants, mul_assoc,
    smul_map_mu_zpow_mul_map_twistMultiplier f hf hε hμ n g, smul_eq_mul, map_mul,
    ← mul_assoc, mul_comm (padicConstants p k z)]

end PreTilt
