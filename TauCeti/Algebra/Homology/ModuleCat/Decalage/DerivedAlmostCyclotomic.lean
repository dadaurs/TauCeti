/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.DerivedAlmostIntersection
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Specialization.Kernel
public import TauCeti.RingTheory.WittVector.Ideal.Basic

/-!
# The complementary-factor intersection for cyclotomic periods

Over the tilt of the integers of a perfectoid field, μ and its inverse
Frobenius translates lie in the Witt ideal W(m). The intersection
criterion for μ on A_inf therefore follows by restricting to the
factorizations μ = ξᵣ φ⁻ʳ(μ) and applying the infinite specialization
kernel computation of Bhatt–Morrow–Scholze, Lemma 3.23.
-/

public section

open Submodule IsLocalRing
open scoped Pointwise

namespace Submodule

/-- Transport the scalar intersection criterion by a ring automorphism
preserving the ideal of multipliers. -/
lemma complementaryFactorInf_eq_ringEquiv {R : Type*} [CommRing R]
    {I : Ideal R} {f : R} (e : R ≃+* R) (he : ∀ a ∈ I, e a ∈ I)
    (h : complementaryFactorInf I f R = f • (⊤ : Submodule R R)) :
    complementaryFactorInf I (e f) R = e f • (⊤ : Submodule R R) := by
  refine complementaryFactorInf_eq_smul_top_iff.mpr fun x hx ↦ ?_
  obtain ⟨y, hy⟩ := complementaryFactorInf_eq_smul_top_iff.mp h (e.symm x) (by
    intro a b hab
    obtain ⟨z, hz⟩ := hx ⟨e a, he _ a.property⟩ (e b) (by rw [hab, map_mul])
    refine ⟨e.symm z, e.injective ?_⟩
    rw [smul_eq_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply]
    exact hz)
  exact ⟨e y, by rw [smul_eq_mul, ← map_mul, ← smul_eq_mul, hy, e.apply_symm_apply]⟩

end Submodule

namespace PreTilt

open TauCeti.Perfectoid _root_.WittVector

variable {p : ℕ} [Fact p.Prime]

section Valuation

variable {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V] [Fact ¬IsUnit (p : V)]
  [IsAdicComplete (Ideal.span {(p : V)}) V]

/-- If the untilt of ε is 1, μ belongs to the full Witt ideal of the
maximal ideal of the tilt. -/
lemma mu_mem_wittIdeal_maximalIdeal {ε : PreTilt V p} (hε : ε.untilt = 1) :
    mu p ε ∈ WittVector.ideal p (maximalIdeal (PreTilt V p)) := by
  let m := maximalIdeal (PreTilt V p)
  have he : ε - 1 ∈ m := by
    refine (mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr fun hu ↦ ?_)
    have h := hu.map (PreTilt.coeff 0)
    rw [map_sub, ← mk_untilt_eq_coeff_zero, hε, map_one, map_one, sub_self] at h
    exact not_isUnit_zero h
  have hq : Ideal.Quotient.mk m ε = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk m), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr he
  have hx : mu p ε ∈ RingHom.ker (WittVector.map (Ideal.Quotient.mk m)) := by
    rw [RingHom.mem_ker, mu_eq, map_sub, map_one, map_teichmuller, hq, map_one, sub_self]
  rwa [WittVector.ker_map, Ideal.mk_ker] at hx

end Valuation

section Field

open scoped NormedField Valued

variable {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsPerfectoidTateRing p C]
  [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) (𝒪[C])]

local notation "B" => PreTilt (𝒪[C]) p
local notation "W" => WittVector p (B)
local notation "J" => WittVector.ideal p (maximalIdeal (B))
local notation "φ" => WittVector.frobeniusEquiv p (B)

variable (ε : PreTilt (𝒪[C]) p)
  (hε : IsPrimitiveRoot
    (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)

include hε

omit [CompleteSpace C] [IsPerfectoidTateRing p C] in
lemma iterate_frobeniusEquiv_symm_mu_mem_wittIdeal (r : ℕ) :
    ((φ).symm^[r]) (mu p ε) ∈ (J) := by
  induction r with
  | zero => exact mu_mem_wittIdeal_maximalIdeal (ε.untilt_eq_one_of_isPrimitiveRoot hε)
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    apply (WittVector.frobenius_mem_ideal_iff_of_isRadical
      (Ideal.IsPrime.isRadical (inferInstance : (maximalIdeal (B)).IsPrime))).mp
    change (φ) ((φ).symm _) ∈ (J)
    rwa [RingEquiv.apply_symm_apply]

/-- The scalar intersection in BMS, Lemma 9.13, using only the inverse
Frobenius divisors of μ. -/
theorem complementaryFactorInf_mu :
    complementaryFactorInf (J) (mu p ε) (W) =
      mu p ε • (⊤ : Submodule (W) (W)) := by
  refine complementaryFactorInf_eq_smul_top_iff.mpr fun x hx ↦ ?_
  have hm : x ∈ Ideal.span {mu p ε} := by
    rw [← iInf_span_xiLevel_eq_span_mu ε hε]
    simp only [Submodule.mem_iInf]
    intro r _
    obtain ⟨y, hy⟩ := hx ⟨_, iterate_frobeniusEquiv_symm_mu_mem_wittIdeal ε hε r⟩
      (xiLevel p ε r) (mu_eq_xiLevel_mul p ε r)
    exact Ideal.mem_span_singleton.mpr ⟨y, hy.symm⟩
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hm
  exact ⟨y, hy.symm⟩

/-- The same scalar intersection for the periods defining the
non-integral summands in BMS, Lemma 9.13. -/
theorem complementaryFactorInf_iterate_frobeniusEquiv_symm_mu (r : ℕ) :
    complementaryFactorInf (J) (((φ).symm^[r]) (mu p ε)) (W) =
      ((φ).symm^[r]) (mu p ε) • (⊤ : Submodule (W) (W)) := by
  induction r with
  | zero => exact complementaryFactorInf_mu ε hε
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    refine complementaryFactorInf_eq_ringEquiv (φ).symm (fun a ha ↦ ?_) ih
    apply (WittVector.frobenius_mem_ideal_iff_of_isRadical
      (Ideal.IsPrime.isRadical (inferInstance : (maximalIdeal (B)).IsPrime))).mp
    change (φ) ((φ).symm a) ∈ (J)
    rwa [RingEquiv.apply_symm_apply]

end Field

end PreTilt
