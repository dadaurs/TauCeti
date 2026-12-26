/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Module.FinitePresentation
import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing
import TauCeti.RingTheory.WittVector.FinitePresentation
import TauCeti.Topology.Algebra.Valued.NormedValued

/-!
# Checks for finitely presented modules over `A_inf`

Let `C` be a nonarchimedean field whose ring of integers `O_C` is `p`-adically complete with `p` not
a unit, such as a complete algebraically closed extension of `ℚ_p`. The tilt `O_C♭` is a perfect
valuation ring, so the results on finitely presented modules over `W(V)` apply to
`A_inf = W(O_C♭)`. They are stated here in the form of Bhatt–Morrow–Scholze, *Integral `p`-adic
Hodge theory*, Lemma 4.9, where `M[1/p]` is finite free over `A_inf[1/p]`. The modules
`A_inf ⧸ (p ^ n)`, whose localization is zero, satisfy the hypotheses and are torsion.
-/

namespace TauCeti.AinfFinitePresentationChecks

open CategoryTheory Limits Submodule TauCeti.Module
open scoped _root_.NormedField _root_.Valued

universe w u

variable {p : ℕ} [Fact p.Prime] {C : Type u} [NontriviallyNormedField C] [IsUltrametricDist C]
  [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) 𝒪[C]]

section

variable (M : Type u) [AddCommGroup M] [Module (WittVector p (PreTilt 𝒪[C] p)) M]
  [Module.FinitePresentation (WittVector p (PreTilt 𝒪[C] p)) M]
  [Module.Free (Localization.Away (p : WittVector p (PreTilt 𝒪[C] p)))
    (LocalizedModule (.powers (p : WittVector p (PreTilt 𝒪[C] p))) M)]

/-- Lemma 4.9 (i): `M` is perfect. -/
example [HasDerivedCategory.{w} (ModuleCat.{u} (WittVector p (PreTilt 𝒪[C] p)))] :
    TauCeti.DerivedDeRham.IsPerfect (WittVector p (PreTilt 𝒪[C] p))
      ((DerivedCategory.singleFunctor (ModuleCat.{u} (WittVector p (PreTilt 𝒪[C] p))) 0).obj
        (ModuleCat.of _ M)) :=
  WittVector.isPerfect_singleFunctor_obj (Localization.Away (p : WittVector p (PreTilt 𝒪[C] p)))
    (LocalizedModule.mkLinearMap (.powers (p : WittVector p (PreTilt 𝒪[C] p))) M) 0

/-- Lemma 4.9 (ii): the torsion submodule is killed by a power of `p`. -/
example : ∃ n : ℕ, ∀ x ∈ torsion (WittVector p (PreTilt 𝒪[C] p)) M,
    (p : WittVector p (PreTilt 𝒪[C] p)) ^ n • x = 0 :=
  (WittVector.exists_torsion_eq_torsionBy_p_pow
    (Localization.Away (p : WittVector p (PreTilt 𝒪[C] p)))
    (LocalizedModule.mkLinearMap (.powers (p : WittVector p (PreTilt 𝒪[C] p))) M)).imp
    fun _ hn _ hx ↦ hn.le hx

/-- Lemma 4.9 (ii): the torsion submodule is finitely presented. -/
example : Module.FinitePresentation (WittVector p (PreTilt 𝒪[C] p))
    (torsion (WittVector p (PreTilt 𝒪[C] p)) M) :=
  WittVector.finitePresentation_torsion (Localization.Away (p : WittVector p (PreTilt 𝒪[C] p)))
    (LocalizedModule.mkLinearMap (.powers (p : WittVector p (PreTilt 𝒪[C] p))) M)

/-- Lemma 4.9 (ii): the torsion submodule is perfect. -/
example [HasDerivedCategory.{w} (ModuleCat.{u} (WittVector p (PreTilt 𝒪[C] p)))] :
    TauCeti.DerivedDeRham.IsPerfect (WittVector p (PreTilt 𝒪[C] p))
      ((DerivedCategory.singleFunctor (ModuleCat.{u} (WittVector p (PreTilt 𝒪[C] p))) 0).obj
        (ModuleCat.of _ (torsion (WittVector p (PreTilt 𝒪[C] p)) M))) :=
  WittVector.isPerfect_singleFunctor_obj_torsion
    (Localization.Away (p : WittVector p (PreTilt 𝒪[C] p)))
    (LocalizedModule.mkLinearMap (.powers (p : WittVector p (PreTilt 𝒪[C] p))) M) 0

/-- Lemma 4.9 (iii): `Tor₂(M, W(k)) = 0` for the residue field `k` of `O_C♭`. -/
example : IsZero (((Tor (ModuleCat.{u} (WittVector p (PreTilt 𝒪[C] p))) 2).obj
    (ModuleCat.of _ M)).obj
      ((ModuleCat.restrictScalars (WittVector.map (IsLocalRing.residue (PreTilt 𝒪[C] p)))).obj
        (ModuleCat.of _ (WittVector p (IsLocalRing.ResidueField (PreTilt 𝒪[C] p)))))) :=
  WittVector.isZero_Tor_two_map (Localization.Away (p : WittVector p (PreTilt 𝒪[C] p)))
    (LocalizedModule.mkLinearMap (.powers (p : WittVector p (PreTilt 𝒪[C] p))) M) _

/-- Lemma 4.9 (iii): if `ϖ` is a nonunit of `O_C♭` and `M` has no `[ϖ]`-torsion, then
`Tor_i(M, W(k)) = 0` for `i > 0`. -/
example {ϖ : PreTilt 𝒪[C] p} (hϖ : ¬IsUnit ϖ)
    (hM : IsSMulRegular M (WittVector.teichmuller p ϖ)) (i : ℕ) :
    IsZero (((Tor (ModuleCat.{u} (WittVector p (PreTilt 𝒪[C] p))) (i + 1)).obj
      (ModuleCat.of _ M)).obj
        ((ModuleCat.restrictScalars (WittVector.map (IsLocalRing.residue (PreTilt 𝒪[C] p)))).obj
          (ModuleCat.of _ (WittVector p (IsLocalRing.ResidueField (PreTilt 𝒪[C] p)))))) :=
  WittVector.isZero_Tor_succ_map_of_isSMulRegular_teichmuller
    (Localization.Away (p : WittVector p (PreTilt 𝒪[C] p)))
    (LocalizedModule.mkLinearMap (.powers (p : WittVector p (PreTilt 𝒪[C] p))) M)
    (fun _ ha ↦ PreTilt.exists_dvd_pow_of_not_isUnit
      (fun _ _ ↦ (Valuation.integer.integers
        (NormedField.valuation (K := C))).exists_dvd_pow_of_not_isUnit) hϖ ha) hM _ i

end

/-- The torsion module `A_inf ⧸ (p ^ n)` satisfies the hypotheses, as its localization is zero. -/
example (n : ℕ) : HasFiniteFreeResolutionLE (WittVector p (PreTilt 𝒪[C] p)) 2
    (WittVector p (PreTilt 𝒪[C] p) ⧸ Ideal.span {(p : WittVector p (PreTilt 𝒪[C] p)) ^ n}) := by
  let I := Ideal.span {(p : WittVector p (PreTilt 𝒪[C] p)) ^ n}
  let S := Submonoid.powers (p : WittVector p (PreTilt 𝒪[C] p))
  have : Module.FinitePresentation (WittVector p (PreTilt 𝒪[C] p)) (_ ⧸ I) :=
    .quotient (fg_span_singleton _)
  have : Subsingleton (LocalizedModule S (_ ⧸ I)) := by
    refine (IsLocalizedModule.subsingleton_iff S (LocalizedModule.mkLinearMap S _)).mpr
      fun x ↦ ⟨p ^ n, ⟨n, rfl⟩, ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_right x _ (Ideal.mem_span_singleton_self _))
  exact WittVector.hasFiniteFreeResolutionLE_two
    (Localization.Away (p : WittVector p (PreTilt 𝒪[C] p))) (LocalizedModule.mkLinearMap S _)

end TauCeti.AinfFinitePresentationChecks
