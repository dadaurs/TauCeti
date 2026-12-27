/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.Quotient
public import TauCeti.Algebra.Category.BKFModule.RankOneRealization

/-!
# Étale realization of torsion quotients

The étale realization of the quotient by an ideal is the quotient of the `p`-adic
integers by the contraction of that ideal after extension to the Witt vectors.
In particular, the realization of the quotient by `p ^ n` retains its full torsion.
-/

public section

noncomputable section

open CategoryTheory ModuleCat

universe u

namespace TauCeti.BKFModule

open TauCeti.WittVector

variable {A L : Type u} [CommRing A] [CommRing L] [Algebra A L] {φ : A →+* A}
  {ϖ : A} {I : Ideal A} (hI : I.FG)
  (hφ : I.map ((algebraMap A L).comp φ) = I.map (algebraMap A L)) (hϖ : ϖ ∈ I.radical)

/-- The projection from the unit BKF module to a torsion quotient. -/
def quotientProjection : unit φ L ϖ ⟶ quotient hI hφ hϖ :=
  homMk (ModuleCat.ofHom I.mkQ) (by
    apply (map_comp_linearization_hom_iff _).mpr
    intro x
    refine (congrArg ((ModuleCat.extendScalars (algebraMap A L)).map (ModuleCat.ofHom I.mkQ))
      (unit_frobenius_apply (φ := φ) (L := L) ϖ x)).trans ?_
    exact (ExtendScalars.map_oneTmul (algebraMap A L) (ModuleCat.ofHom I.mkQ) (φ x)).trans
      (quotient_frobenius_mk hI hφ hϖ x).symm)

@[simp]
theorem quotientProjection_hom_hom :
    (quotientProjection hI hφ hϖ).hom.hom = ModuleCat.ofHom I.mkQ :=
  homMk_hom_hom _ _

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [IsAlgClosed k]
  (j : L →+* WittVector p k)
  (hj : (j.comp (algebraMap A L)).comp φ =
    (_root_.WittVector.frobeniusEquiv p k).toRingHom.comp (j.comp (algebraMap A L)))

private theorem quotientProjection_specialization {B : Type u} [CommRing B] (c : A →+* B)
    (z : B) :
    (extendScalarsQuotientRingHomIso c I).hom
        ((ModuleCat.extendScalars c).map (quotientProjection hI hφ hϖ).hom.hom
          (rankOneSpecialization c z)) =
      Ideal.Quotient.mk (I.map c) z := by
  have he : rankOneSpecialization c z =
      z • ExtendScalars.oneTmul c (ModuleCat.of A A) (1 : A) := by
    rw [← rankOneSpecialization_one, ← map_smul, smul_eq_mul, mul_one]
  erw [quotientProjection_hom_hom, he, map_smul, ExtendScalars.map_oneTmul, map_smul,
    ExtendScalars.oneTmul_apply c]
  have h := extendScalarsQuotientRingHomIso_hom_tmul c I 1 1
  rw [map_one, mul_one, map_one] at h
  exact (congrArg (z • ·) h).trans (by erw [Algebra.smul_def, mul_one]; rfl)

/-- The realization of a torsion quotient is the quotient by the contraction to
the `p`-adic integers of the ideal in the Witt extension. -/
theorem nonempty_etaleRealization_quotient_equiv :
    Nonempty ((ℤ_[p] ⧸ (I.map (j.comp (algebraMap A L))).comap (padicConstants p k)) ≃ₗ[ℤ_[p]]
      (etaleRealization j hj).obj (quotient hI hφ hϖ)) := by
  let c := j.comp (algebraMap A L)
  let q := quotientProjection hI hφ hϖ
  let Q := quotient hI hφ hϖ
  let T := etaleRealization j hj (ϖ := ϖ)
  obtain ⟨e, he⟩ := exists_etaleRealization_rankOne_equiv ϖ 1 j hj 1 (by simp)
  let l := (T.map q).hom.comp e.toLinearMap
  have hs : Function.Surjective l := by
    have hq : Function.Surjective q.hom.hom := by
      unfold q
      rw [quotientProjection_hom_hom]
      exact I.mkQ_surjective
    exact (etaleRealization_map_surjective j hj hq).comp e.surjective
  let E := extendScalarsQuotientRingHomIso c I
  have hl (z : ℤ_[p]) :
      E.hom (etaleRealizationι j hj Q (l z)) = Ideal.Quotient.mk (I.map c) (padicConstants p k z) := by
    have hz := FrobeniusModuleCat.fixedVectorsι_map (padicConstants p k)
      frobenius_padicConstants ((etaleModule j hj).map q) (e z)
    rw [etaleModule_map_hom_f] at hz
    refine (congrArg E.hom.hom hz).trans ?_
    have hz' := he z
    rw [Units.val_one, mul_one] at hz'
    exact (congrArg (fun x ↦ E.hom ((ModuleCat.extendScalars c).map q.hom.hom x)) hz').trans
      (quotientProjection_specialization hI hφ hϖ c _)
  have hk : (I.map c).comap (padicConstants p k) = LinearMap.ker l := by
    ext z
    rw [LinearMap.mem_ker, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, ← hl]
    have hi := ((etaleModule j hj).obj Q).fixedVectorsι_injective _
      frobenius_padicConstants
    exact (E.toLinearEquiv.map_eq_zero_iff).trans
      ⟨(injective_iff_map_eq_zero _).mp hi _, fun h ↦ by rw [h, map_zero]; rfl⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (l.quotKerEquivOfSurjective hs)⟩

variable (φ L p) in
/-- The quotient by `p ^ n` with its canonical BKF linearization. -/
@[expose] def modPow (n : ℕ) : BKFModule φ L (p : A) :=
  quotient (I := Ideal.span {(p : A) ^ n}) (Submodule.fg_span_singleton _)
    (by simp only [Ideal.map_span, Set.image_singleton, map_pow, map_natCast])
    ⟨n, Ideal.subset_span (Set.mem_singleton _)⟩

/-- The realization of the quotient by `p ^ n` is cyclic with that same annihilator. -/
theorem nonempty_etaleRealization_modPow_equiv (n : ℕ) :
    Nonempty ((ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) ≃ₗ[ℤ_[p]]
      (etaleRealization j hj).obj (modPow L φ p n)) := by
  have he : ((Ideal.span {(p : A) ^ n}).map (j.comp (algebraMap A L))).comap
      (padicConstants p k) = Ideal.span {(p : ℤ_[p]) ^ n} := by
    rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
    ext z
    exact padicConstants_mem_span_pow_iff n z
  rw [← he]
  unfold modPow
  exact nonempty_etaleRealization_quotient_equiv _ _ _ j hj

/-- In particular the underlying additive group is `ℤ/p^n`, including `𝔽_p` for degree one. -/
theorem nonempty_etaleRealization_modPow_addEquiv (n : ℕ) :
    Nonempty ((etaleRealization j hj).obj (modPow L φ p n) ≃+ ZMod (p ^ n)) := by
  obtain ⟨e⟩ := nonempty_etaleRealization_modPow_equiv j hj n
  let g := (Ideal.quotEquivOfEq (PadicInt.ker_toZModPow (p := p) n).symm).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) n)))
  exact ⟨e.symm.toAddEquiv.trans g.toAddEquiv⟩

/-- Positive powers yield genuinely nonfree realizations. -/
theorem not_free_etaleRealization_modPow {n : ℕ} (hn : n ≠ 0) :
    ¬ Module.Free ℤ_[p] ((etaleRealization j hj).obj (modPow L φ p n)) := by
  intro h
  obtain ⟨e⟩ := nonempty_etaleRealization_modPow_equiv j hj n
  let I : Ideal ℤ_[p] := Ideal.span {(p : ℤ_[p]) ^ n}
  have h₁ : I ≠ ⊤ := by
    unfold I
    rw [ne_eq, Ideal.span_singleton_eq_top, isUnit_pow_iff hn]
    exact PadicInt.p_nonunit
  have h₀ : I ≠ ⊥ := by
    unfold I
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero n (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have := Ideal.Quotient.nontrivial_iff.mpr h₁
  have : Module.Free ℤ_[p] (ℤ_[p] ⧸ I) := Module.Free.of_equiv e.symm
  exact h₀ (I.annihilator_quotient.symm.trans (Module.annihilator_eq_bot.mpr inferInstance))

end TauCeti.BKFModule
