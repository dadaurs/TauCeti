/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardReducedExhaustion
public import TauCeti.RingTheory.Prismatic.NygaardResidueBasis

-- Evaluate the action on representatives before and after Frobenius.
import all TauCeti.RingTheory.Prismatic.NygaardWeightPresentation

/-!
# Relative flatness from the grades on the special fibre

Pass from the flat grades of an exhaustive residue filtration to
the relative flatness tests in the Nygaard comparison. The source
reduction at a Frobenius preimage is flat by quotient base change
even when the residue filtration has no chosen basis.
-/

public noncomputable section

open Ideal

universe u

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {R A : Type u} [CommRing R] [CommRing A]
  [DeltaRing p R] [DeltaRing p A] {P : Prism p R} {Q : Prism p A}
  {f : Hom P Q} {d : P.Orientation} (hR : DeltaRing.IsPerfect p R) {e : R}
  (he : DeltaRing.frobenius p R e = d.gen)

local notation "φ" => DeltaRing.frobenius p R
local notation "ψ" => DeltaRing.frobenius p A
local notation "δ" => d.map f
local notation "I" => (span (singleton (p : R)) ⊔ P.ideal)
local notation "J" => (span (singleton (p : A)) ⊔ span (singleton (Orientation.gen δ)))
local notation "H" => (span (singleton (p : A)) ⊔ span (singleton (f e)))
local notation "L" => (A ⧸ span (singleton (Orientation.gen δ)))
local notation "V" => twist ψ L

attribute [local instance] weightResidueAlgebra stepAlgebra

variable {U : Type u} [AddCommGroup U] [Module (R ⧸ P.ideal) U]
  {b : FlatExhaustion (p : R ⧸ P.ideal) U (A ⧸ span {(d.map f).gen})}
  {C : ℕ → Submodule A (twist (DeltaRing.frobenius p A) (A ⧸ span {(d.map f).gen}))}

/-- The coefficient actions here are the canonical ones attached to `f`. -/
def PresentsSteps.residueGrades (hc : f.PresentsSteps d b C)
    (ht : P.IsTransversal) (hu : Q.IsTransversal) : f.ResidueGrades d C := by
  apply hc.toResidueGrades ht hu
  intro r x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [f.stepAlgebra_smul d, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk,
    Ideal.Quotient.factor_mk, f.weightResidue_smul]

namespace ResidueGrades

variable (a : f.ResidueGrades d C)

theorem flat :
    Module.Flat (R ⧸ I) (A ⧸ J) ∧ (∀ n, Module.Flat (R ⧸ I) (a.step n)) ∧
      ∀ n, Module.Flat (R ⧸ I) ((A ⧸ J) ⧸ a.step n) :=
  flat_steps_of_flat_grades a.step a.mono a.exhaustive a.zero a.grade

include a in
theorem flat_preimage :
    Module.Flat (R ⧸ I) (viaRing (f.weightFibreMap d hR he)) := by
  let g := f.weightFibreMap d hR he
  let σ : R ⧸ I →+* R ⧸ I := Ideal.quotientMap (I) (φ) P.le_comap_frobenius
  let q : A ⧸ J →+ viaRing g :=
    (Ideal.Quotient.factor (residue_le_preimage he f)).toAddMonoidHom
  have hq (x : A) : q (Ideal.Quotient.mk (J) x) = Ideal.Quotient.mk (H) x := rfl
  have hσ (x : R) : σ (Ideal.Quotient.mk I x) = weightCoefficient P x := rfl
  refine flat_of_residue_quotient σ q ?_ ?_ ?_ ?_ a.flat.1
  · intro x
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (show A ⧸ H from x)
    exact ⟨_, (hq a).trans ha⟩
  · intro a x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [f.weightResidue_smul d, hq, hσ]
    change Ideal.Quotient.mk (H) (f b * y) =
      f.weightFibreMap d hR he (weightCoefficient P b) * Ideal.Quotient.mk (H) y
    rw [map_mul, weightFibreMap_apply]
  · intro x
    obtain ⟨a, ha⟩ := weightCoefficient_surjective hR P x
    exact ⟨_, (hσ a).trans ha⟩
  · intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha : a ∈ H := Ideal.Quotient.eq_zero_iff_mem.mp hx
    obtain ⟨b, hb, t, ht, rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨y, rfl⟩ := mem_span_singleton.mp ht
    refine ⟨Ideal.Quotient.mk I e, ?_, Ideal.Quotient.mk J y, ?_⟩
    · rw [hσ, ← RingHom.mem_ker, weightCoefficient_ker d hR he]
      exact Ideal.mem_sup_right (mem_span_singleton_self e)
    · rw [f.weightResidue_smul d, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr
        (show b ∈ J from Ideal.mem_sup_left hb), zero_add]

include a in
/-- Relative flatness on the twisted fibre is independent of any
identification of the steps with Nygaard images. -/
theorem flatSteps :
    (∀ n, FlatOnFibre (Ideal.Quotient.mk (H)) (f.weightFibreMap d hR he)
      (.of A (QuotSMulTop (p : A) (C n)))) ∧
    (∀ n, FlatOnFibre (Ideal.Quotient.mk (H)) (f.weightFibreMap d hR he)
      (.of A (QuotSMulTop (p : A) (V ⧸ C n)))) := by
  let F := residueMap ψ (p : A) (δ).gen
  have he' : ψ (f e) = (δ).gen := (f.map_frobenius e).symm.trans (congrArg f he)
  have hl (r : R) (x : V) : F (f.toRingHom r • x) = weightCoefficient P r • F x := by
    change Ideal.Quotient.factor (le_sup_right : span {(δ).gen} ≤ J)
      (Ideal.Quotient.mk _ (ψ (f r)) * (show L from x)) = _
    rw [map_mul, Ideal.Quotient.factor_mk]
    rw [← f.map_frobenius]
    change Ideal.Quotient.mk (J) (f (φ r)) * F x = Ideal.Quotient.mk (I) (φ r) • F x
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (F x)
    rw [← hw, f.weightResidue_smul, map_mul]
  have hm (n : ℕ) (x : V) (hx : x ∈ C n) : F x ∈ a.step n :=
    (a.image n _).mpr ⟨x, hx, rfl⟩
  have hn (n : ℕ) (y : A ⧸ J) (hy : y ∈ a.step n) :
      ∃ x ∈ C n, F x = y := by
    exact (a.image n y).mp hy
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · exact flatOnFibre_submodule f.toRingHom (weightCoefficient P)
      (weightCoefficient_surjective hR P) _ (f.weightFibreMap_apply d hR he)
      le_rfl ((δ).smul_twist_zero he') F (residueMap_zero_iff (map_natCast _ _)) hl
      _ _ (hm n) (hn n) (a.regular n) (a.flat.2.1 n)
  · exact flatOnFibre_quotient f.toRingHom (weightCoefficient P)
      (weightCoefficient_surjective hR P) _ (f.weightFibreMap_apply d hR he)
      le_rfl ((δ).smul_twist_zero he') F residueMap_surj
      (residueMap_zero_iff (map_natCast _ _)) hl _ _ (hm n) (hn n) (a.flat.2.2 n)

include a in
theorem flatDividedFibre (hc : ∀ n, (δ).dividedImage n = C n) :
    (δ).FlatDividedFibre (Ideal.Quotient.mk (H)) (f.weightFibreMap d hR he) := by
  have hf := a.flatSteps hR he
  have hr := a.regular
  rw [← funext hc] at hf hr
  exact ⟨hr, hf.1, hf.2⟩

end ResidueGrades

end TauCeti.Prism.Hom
