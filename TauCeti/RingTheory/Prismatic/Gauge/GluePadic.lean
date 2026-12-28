/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.GlueLineMaps
public import Mathlib.RingTheory.WittVector.Compare

/-!
# Endomorphisms of a rank-one F-gauge over the prime field

For any weight and any gluing unit, evaluation at the generator identifies
endomorphisms with the p-adic integers. The inverse acts by multiplication
by the corresponding Witt vector in every degree.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge.line

variable {W : Type*} [CommRing W] {p : ℕ} {s : ℤ}

/-- An endomorphism of the underlying line is scalar in every degree. -/
theorem end_scalar (f : Diagram.Hom (line W p s) (line W p s)) (i : ℤ) (x : W) :
    f.map i x = f.map s 1 * x := by
  let c : W := f.map s 1
  let g : Diagram.Hom (line W p s) (line W p s) :=
    ⟨fun _ ↦ c • LinearMap.id,
      fun i y ↦ (map_smul ((line W p s).t i) c y).symm,
      fun i y ↦ (map_smul ((line W p s).u i) c y).symm⟩
  have h : f = g := hom_ext (show c = c * 1 from (mul_one _).symm)
  exact congrArg (fun h ↦ h.map i x) h

section PrimeField

variable (p : ℕ) [Fact p.Prime] (s : ℤ) (a : (WittVector p (ZMod p))ˣ)

local notation "W₀" => WittVector p (ZMod p)
local notation "L" => line W₀ p s
local notation "G" => gluing p s (WittVector.frobeniusEquiv p (ZMod p)) a

theorem respects_self_zmod (f : Diagram.Hom L L) : f.Respects G G := by
  rw [respects_iff, inv_mul_cancel, difference_same, Units.val_one, one_mul,
    WittVector.frobeniusEquiv_apply, WittVector.frobenius_zmodp, sub_self]

/-- Endomorphisms over the prime field are parametrized by p-adic integers. -/
def endEquivPadic : {f : Diagram.Hom L L // f.Respects G G} ≃ ℤ_[p] :=
  ((Equiv.subtypeUnivEquiv (fun f : Diagram.Hom L L ↦ respects_self_zmod p s a f)).trans
    (homEquivPiece L s)).trans (WittVector.equiv p).toEquiv

theorem endEquivPadic_apply (f : {f : Diagram.Hom L L // f.Respects G G}) :
    endEquivPadic p s a f = WittVector.equiv p (f.val.map s 1) :=
  congrArg (WittVector.equiv p) (homEquivPiece_apply _ _ _)

theorem endEquivPadic_symm_map (z : ℤ_[p]) (i : ℤ) (x : W₀) :
    ((endEquivPadic p s a).symm z).val.map i x = (WittVector.equiv p).symm z * x := by
  have h := (endEquivPadic p s a).apply_symm_apply z
  rw [endEquivPadic_apply] at h
  rw [end_scalar]
  exact congrArg (· * x) ((WittVector.equiv p).injective
    (h.trans ((WittVector.equiv p).apply_symm_apply z).symm))

end PrimeField

end TauCeti.Prismatic.Gauge.line
