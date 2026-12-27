/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.Cotangent.Invertible
public import TauCeti.RingTheory.Prismatic.Hom

/-!
# Functoriality of conormal powers for maps of prisms

For a map of prisms, rigidity gives equality of the extended ideal and the target
ideal. Thus every conormal power commutes with ordinary extension of scalars along
the induced map on residue rings. Neither an orientation nor boundedness is needed.
-/

public noncomputable section

open TensorProduct PiTensorProduct

namespace TauCeti.Prism.Hom

variable {p : ℕ} [Fact p.Prime] {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [DeltaRing p A] [DeltaRing p B] [DeltaRing p C]
  {P : Prism p A} {Q : Prism p B} {R : Prism p C} (f : Hom P Q) (g : Hom Q R)

/-- Map on the reductions of two prisms. -/
@[expose] def residue : A ⧸ P.ideal →+* B ⧸ Q.ideal :=
  Ideal.quotientMap Q.ideal f.toRingHom (Ideal.map_le_iff_le_comap.mp f.map_ideal_le)

@[simp] theorem residue_mk (x : A) :
    f.residue (Ideal.Quotient.mk P.ideal x) = Ideal.Quotient.mk Q.ideal (f x) := rfl

@[simp] theorem id_residue (x : A ⧸ P.ideal) : (Hom.id P).residue x = x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [residue_mk, id_apply]

@[simp] theorem comp_residue (x : A ⧸ P.ideal) :
    (g.comp f).residue x = g.residue (f.residue x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [residue_mk, comp_apply, residue_mk, residue_mk]

/-- The induced semilinear map on the conormal lines. -/
@[expose] def conormal : P.ideal.Cotangent →ₛₗ[f.residue] Q.ideal.Cotangent :=
  Ideal.conormalMap f.toRingHom (Ideal.map_le_iff_le_comap.mp f.map_ideal_le)

@[simp] theorem conormal_toCotangent (x : P.ideal) :
    f.conormal (P.ideal.toCotangent x) = Q.ideal.toCotangent ⟨f x, f.map_mem x.property⟩ := rfl

@[simp] theorem id_conormal (x : P.ideal.Cotangent) : (Hom.id P).conormal x = x := by
  obtain ⟨y, rfl⟩ := P.ideal.toCotangent_surjective x
  rw [conormal_toCotangent]
  exact congrArg P.ideal.toCotangent (Subtype.ext (id_apply P y))

@[simp] theorem comp_conormal (x : P.ideal.Cotangent) :
    (g.comp f).conormal x = g.conormal (f.conormal x) := by
  obtain ⟨y, rfl⟩ := P.ideal.toCotangent_surjective x
  rw [conormal_toCotangent, conormal_toCotangent, conormal_toCotangent]
  exact congrArg R.ideal.toCotangent (Subtype.ext (comp_apply g f y))

/-- The semilinear map on the twisting factors in degree `n`. -/
@[expose] def conormalPower (n : ℕ) :
    (⨂[A ⧸ P.ideal]^n) P.ideal.Cotangent →ₛₗ[f.residue] (⨂[B ⧸ Q.ideal]^n) Q.ideal.Cotangent :=
  PiTensorProduct.map fun _ ↦ f.conormal

@[simp] theorem conormalPower_tprod (n : ℕ) (x : Fin n → P.ideal.Cotangent) :
    f.conormalPower n (tprod (A ⧸ P.ideal) x) =
      tprod (B ⧸ Q.ideal) (fun i ↦ f.conormal (x i)) :=
  PiTensorProduct.map_tprod _ _

@[simp] theorem id_conormalPower (n : ℕ) (x : (⨂[A ⧸ P.ideal]^n) P.ideal.Cotangent) :
    (Hom.id P).conormalPower n x = x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r v => simp only [LinearMap.map_smulₛₗ, id_residue, conormalPower_tprod, id_conormal]
  | add _ _ hx hy => rw [map_add, hx, hy]

@[simp] theorem comp_conormalPower (n : ℕ) (x : (⨂[A ⧸ P.ideal]^n) P.ideal.Cotangent) :
    (g.comp f).conormalPower n x = g.conormalPower n (f.conormalPower n x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    simp only [LinearMap.map_smulₛₗ, comp_residue, conormalPower_tprod, comp_conormal]
  | add _ _ hx hy => rw [map_add, hx, hy, map_add, map_add]

/-- Base change of the conormal line. -/
@[expose] def conormalBaseChange :
    letI := f.residue.toAlgebra
    (B ⧸ Q.ideal) ⊗[A ⧸ P.ideal] P.ideal.Cotangent ≃ₗ[B ⧸ Q.ideal] Q.ideal.Cotangent :=
  Ideal.conormalBaseChange f.toRingHom f.map_ideal_eq

theorem conormalBaseChange_tmul (b : B ⧸ Q.ideal) (x : P.ideal.Cotangent) :
    letI := f.residue.toAlgebra
    f.conormalBaseChange (b ⊗ₜ[A ⧸ P.ideal] x) = b • f.conormal x := rfl

/-- Base change of the twisting factor in any degree. -/
@[expose] def conormalPowerBaseChange (n : ℕ) :
    letI := f.residue.toAlgebra
    (B ⧸ Q.ideal) ⊗[A ⧸ P.ideal] (⨂[A ⧸ P.ideal]^n) P.ideal.Cotangent ≃ₗ[B ⧸ Q.ideal]
      (⨂[B ⧸ Q.ideal]^n) Q.ideal.Cotangent :=
  Ideal.conormalPowerBaseChange f.toRingHom f.map_ideal_eq n

theorem conormalPowerBaseChange_tmul (n : ℕ) (b : B ⧸ Q.ideal)
    (x : (⨂[A ⧸ P.ideal]^n) P.ideal.Cotangent) :
    letI := f.residue.toAlgebra
    f.conormalPowerBaseChange n (b ⊗ₜ[A ⧸ P.ideal] x) = b • f.conormalPower n x := rfl

end TauCeti.Prism.Hom
