/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardSaturationAugmentation

/-!
# Derived comparison with the grade of the image filtration

For a transversal prism, reducing a Nygaard grade using a projective
resolution of the coefficient quotient computes the corresponding grade
of the images. This works over both kinds of thickening and for any
resolution. The comparison on pure tensors is reduction of representatives.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Ideal TensorProduct

universe u

namespace TauCeti.Prism.IsTransversal

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {B : Type u} [CommRing B] [DeltaRing p B]
  {P : Prism p B} (n : ℕ) (I : Ideal B)
  (R : ProjectiveResolution (ModuleCat.of B (B ⧸ I)))

local notation "φ" => DeltaRing.frobenius p B
local notation "J" => Prism.ideal P
local notation "N" => fil φ J
local notation "G" => gr φ J n
local notation "U" => ModuleCat.of B G
local notation "C" => R.complex.tensorCoefficients.obj U

/-- The augmented comparison, landing in the grade of the image filtration. -/
def nygaardGrReduction (h : I ⊓ N n = I * N n) :
    C ⟶ (ChainComplex.single₀ (ModuleCat.{u} B)).obj (ModuleCat.of B (nygaardImageGrade P I n)) :=
  reductionAugmentation G I R ≫ (ChainComplex.single₀ (ModuleCat.{u} B)).map
    (gradeReductionEquiv I (N n) (N (n + 1)) (fil_antitone n.le_succ) h).toModuleIso.hom

theorem nygaardGrReduction_f_zero_tmul (h : I ⊓ N n = I * N n)
    (x : N n) (y : R.complex.X 0) {b : B} (hy : R.π.f 0 y = Ideal.Quotient.mk I b) :
    (nygaardGrReduction n I R h).f 0 ((Submodule.Quotient.mk x : G) ⊗ₜ[B] y) =
      (Submodule.Quotient.mk (stepReduction I (N n) (b • x)) : nygaardImageGrade P I n) := by
  exact (congrArg (gradeReductionEquiv I (N n) (N (n + 1)) (fil_antitone n.le_succ) h)
    (reductionAugmentation_f_zero_tmul G I R (Submodule.Quotient.mk x) y hy)).trans
      (gradeReductionEquiv_mk I (N n) (N (n + 1)) (fil_antitone n.le_succ) h (b • x))

/-- Higher Tor vanishing makes the augmented comparison a quasi-isomorphism. -/
theorem quasiIso_nygaardGrReduction (h : I ⊓ N n = I * N n)
    (ht : ∀ i, IsZero (((Tor (ModuleCat.{u} B) (i + 1)).obj U).obj
      (ModuleCat.of B (B ⧸ I)))) : QuasiIso (nygaardGrReduction n I R h) := by
  have := quasiIso_reductionAugmentation G I R ht
  unfold nygaardGrReduction
  infer_instance

variable (hP : P.IsTransversal)

/-- Derived reduction of a grade modulo a power of the prism ideal. -/
theorem quasiIso_nygaardGrReduction_ideal_pow (r : ℕ)
    (T : ProjectiveResolution (ModuleCat.of B (B ⧸ J ^ r))) :
    QuasiIso (nygaardGrReduction n _ T (hP.ideal_pow_inf_nygaard r n)) :=
  quasiIso_nygaardGrReduction _ _ _ _ (hP.isZero_Tor_gr_nygaard_ideal_pow r n)

/-- Derived reduction of a grade modulo a power of the residue prime. -/
theorem quasiIso_nygaardGrReduction_natCast_pow (r : ℕ)
    (T : ProjectiveResolution (ModuleCat.of B (B ⧸ span {(p : B)} ^ r))) :
    QuasiIso (nygaardGrReduction n _ T (hP.natCast_pow_inf_nygaard r n)) :=
  quasiIso_nygaardGrReduction _ _ _ _ (hP.isZero_Tor_gr_nygaard_natCast_pow r n)

end TauCeti.Prism.IsTransversal
