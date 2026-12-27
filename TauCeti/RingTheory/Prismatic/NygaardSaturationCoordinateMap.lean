/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardSaturationComparison
public import TauCeti.RingTheory.Prismatic.NygaardSaturationImageCoordinates

/-!
# Resolution-level coordinates of a q-oriented Nygaard grade

For a finite basis over a scalar algebra S, the derived reduction of the
grade at the r-th prism thickening has a concrete augmentation onto a
direct sum of copies of S/p^r, with the same basis indices.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Ideal TensorProduct

universe u

namespace TauCeti.Prism.IsTransversal

open QCrys Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {B : Type u} [CommRing B] [DeltaRing p B]
  {P : Prism p B} (hP : P.IsTransversal) {q : B}
  (hq : DeltaRing.frobenius p B q = q ^ p)
  (hd : P.ideal = span {qInteger q p})

local notation "J" => Prism.ideal P
local notation "N" => fil (DeltaRing.frobenius p B) J

variable {S : Type u} {ι : Type} [CommRing S] [Algebra B S] [Finite ι] {n : ℕ}
  [Module S (gr (DeltaRing.frobenius p B) P.ideal n)]
  [IsScalarTower B S (gr (DeltaRing.frobenius p B) P.ideal n)]
  (b : Module.Basis ι S (gr (DeltaRing.frobenius p B) P.ideal n))

variable (r : ℕ) (T : ProjectiveResolution (ModuleCat.of B (B ⧸ P.ideal ^ r)))

local notation "G" => gr (DeltaRing.frobenius p B) J n
local notation "K" => T.complex.tensorCoefficients.obj (ModuleCat.of B G)
local notation "L" => span {(p : S)} ^ r

/-- The chain-level degree comparison after reduction by a prism thickening. -/
def nygaardGrCoordinateMap :
    K ⟶ (ChainComplex.single₀ (ModuleCat.{u} B)).obj (ModuleCat.of B (ι → S ⧸ L)) :=
  nygaardGrReduction n _ T (hP.ideal_pow_inf_nygaard r n) ≫
    (ChainComplex.single₀ (ModuleCat.{u} B)).map
      (hP.nygaardGrIdealCoordinates hq hd b r).toModuleIso.hom

theorem quasiIso_nygaardGrCoordinateMap :
    QuasiIso (hP.nygaardGrCoordinateMap hq hd b r T) := by
  have := hP.quasiIso_nygaardGrReduction_ideal_pow n r T
  unfold nygaardGrCoordinateMap
  infer_instance

/-- A tensor maps to the coordinates of its augmented multiple. -/
theorem nygaardGrCoordinateMap_f_zero_tmul
    (x : N n) (y : T.complex.X 0) {a : B} (hy : T.π.f 0 y = Ideal.Quotient.mk (J ^ r) a)
    (i : ι) :
    (hP.nygaardGrCoordinateMap hq hd b r T).f 0
        ((Submodule.Quotient.mk x : G) ⊗ₜ[B] y) i =
      Ideal.Quotient.mk L (b.equivFun (a • Submodule.Quotient.mk x) i) := by
  have he := congrArg (fun z ↦ hP.nygaardGrIdealCoordinates hq hd b r z i)
    (nygaardGrReduction_f_zero_tmul n _ T (hP.ideal_pow_inf_nygaard r n) x y hy)
  exact he.trans (hP.nygaardGrIdealCoordinates_mk hq hd b r (a • x) i)

/-- A basis class tensored with a lift of one maps to its coordinate vector. -/
theorem nygaardGrCoordinateMap_f_zero_basis [DecidableEq ι]
    (y : T.complex.X 0) (hy : T.π.f 0 y = (1 : B ⧸ J ^ r)) (i j : ι) :
    (hP.nygaardGrCoordinateMap hq hd b r T).f 0 ((b i) ⊗ₜ[B] y) j =
      if i = j then 1 else 0 := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (b i)
  have he := hP.nygaardGrCoordinateMap_f_zero_tmul hq hd b r T x y
    (a := 1) (by rw [map_one]; exact hy) j
  rw [hx, one_smul, Module.Basis.equivFun_self, apply_ite (Ideal.Quotient.mk _),
    map_one, map_zero] at he
  exact he

end TauCeti.Prism.IsTransversal
