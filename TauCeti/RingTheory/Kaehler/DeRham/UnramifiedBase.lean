/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.Basic
public import TauCeti.RingTheory.Kaehler.UnramifiedBase

/-!
# Changing the base of the algebraic de Rham complex

In a tower of commutative rings, changing the base of the differential
forms of the top ring preserves the grading and commutes with exterior
differentiation. When the intermediate ring is formally unramified, the
map is an equivalence. This includes the case of quotient base rings.
-/

public noncomputable section

open scoped KaehlerDifferential

namespace TauCeti.KaehlerDeRham

variable (R S A : Type*) [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

/-- Change the base for differential forms, fixing the ring of functions. -/
@[expose] def changeBase : ExteriorAlgebra A Ω[A⁄R] →ₐ[A] ExteriorAlgebra A Ω[A⁄S] :=
  ExteriorAlgebra.map (KaehlerDifferential.map R S A A)

theorem changeBase_algebraMap (a : A) :
    changeBase R S A (algebraMap A (ExteriorAlgebra A Ω[A⁄R]) a) =
      algebraMap A (ExteriorAlgebra A Ω[A⁄S]) a :=
  (changeBase R S A).commutes a

@[simp] theorem changeBase_ι (ω : Ω[A⁄R]) :
    changeBase R S A (ExteriorAlgebra.ι A ω) =
      ExteriorAlgebra.ι A (KaehlerDifferential.map R S A A ω) :=
  ExteriorAlgebra.map_apply_ι _ _

theorem changeBase_ι_D (a : A) :
    changeBase R S A (ExteriorAlgebra.ι A (KaehlerDifferential.D R A a)) =
      ExteriorAlgebra.ι A (KaehlerDifferential.D S A a) := by
  simp

theorem changeBase_mem {i : ℤ} {ω : ExteriorAlgebra A Ω[A⁄R]}
    (hω : ω ∈ ExteriorAlgebra.integerGrading A Ω[A⁄R] i) :
    changeBase R S A ω ∈ ExteriorAlgebra.integerGrading A Ω[A⁄S] i :=
  ExteriorAlgebra.map_mem_integerGrading (KaehlerDifferential.map R S A A) hω

theorem changeBase_involute (ω : ExteriorAlgebra A Ω[A⁄R]) :
    changeBase R S A (CliffordAlgebra.involute (Q := (0 : QuadraticForm A Ω[A⁄R])) ω) =
      CliffordAlgebra.involute (Q := (0 : QuadraticForm A Ω[A⁄S])) (changeBase R S A ω) := by
  induction ω using inductionOn with
  | algebraMap a => simp
  | ι_D a => simp
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy, map_mul, map_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem changeBase_extDeriv (ω : ExteriorAlgebra A Ω[A⁄R]) :
    changeBase R S A (extDeriv R A ω) = extDeriv S A (changeBase R S A ω) := by
  induction ω using inductionOn with
  | algebraMap a => rw [extDeriv_algebraMap, changeBase_ι_D, changeBase_algebraMap,
      extDeriv_algebraMap]
  | ι_D a => rw [extDeriv_ι_D, map_zero, changeBase_ι_D, extDeriv_ι_D]
  | mul x y hx hy =>
    rw [extDeriv_mul, map_add, map_mul, map_mul, hx, hy, changeBase_involute,
      map_mul, extDeriv_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
/-- Compatibility with maps of algebras over the larger base. -/
theorem changeBase_naturality {B : Type*} [CommRing B] [Algebra R B] [Algebra S B]
    [IsScalarTower R S B] (f : A →ₐ[S] B) (ω : ExteriorAlgebra A Ω[A⁄R]) :
    changeBase R S B (map (f.restrictScalars R) ω) = map f (changeBase R S A ω) := by
  induction ω using inductionOn with
  | algebraMap a => rw [map_algebraMap, changeBase_algebraMap, changeBase_algebraMap,
      map_algebraMap, AlgHom.coe_restrictScalars']
  | ι_D a =>
    rw [← extDeriv_algebraMap, ← DGAlgHom.map_d, changeBase_extDeriv, changeBase_extDeriv,
      ← DGAlgHom.map_d, map_algebraMap, changeBase_algebraMap, changeBase_algebraMap,
      map_algebraMap]
    rfl
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy, map_mul, map_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

variable [Algebra.FormallyUnramified R S]

/-- Changing a formally unramified base is invertible in all degrees. -/
@[expose] def equivOfFormallyUnramifiedBase :
    ExteriorAlgebra A Ω[A⁄R] ≃ₐ[A] ExteriorAlgebra A Ω[A⁄S] :=
  let e := KaehlerDifferential.equivOfFormallyUnramifiedBase R S A
  AlgEquiv.ofAlgHom (changeBase R S A) (ExteriorAlgebra.map e.symm.toLinearMap)
    (AlgHom.ext (ExteriorAlgebra.leftInverse_map_iff.mpr fun x ↦ by
      rw [← KaehlerDifferential.equivOfFormallyUnramifiedBase_apply]
      exact e.apply_symm_apply x))
    (AlgHom.ext (ExteriorAlgebra.leftInverse_map_iff.mpr fun x ↦ by
      rw [← KaehlerDifferential.equivOfFormallyUnramifiedBase_apply]
      exact e.symm_apply_apply x))

@[simp] theorem equivOfFormallyUnramifiedBase_apply (ω : ExteriorAlgebra A Ω[A⁄R]) :
    equivOfFormallyUnramifiedBase R S A ω = changeBase R S A ω := rfl

theorem changeBase_bijective : Function.Bijective (changeBase R S A) :=
  (equivOfFormallyUnramifiedBase R S A).bijective

theorem changeBase_mem_iff {i : ℤ} {ω : ExteriorAlgebra A Ω[A⁄R]} :
    changeBase R S A ω ∈ ExteriorAlgebra.integerGrading A Ω[A⁄S] i ↔
      ω ∈ ExteriorAlgebra.integerGrading A Ω[A⁄R] i := by
  refine ⟨fun h ↦ ?_, changeBase_mem R S A⟩
  have he := ExteriorAlgebra.map_mem_integerGrading
    (KaehlerDifferential.equivOfFormallyUnramifiedBase R S A).symm.toLinearMap h
  let e := equivOfFormallyUnramifiedBase R S A
  change e.symm (e ω) ∈ ExteriorAlgebra.integerGrading A Ω[A⁄R] i at he
  rwa [e.symm_apply_apply] at he

theorem equivOfFormallyUnramifiedBase_symm_extDeriv (ω : ExteriorAlgebra A Ω[A⁄S]) :
    (equivOfFormallyUnramifiedBase R S A).symm (extDeriv S A ω) =
      extDeriv R A ((equivOfFormallyUnramifiedBase R S A).symm ω) := by
  let e := equivOfFormallyUnramifiedBase R S A
  apply e.injective
  rw [e.apply_symm_apply]
  exact (changeBase_extDeriv R S A (e.symm ω) |>.trans
    (congrArg (extDeriv S A) (e.apply_symm_apply ω))).symm

end TauCeti.KaehlerDeRham
