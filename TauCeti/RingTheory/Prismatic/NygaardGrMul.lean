/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Basic
public import TauCeti.RingTheory.Prismatic.NygaardTransition

-- Identify the module quotient with the additive quotient of the bundled filtration.
import all TauCeti.RingTheory.Prismatic.Nygaard

/-!
# Products and transitions on Nygaard graded modules

We use the homogeneous multiplication of the associated graded ring and
record its bilinearity for the module quotients. For principal ideals
with regular generator, the graded divided Frobenius carries this map
to multiplication in the reduction. Raising degrees by a preimage of
the generator is compatible with products.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

open Ideal

variable {B : Type*} [CommRing B] {φ : B →+* B} {J : Ideal B}
  {i j k l : ℕ}

local notation "F" => filtration φ J

/-- The Nygaard module quotient and the homogeneous additive piece have
the same representatives and relations. -/
def grAddEquiv (φ : B →+* B) (J : Ideal B) (i : ℕ) :
    gr φ J i ≃+ (filtration φ J).GradedPiece i :=
  AddEquiv.refl _

@[simp]
theorem grAddEquiv_mk (x : fil φ J i) :
    grAddEquiv φ J i (Submodule.Quotient.mk x) =
      ((⟨x.val, by rw [filtration_ideal]; exact x.property⟩ : (F).ideal i) :
        (F).GradedPiece i) := by
  rfl

private def addMul (i j : ℕ) : gr φ J i →+ gr φ J j →+ gr φ J (i + j) :=
  (F).gradedMul i j

private theorem addMul_mk (x : fil φ J i) (y : fil φ J j) :
    addMul i j (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (⟨x * y, mul_mem_fil x.property y.property⟩ : fil φ J (i + j)) := by
  exact AlgFiltration.gradedMul_mk_mk («F» := filtration φ J) x y

/-- Homogeneous multiplication on the Nygaard modules. -/
def grMul (i j : ℕ) : gr φ J i →ₗ[B] gr φ J j →ₗ[B] gr φ J (i + j) where
  toFun x :=
    { toFun := addMul i j x
      map_add' := map_add _
      map_smul' := by
        intro a y
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        rw [← Submodule.Quotient.mk_smul, addMul_mk, addMul_mk,
          RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (mul_left_comm _ _ _)) }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    exact DFunLike.congr_fun (map_add (addMul i j) x y) z
  map_smul' a x := by
    apply LinearMap.ext
    intro y
    change addMul i j (a • x) y = a • addMul i j x y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← Submodule.Quotient.mk_smul, addMul_mk, addMul_mk, ← Submodule.Quotient.mk_smul]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (mul_assoc _ _ _))

theorem grMul_mk (x : fil φ J i) (y : fil φ J j) :
    grMul i j (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (⟨x * y, mul_mem_fil x.property y.property⟩ : fil φ J (i + j)) := by
  exact addMul_mk x y

theorem grAddEquiv_grMul (x : gr φ J i) (y : gr φ J j) :
    grAddEquiv φ J (i + j) (grMul i j x y) =
      (F).gradedMul i j (grAddEquiv φ J i x) (grAddEquiv φ J j y) := by rfl

variable {d e : B} (hd : IsRegular d) (he : φ e = d)
local notation "G" => gr φ (span {(d : B)})

/-- Graded divided Frobenius intertwines the homogeneous product with
ordinary multiplication in the reduction. -/
theorem grDividedFrobenius_grMul (x : G i) (y : G j) :
    grDividedFrobenius φ hd (i + j) (grMul i j x y) =
      grDividedFrobenius φ hd i x * grDividedFrobenius φ hd j y := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [grMul_mk, grDividedFrobenius_mk, grDividedFrobenius_mk,
    grDividedFrobenius_mk, dividedFrobenius_mul hd hx hy]
  rfl

include hd in
/-- Simultaneous transitions of the two factors raise the total degree
by the sum of the two shifts. -/
theorem grMul_grTransition (hi : i ≤ k) (hj : j ≤ l) (x : G i) (y : G j) :
    grMul k l (grTransition he hi x) (grTransition he hj y) =
      grTransition he (Nat.add_le_add hi hj) (grMul i j x y) := by
  apply grDividedFrobenius_injective φ hd
  simp only [grDividedFrobenius_grMul, grDividedFrobenius_grTransition]

/-- The class of the j-th power of the chosen Frobenius preimage. -/
def grShift (j : ℕ) : G j :=
  Submodule.Quotient.mk (⟨e ^ j, by
    rw [mem_fil_span_singleton_iff, map_pow, he]⟩ : fil φ (span {d}) j)

/-- A transition is multiplication on the right by the corresponding class.
This does not require regularity of the generator. -/
theorem grMul_grShift (x : G i) (j : ℕ) :
    grMul i j x (grShift he j) = grTransition he (Nat.le_add_right i j) x := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [grShift, grMul_mk, grTransition_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  rw [filTransition_apply, Nat.add_sub_cancel_left]
  exact mul_comm _ _

theorem grMul_grShift_grShift (i j : ℕ) :
    grMul i j (grShift he i) (grShift he j) = grShift he (i + j) := by
  rw [grShift, grShift, grShift, grMul_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (pow_add e i j).symm)

@[simp]
theorem grDividedFrobenius_grShift (j : ℕ) :
    grDividedFrobenius φ hd j (grShift he j) = 1 := by
  rw [grShift, grDividedFrobenius_mk]
  have h (hmem : e ^ j ∈ fil φ (span {d}) j) :
      dividedFrobenius φ hd j ⟨e ^ j, hmem⟩ = 1 := by
    rw [dividedFrobenius_eq_iff, map_pow, he, mul_one]
  rw [h]
  exact map_one (Ideal.Quotient.mk _)

end TauCeti.Prismatic.Nygaard
