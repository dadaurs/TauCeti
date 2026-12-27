/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.DirectSum
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Basic

/-!
# Maps between differential graded algebras on direct sums

A unital multiplicative cochain map acts on total algebras by the
direct sum of its components. Its bijectivity can be tested degreewise.
-/

public noncomputable section

open scoped DirectSum

namespace DirectSum

variable {R : Type*} [CommRing R] {M N : ℕ → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)]
  [∀ i, Module R (M i)] [∀ i, Module R (N i)]
  (f : ∀ i, M i →ₗ[R] N i)
  {d : ∀ i, M i →ₗ[R] M (i + 1)} {e : ∀ i, N i →ₗ[R] N (i + 1)}

theorem shiftLinearMap_lmap
    (hd : ∀ i (x : M i), e i (f i x) = f (i + 1) (d i x)) (x : ⨁ i, M i) :
    shiftLinearMap 1 e (lmap f x) = lmap f (shiftLinearMap 1 d x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i a => rw [lmap_of, shiftLinearMap_of, shiftLinearMap_of, lmap_of, hd]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

theorem lmap_mem_integerGrading {p : ℤ} {x : ⨁ i, M i} (hx : x ∈ integerGrading R M p) :
    lmap f x ∈ integerGrading R N p := by
  by_cases h : x = 0
  · rw [h, map_zero]
    exact zero_mem _
  obtain ⟨i, a, rfl, rfl⟩ := exists_of_mem_integerGrading _ _ hx h
  rw [lmap_of]
  exact of_mem_integerGrading _ _ _ _

variable [GRing M] [GRing N]
  (hm : ∀ i j (x : M i) (y : M j),
    f (i + j) (GradedMonoid.GMul.mul x y) = GradedMonoid.GMul.mul (f i x) (f j y))

include hm in
theorem lmap_mul_of_graded (x y : ⨁ i, M i) :
    lmap f (x * y) = lmap f x * lmap f y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add, add_mul]
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add b c hb hc => rw [mul_add, map_add, hb, hc, map_add, mul_add]
    | of j b => rw [of_mul_of, lmap_of, hm, lmap_of, lmap_of, of_mul_of]

variable [GAlgebra R M] [GAlgebra R N]
  (hM : TauCeti.IsDGAlgebra (integerGrading R M) (shiftLinearMap 1 d))
  (hN : TauCeti.IsDGAlgebra (integerGrading R N) (shiftLinearMap 1 e))
  (ho : f 0 (GradedMonoid.GOne.one (A := M)) = GradedMonoid.GOne.one (A := N))
  (hd : ∀ i (x : M i), e i (f i x) = f (i + 1) (d i x))

/-- The direct sum map of differential graded algebras. -/
@[expose] def mapDGAlgHom : TauCeti.DGAlgHom hM hN where
  toGradedAlgHom :=
    { toAlgHom := AlgHom.ofLinearMap (lmap f) (by rw [one_def, lmap_of, ho]; rfl)
        (lmap_mul_of_graded f hm)
      map_mem := fun hx ↦ lmap_mem_integerGrading f hx }
  map_d' := shiftLinearMap_lmap f hd

@[simp] theorem mapDGAlgHom_of (i : ℕ) (x : M i) :
    mapDGAlgHom f hm hM hN ho hd (of M i x) = of N i (f i x) :=
  lmap_of f i x

theorem mapDGAlgHom_bijective_iff :
    Function.Bijective (mapDGAlgHom f hm hM hN ho hd) ↔ ∀ i, Function.Bijective (f i) := by
  change Function.Bijective (lmap f) ↔ _
  simp only [Function.Bijective, lmap_injective, lmap_surjective, forall_and]

end DirectSum
