/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.TensorPow.MonoidalFunctor
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Mul

/-!
# Lax monoidal functors and tensor powers

A lax monoidal functor `F : C ⥤ D` has comparison morphisms
`F.tensorPowComparison X n : (F X)^{⊗n} ⟶ F (X^{⊗n})` for the tensor powers `TauCeti.tensorPow`,
built from its unit and tensor maps. They are natural in `X`, compatible with composition of
functors and with monoidal natural transformations, and compatible with the isomorphisms
`X^{⊗m} ⊗ X^{⊗n} ≅ X^{⊗(n + m)}` and `(X^{⊗m})^{⊗n} ≅ X^{⊗(m * n)}`.

If `F` is strong monoidal the comparison is the inverse of `F.mapTensorPowIso X n`. It is also an
isomorphism if the unit map and the tensor maps `F X ⊗ F (X^{⊗n}) ⟶ F (X ⊗ X^{⊗n})` are, as for the
sections of quasi-coherent sheaves over an affine scheme.

## Main declarations

* `CategoryTheory.Functor.tensorPowComparison`: the comparison `(F X)^{⊗n} ⟶ F (X^{⊗n})`.
* `CategoryTheory.Functor.tensorPowComparison_naturality`,
  `CategoryTheory.Functor.tensorPowComparison_comp`,
  `CategoryTheory.NatTrans.tensorPowComparison_comp_app`: naturality in the object, composite
  functors, and monoidal natural transformations.
* `CategoryTheory.Functor.tensorPowAddIso_hom_comp_tensorPowComparison`,
  `CategoryTheory.Functor.tensorPowMulIso_hom_comp_tensorPowComparison`: sums and products of
  exponents.
* `CategoryTheory.Functor.mapTensorPowIso_inv_eq_tensorPowComparison`: the strong monoidal case.
* `CategoryTheory.Functor.isIso_tensorPowComparison`: a criterion for the comparison to be an
  isomorphism.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open Functor.LaxMonoidal

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]

namespace Functor

section LaxMonoidal

variable (F : C ⥤ D) [F.LaxMonoidal]

/-- The comparison `(F X)^{⊗n} ⟶ F (X^{⊗n})` of a lax monoidal functor: the unit map for `n = 0`,
and `F X ⊗ (F X)^{⊗n} ⟶ F X ⊗ F (X^{⊗n}) ⟶ F (X ⊗ X^{⊗n})` for `n + 1`. -/
def tensorPowComparison (X : C) : (n : ℕ) → tensorPow (F.obj X) n ⟶ F.obj (tensorPow X n)
  | 0 => ε F
  | n + 1 => F.obj X ◁ tensorPowComparison X n ≫ μ F X (tensorPow X n)

/-- The comparison for the zeroth tensor power is the unit map. -/
@[simp]
theorem tensorPowComparison_zero (X : C) : F.tensorPowComparison X 0 = ε F :=
  (rfl)

/-- The comparison for `X^{⊗(n + 1)} = X ⊗ X^{⊗n}` is the comparison for `X^{⊗n}` on the right
factor followed by the tensor map. -/
theorem tensorPowComparison_succ (X : C) (n : ℕ) :
    F.tensorPowComparison X (n + 1) =
      F.obj X ◁ F.tensorPowComparison X n ≫ μ F X (tensorPow X n) :=
  (rfl)

/-- The comparison is natural in the object. -/
@[reassoc]
theorem tensorPowComparison_naturality {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    tensorPowMap (F.map f) n ≫ F.tensorPowComparison Y n =
      F.tensorPowComparison X n ≫ F.map (tensorPowMap f n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [tensorPowComparison_succ, tensorPowMap_succ, ← μ_natural, ← id_tensorHom, ih]

/-- The comparison for a composite is the comparison for the second functor followed by the image
of the comparison for the first. -/
theorem tensorPowComparison_comp (G : D ⥤ E) [G.LaxMonoidal] (X : C) (n : ℕ) :
    (F ⋙ G).tensorPowComparison X n =
      G.tensorPowComparison (F.obj X) n ≫ G.map (F.tensorPowComparison X n) := by
  induction n with
  | zero => simp
  | succ n ih => simp [tensorPowComparison_succ, ih, μ_natural_right_assoc]

/-- The comparison commutes with transport along an equality of exponents. -/
@[reassoc]
theorem eqToHom_comp_tensorPowComparison (X : C) {m n : ℕ} (h : m = n) :
    eqToHom (congrArg (tensorPow (F.obj X)) h) ≫ F.tensorPowComparison X n =
      F.tensorPowComparison X m ≫ F.map (eqToHom (congrArg (tensorPow X) h)) := by
  subst h
  simp

/-- **Sums of exponents.** The comparison is compatible with
`X^{⊗m} ⊗ X^{⊗n} ≅ X^{⊗(n + m)}`. -/
@[reassoc]
theorem tensorPowAddIso_hom_comp_tensorPowComparison (X : C) (m n : ℕ) :
    (tensorPowAddIso (F.obj X) m n).hom ≫ F.tensorPowComparison X (n + m) =
      (F.tensorPowComparison X m ⊗ₘ F.tensorPowComparison X n) ≫
        μ F (tensorPow X m) (tensorPow X n) ≫ F.map (tensorPowAddIso X m n).hom := by
  induction m with
  | zero =>
    simp [tensorHom_def']
  | succ m ih =>
    calc
      _ = (α_ _ _ _).hom ≫ F.obj X ◁ ((tensorPowAddIso (F.obj X) m n).hom ≫
            F.tensorPowComparison X (n + m)) ≫ μ F X (tensorPow X (n + m)) := by
        rw [tensorPowAddIso_succ_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          Category.assoc]
        -- `n + (m + 1)` is `n + m + 1` by definition.
        rfl
      _ = (F.obj X ◁ F.tensorPowComparison X m ⊗ₘ F.tensorPowComparison X n) ≫
            μ F X (tensorPow X m) ▷ F.obj (tensorPow X n) ≫ μ F (X ⊗ tensorPow X m) _ ≫
              F.map (α_ _ _ _).hom ≫ F.map (X ◁ (tensorPowAddIso X m n).hom) := by
        rw [ih, associativity_assoc, ← μ_natural_right]
        simp [← id_tensorHom]
      _ = _ := by
        rw [tensorPowAddIso_succ_hom, tensorPowComparison_succ, F.map_comp,
          tensorHom_comp_whiskerRight_assoc]

/-- **Products of exponents.** The comparison is compatible with
`(X^{⊗m})^{⊗n} ≅ X^{⊗(m * n)}`. -/
@[reassoc]
theorem tensorPowMulIso_hom_comp_tensorPowComparison (X : C) (m n : ℕ) :
    (tensorPowMulIso (F.obj X) m n).hom ≫ F.tensorPowComparison X (m * n) =
      tensorPowMap (F.tensorPowComparison X m) n ≫ F.tensorPowComparison (tensorPow X m) n ≫
        F.map (tensorPowMulIso X m n).hom := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tensorPowMulIso_succ_hom, tensorPowMulIso_succ_hom, tensorPowMap_succ,
      tensorPowComparison_succ, Category.assoc, Category.assoc,
      eqToHom_comp_tensorPowComparison F X (Nat.mul_succ m n).symm]
    -- `m * n + m` is the exponent of the block decomposition of `X^{⊗m} ⊗ X^{⊗(m * n)}`.
    rw [tensorPowAddIso_hom_comp_tensorPowComparison_assoc F X m (m * n)]
    simp only [← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc, Functor.map_comp,
      ← μ_natural_assoc, Functor.map_id, ih, Category.id_comp, Category.comp_id]

/-- The comparison is an isomorphism if the unit map and the tensor maps with a factor `X` are. -/
theorem isIso_tensorPowComparison (X : C) [IsIso (ε F)] [∀ n, IsIso (μ F X (tensorPow X n))]
    (n : ℕ) : IsIso (F.tensorPowComparison X n) := by
  induction n with
  | zero =>
    rw [tensorPowComparison_zero]
    infer_instance
  | succ n ih =>
    rw [tensorPowComparison_succ]
    infer_instance

end LaxMonoidal

/-- For a strong monoidal functor the comparison is the inverse of `F.mapTensorPowIso X n`. -/
theorem mapTensorPowIso_inv_eq_tensorPowComparison (F : C ⥤ D) [F.Monoidal] (X : C) (n : ℕ) :
    (F.mapTensorPowIso X n).inv = F.tensorPowComparison X n := by
  induction n with
  | zero => simp
  | succ n ih => rw [mapTensorPowIso_succ_inv, tensorPowComparison_succ, ih]

end Functor

/-- A monoidal natural transformation `τ : F ⟶ G` commutes with the comparisons
`(F X)^{⊗n} ⟶ F (X^{⊗n})` and `(G X)^{⊗n} ⟶ G (X^{⊗n})`. -/
@[reassoc]
theorem NatTrans.tensorPowComparison_comp_app {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal]
    (τ : F ⟶ G) [τ.IsMonoidal] (X : C) (n : ℕ) :
    F.tensorPowComparison X n ≫ τ.app (tensorPow X n) =
      tensorPowMap (τ.app X) n ≫ G.tensorPowComparison X n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [Functor.tensorPowComparison_succ, tensorPowMap_succ, IsMonoidal.tensor, ← id_tensorHom,
      ih]

end CategoryTheory
