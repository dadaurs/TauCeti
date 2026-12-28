/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DoldKan.DoldPuppe.DecalageConnectivity
public import TauCeti.LinearAlgebra.ExteriorPower.Square
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# The mixed term in the shifted exterior square

The mixed chains `σ₁(x) ∧ σ₀(y)` give a copy of the tensor square in the normalized
chains in degree two. The differential on this summand is minus the wedge projection.
For the strict shifted model the mixed summand exhausts degree two.
-/

public noncomputable section

universe u

open CategoryTheory Limits SimplicialObject HomologicalComplex exteriorPower
open scoped Simplicial DoldKan TensorProduct

namespace AlgebraicTopology.DoldKan.SingleOne

variable {R : Type u} [CommRing R] (X : SimplicialObject (ModuleCat.{u} R))

abbrev squareModel : SimplicialObject (ModuleCat.{u} R) :=
  X ⋙ ModuleCat.exteriorPower.functor R 2

/-- The ordered mixed wedge from the tensor square of the one-simplices. -/
def mixed :
    (X _⦋1⦌ ⊗[R] X _⦋1⦌) →ₗ[R] ⋀[R]^2 (X _⦋2⦌) :=
  wedgeTwo ∘ₗ TensorProduct.map (X.σ (1 : Fin 2)).hom (X.σ (0 : Fin 2)).hom

lemma mixed_tmul (x y : X _⦋1⦌) :
    mixed X (x ⊗ₜ[R] y) = ιMulti R 2 ![X.σ (1 : Fin 2) x, X.σ 0 y] := by
  rw [mixed, LinearMap.comp_apply, TensorProduct.map_tmul, wedgeTwo_tmul]

/-- The component of an ordered wedge detected by the two outer face maps. -/
def mixedProjection :
    (⋀[R]^2 (X _⦋2⦌)) →ₗ[R] (X _⦋1⦌ ⊗[R] X _⦋1⦌) :=
  TensorProduct.map (X.δ (2 : Fin 3)).hom (X.δ (0 : Fin 3)).hom ∘ₗ antisymmetrizeTwo

lemma mixedProjection_apply (x y : X _⦋2⦌) :
    mixedProjection X (ιMulti R 2 ![x, y]) =
      X.δ (2 : Fin 3) x ⊗ₜ[R] X.δ 0 y - X.δ 2 y ⊗ₜ[R] X.δ 0 x := by
  rw [mixedProjection, LinearMap.comp_apply, antisymmetrizeTwo_ιMulti, map_sub,
    TensorProduct.map_tmul, TensorProduct.map_tmul]

variable {X} (hX : IsZero (X _⦋0⦌))
include hX

theorem mixedProjection_mixed (t : X _⦋1⦌ ⊗[R] X _⦋1⦌) :
    mixedProjection X (mixed X t) = t := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul x y =>
    have h₂ : X.δ (2 : Fin 3) (X.σ 1 x) = x :=
      ConcreteCategory.congr_hom (X.δ_comp_σ_succ (i := (1 : Fin 2))) x
    have h₀ : X.δ (0 : Fin 3) (X.σ 0 y) = y :=
      ConcreteCategory.congr_hom (X.δ_comp_σ_self (i := (0 : Fin 2))) y
    rw [mixed_tmul, mixedProjection_apply, h₂, h₀, δ_two_σ_zero hX,
      TensorProduct.zero_tmul, sub_zero]

theorem mixedProjection_degenerate :
    (squareModel X).degenerateChains 2 ≤ LinearMap.ker (mixedProjection X) := by
  erw [(squareModel X).degenerateChains_succ 1, iSup_le_iff]
  intro i
  apply LinearMap.range_le_ker_iff.mpr
  change mixedProjection X ∘ₗ exteriorPower.map 2 (X.σ i).hom = 0
  apply linearMap_ext_ιMulti_two
  intro x y
  rw [LinearMap.comp_apply, map_apply_ιMulti_two, mixedProjection_apply, LinearMap.zero_apply]
  change X.δ (2 : Fin 3) (X.σ i x) ⊗ₜ[R] X.δ 0 (X.σ i y) -
      X.δ 2 (X.σ i y) ⊗ₜ[R] X.δ 0 (X.σ i x) = 0
  fin_cases i
  · simp [δ_two_σ_zero hX]
  · simp [δ_zero_σ_one hX]

theorem mixed_d (t : X _⦋1⦌ ⊗[R] X _⦋1⦌) :
    K[X ⋙ ModuleCat.exteriorPower.functor R 2].d 2 1 (mixed X t) = -wedgeTwo t := by
  let d : (⋀[R]^2 (X _⦋2⦌)) →ₗ[R] (⋀[R]^2 (X _⦋1⦌)) := (K[squareModel X].d 2 1).hom
  change d (mixed X t) = _
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, neg_add]
  | tmul x y =>
    rw [mixed_tmul, wedgeTwo_tmul]
    have ha : Function.Surjective (![1, 0] : Fin 2 → Fin 2) := by
      intro i
      fin_cases i
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    have e : (fun i ↦ X.σ ((![1, 0] : Fin 2 → Fin 2) i) (![x, y] i)) =
        ![X.σ (1 : Fin 2) x, X.σ 0 y] := by
      funext i
      fin_cases i <;> rfl
    rw [← e]
    exact exterior_d_two_mixed hX ![x, y] _ ha

omit hX

variable (X)

/-- The mixed wedge in the normalized quotient. -/
def normalizedMixed :
    (X _⦋1⦌ ⊗[R] X _⦋1⦌) →ₗ[R] (squareModel X).normalizedQuotientComplex.X 2 :=
  ((squareModel X).normalizedQuotientComplexπ.f 2).hom ∘ₗ mixed X

variable {X}

include hX in
theorem normalizedMixed_injective : Function.Injective (normalizedMixed X) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hx' := ((squareModel X).normalizedQuotientComplexπ_f_eq_zero_iff (mixed X x)).mp hx
  exact (mixedProjection_mixed hX x).symm.trans (mixedProjection_degenerate hX hx')

private lemma normalizedMixed_range (i j : Fin 2) (x y : X _⦋1⦌) :
    (squareModel X).normalizedQuotientComplexπ.f 2
      (ιMulti R 2 ![X.σ i x, X.σ j y]) ∈ LinearMap.range (normalizedMixed X) := by
  by_cases h : i = j
  · subst j
    have hdeg := (squareModel X).σ_mem_degenerateChains i (ιMulti R 2 ![x, y])
    change exteriorPower.map 2 (X.σ i).hom (ιMulti R 2 ![x, y]) ∈
      (squareModel X).degenerateChains 2 at hdeg
    rw [map_apply_ιMulti_two] at hdeg
    exact ⟨0, (map_zero _).trans
      (((squareModel X).normalizedQuotientComplexπ_f_eq_zero_iff _).mpr hdeg).symm⟩
  let p : (⋀[R]^2 (X _⦋2⦌)) →ₗ[R] (squareModel X).normalizedQuotientComplex.X 2 :=
    ((squareModel X).normalizedQuotientComplexπ.f 2).hom
  change p _ ∈ _
  rcases (show (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨x ⊗ₜ[R] y, congrArg p (mixed_tmul X x y)⟩
  · refine ⟨-(y ⊗ₜ[R] x), ?_⟩
    change p (mixed X (-(y ⊗ₜ[R] x))) = _
    rw [map_neg, mixed_tmul, ← ιMulti_two_swap]

variable (M : ModuleCat.{u} R)

theorem normalizedMixed_surjective : Function.Surjective (normalizedMixed (model M)) := by
  intro z
  obtain ⟨x, rfl⟩ := (squareModel (model M)).normalizedQuotientComplexπ_f_surjective 2 z
  let X := model M
  let p : (⋀[R]^2 (X _⦋2⦌)) →ₗ[R] (squareModel X).normalizedQuotientComplex.X 2 :=
    ((squareModel X).normalizedQuotientComplexπ.f 2).hom
  have hs : (⊤ : Submodule R (⋀[R]^2 (X _⦋2⦌))) ≤
      (LinearMap.range (normalizedMixed X)).comap p := by
    rw [← ιMulti_span_of_span R 2 _ (span_ι M 2)]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    have h (l : Fin 2) : ∃ (j : Fin 2) (y : X _⦋1⦌), X.σ j y = a l := by
      obtain ⟨i, y, hy⟩ := ha ⟨l, rfl⟩
      obtain ⟨f, hf⟩ := ι_factor M (show i ≠ i.rev by fin_cases i <;> decide)
      exact ⟨i.rev, f y, (ConcreteCategory.congr_hom hf y).trans hy⟩
    obtain ⟨i, x, hx⟩ := h 0
    obtain ⟨j, y, hy⟩ := h 1
    have e : a = ![X.σ i x, X.σ j y] := by
      funext l
      fin_cases l
      · exact hx.symm
      · exact hy.symm
    rw [e]
    exact normalizedMixed_range i j x y
  exact hs (Submodule.mem_top (x := x))

/-- Degree two of the normalized exterior square of `Γ₀(M[1])` is the tensor
square of its one-simplices. -/
def normalizedMixedEquiv :
    ((model M) _⦋1⦌ ⊗[R] (model M) _⦋1⦌) ≃ₗ[R]
      (exterior M 2).normalizedQuotientComplex.X 2 :=
  LinearEquiv.ofBijective (normalizedMixed (model M))
    ⟨normalizedMixed_injective (isZero_model_zero M), normalizedMixed_surjective M⟩

end AlgebraicTopology.DoldKan.SingleOne
