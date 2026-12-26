/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Basic
public import TauCeti.Algebra.Module.Torsion.LocalizationAway
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension

/-!
# Vanishing of the top `Tor` against modules on which an element is regular

Let `r` be an element of a commutative ring `R` acting injectively on a module `N`, and let `M` be
an `R`-module of projective dimension at most `d + 1` on which multiplication by `r` factors
through a projective module. Then `Tor_{d+1}(M, N) = 0`. Indeed `r` kills `Tor_{d+1}(M, N)`, and
this module embeds into `P ⊗ N` for a projective module `P`, on which `r` acts injectively.

The hypothesis on `r` holds when `r` kills `M`, and also when `M` is finitely presented, becomes
projective after inverting an element `π`, and `r` is a large power of `π`.

## Main results

* `ModuleCat.isZero_Tor_succ_of_comp_eq_smul_id`: the vanishing above.
* `ModuleCat.isZero_Tor_succ_of_projective_away`: the case of a finitely presented module that
  becomes projective after inverting `π`.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*,
  Publ. Math. IHÉS 128 (2018), Lemma 4.9 (iii), where the case `M` finitely presented over
  `A_inf` with `M[1/p]` finite free and `N = W(k)` is treated.
-/

public section

universe u

open CategoryTheory Limits LinearMap
open scoped TensorProduct

namespace ModuleCat

variable {R : Type u} [CommRing R] {r : R}

/-- Let `g : Q → M` be a surjection from a projective module. If multiplication by `r` on `M`
factors through a projective module, then multiplication by `r` on `ker g` factors through the
inclusion `ker g → Q`. -/
private theorem exists_comp_subtype_ker_eq_smul_id {M P Q : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] [Module.Projective R P] [AddCommGroup Q] [Module R Q]
    {f : P →ₗ[R] M} {σ : M →ₗ[R] P} (hσ : f ∘ₗ σ = r • LinearMap.id) {g : Q →ₗ[R] M}
    (hg : Function.Surjective g) :
    ∃ j : Q →ₗ[R] ker g, j ∘ₗ (ker g).subtype = r • LinearMap.id := by
  obtain ⟨h, hh⟩ := Module.projective_lifting_property g f hg
  have hgh (y : M) : g (h (σ y)) = r • y := (congr($hh (σ y))).trans congr($hσ y)
  refine ⟨(r • LinearMap.id - h ∘ₗ σ ∘ₗ g).codRestrict (ker g) fun y ↦ by simp [hgh], ?_⟩
  ext ⟨y, hy⟩
  simp [mem_ker.mp hy]

/-- **Vanishing of the top `Tor`.** Suppose that `M` has projective dimension at most `d + 1`, that
multiplication by `r` on `M` factors as `M → P → M` for a projective module `P`, and that `r` acts
injectively on `N`. Then `Tor_{d+1}(M, N) = 0`. -/
theorem isZero_Tor_succ_of_comp_eq_smul_id {M P : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] [Module.Projective R P] {f : P →ₗ[R] M} {σ : M →ₗ[R] P}
    (hσ : f ∘ₗ σ = r • LinearMap.id) (N : ModuleCat.{u} R) (hN : IsSMulRegular N r) {d : ℕ}
    (hM : HasProjectiveDimensionLE (of R M) (d + 1)) :
    IsZero (((Tor (ModuleCat.{u} R) (d + 1)).obj (of R M)).obj N) := by
  induction d generalizing M P with
  | zero =>
    let g := Finsupp.linearCombination R (_root_.id : M → M)
    have hg : Function.Surjective g := Finsupp.linearCombination_id_surjective R M
    obtain ⟨j, hj⟩ := exists_comp_subtype_ker_eq_smul_id hσ hg
    have : Projective (of R (ker g)) := (projective_iff_hasProjectiveDimensionLE_zero _).mpr
      ((hasProjectiveDimensionLE_succ_iff_ker hg 0).mp hM)
    have : Module.Projective R (ker g) := projective_of_module_projective (of R (ker g))
    refine (shortExact_shortComplexKer hg).isZero_Tor_one_X₃ N
      (isZero_Tor_succ_of_flat (of R (M →₀ R)) N 0) ?_
    -- `ker g ⊗ N → Q ⊗ N` followed by `j ⊗ N` is multiplication by `r`, which is injective.
    refine .of_comp (f := j.rTensor N) fun x y hxy ↦ hN.lTensor (ker g) ?_
    have h (z : ker g ⊗[R] N) : j.rTensor N ((ker g).subtype.rTensor N z) = r • z := by
      rw [← LinearMap.comp_apply, ← rTensor_comp, hj, rTensor_smul, rTensor_id,
        LinearMap.smul_apply, LinearMap.id_apply]
    exact (h x).symm.trans (hxy.trans (h y))
  | succ d ih =>
    let g := Finsupp.linearCombination R (_root_.id : M → M)
    have hg : Function.Surjective g := Finsupp.linearCombination_id_surjective R M
    obtain ⟨j, hj⟩ := exists_comp_subtype_ker_eq_smul_id hσ hg
    exact (shortExact_shortComplexKer hg).isZero_Tor_succ_X₃ N
      (isZero_Tor_succ_of_flat (of R (M →₀ R)) N (d + 1))
      (ih hj ((hasProjectiveDimensionLE_succ_iff_ker hg (d + 1)).mp hM))

/-- **Vanishing of the top `Tor` for modules that are projective after inverting `π`.** Let `M` be
finitely presented of projective dimension at most `d + 1`, with `M[1/π]` projective over `R[1/π]`,
and let `π` act injectively on `N`. Then `Tor_{d+1}(M, N) = 0`. -/
theorem isZero_Tor_succ_of_projective_away {π : R} {M : Type u} [AddCommGroup M] [Module R M]
    [Module.FinitePresentation R M] (Rₚ : Type*) {Mₚ : Type*} [CommRing Rₚ] [Algebra R Rₚ]
    [IsLocalization.Away π Rₚ] [AddCommGroup Mₚ] [Module R Mₚ] [Module Rₚ Mₚ]
    [IsScalarTower R Rₚ Mₚ] (g : M →ₗ[R] Mₚ) [IsLocalizedModule (.powers π) g]
    [Module.Projective Rₚ Mₚ] (N : ModuleCat.{u} R) (hN : IsSMulRegular N π) {d : ℕ}
    (hM : HasProjectiveDimensionLE (of R M) (d + 1)) :
    IsZero (((Tor (ModuleCat.{u} R) (d + 1)).obj (of R M)).obj N) := by
  obtain ⟨_, f, hf⟩ := Module.Finite.exists_fin' R M
  obtain ⟨n, σ, hσ⟩ := Module.FinitePresentation.exists_comp_eq_pow_smul_id (π := π) Rₚ g hf
  exact isZero_Tor_succ_of_comp_eq_smul_id hσ N (hN.pow n) hM

end ModuleCat
