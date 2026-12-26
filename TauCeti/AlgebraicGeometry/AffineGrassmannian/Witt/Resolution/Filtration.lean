/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.BaseChange
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Basic

/-!
# The filtration given by a Demazure chain

Let `p` be a prime and `μ : Fin n → ℕ`. A point `c` of the Demazure resolution of type `μ` over a
perfect ring `A` with `p = 0` is a chain of lattices `W(A)ⁿ = c 0 ⊇ c 1 ⊇ ⋯`. With `Λ` the last
lattice of `c`, the images of the `c i` form a Demazure filtration of the `W(A)`-module `W(A)ⁿ ⧸ Λ`
(`TauCeti.AffineGrassmannian.chainFiltration`). This file defines it and shows that it commutes with
base change. The lattice `Λ` is a variable, with a proof that it is the last lattice of `c`, so that
chains with the same last lattice give filtrations of the same module.

## Main declarations

* `TauCeti.AffineGrassmannian.demazureResolution_apply_le_standard`: the lattices of a chain are
  contained in the standard lattice.
* `TauCeti.AffineGrassmannian.chainFiltration`: the filtration of `W(A)ⁿ ⧸ Λ` given by a chain.
* `TauCeti.AffineGrassmannian.mk_mem_chainFiltration_N_iff`: its steps.
* `TauCeti.AffineGrassmannian.map_baseChange_chainFiltration_N`: its base change.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 8.4 and Remark 8.5.
-/

public section

open CategoryTheory Finset TensorProduct

universe u

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {μ : Fin n → ℕ} {A B : PerfAlg.{u} p}

local notation "𝕎" => WittVector p

section Filtration

variable (c : (demazureResolution p n μ).obj A) {Λ : WittLattice n A}
  (h : c.val (univ.sup μ) = Λ)

/-- The lattices of a point of the Demazure resolution are contained in the standard lattice. -/
theorem demazureResolution_apply_le_standard (i : ℕ) : c.val i ≤ standard _ _ _ :=
  (c.property.2.antitone (Nat.zero_le i)).trans c.property.1.le

/-- The Demazure filtration of `W(A)ⁿ ⧸ Λ` given by a point `c` of the Demazure resolution with last
lattice `Λ`. -/
noncomputable def chainFiltration : (Ideal.span {(p : 𝕎 A.obj)}).DemazureFiltration μ
    (RelQuotient (standard _ _ _) Λ) :=
  demazureChainEquiv (IsLocalization.Away.algebraMap_isUnit _) μ
    (h ▸ demazureResolution_apply_le_standard c _)
    ⟨c.val, c.property.1, c.property.2, h⟩

/-- The class of `x ∈ W(A)ⁿ` lies in the `i`-th step exactly when `x` lies in the `i`-th lattice. -/
@[simp]
theorem mk_mem_chainFiltration_N_iff (i : ℕ)
    (x : (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)).toSubmodule) :
    (Submodule.Quotient.mk x : RelQuotient (standard _ _ _) Λ) ∈ (chainFiltration c h).N i ↔
      (x : Fin n → _) ∈ c.val i :=
  mk_mem_demazureChainEquiv_N_iff _ _ _ i x

end Filtration

section BaseChange

variable (f : A ⟶ B) {c : (demazureResolution p n μ).obj A} {c' : (demazureResolution p n μ).obj B}
  (hc : (demazureResolution p n μ).map f c = c') {Λ : WittLattice n A} {Λ' : WittLattice n B}
  (h : c.val (univ.sup μ) = Λ) (h' : c'.val (univ.sup μ) = Λ')
  [Algebra (WittVector p A.obj) (WittVector p B.obj)]
  {e : WittVector p B.obj ⊗[WittVector p A.obj] RelQuotient (standard _ _ _) Λ
    ≃ₗ[WittVector p B.obj] RelQuotient (standard _ _ _) Λ'}
  (he : IsRelQuotientBaseChange (WittVector.map f.hom.hom) e)

include hc he in
/-- The steps of the filtration given by the base change of a chain are the base changes of those of
the filtration given by the chain. -/
theorem map_baseChange_chainFiltration_N (i : ℕ) :
    (((chainFiltration c h).N i).baseChange (𝕎 B.obj)).map e.toLinearMap =
      (chainFiltration c' h').N i :=
  map_baseChange_demazureChainEquiv_N _ _ _ _ he _ _ (fun i ↦ by subst hc; rfl) i

end BaseChange

end TauCeti.AffineGrassmannian
