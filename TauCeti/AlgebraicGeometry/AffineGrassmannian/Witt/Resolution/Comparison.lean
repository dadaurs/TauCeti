/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Basic

/-!
# The two descriptions of the Demazure resolution agree on perfect rings

Let `p` be a prime and `μ : Fin n → ℕ`. The Demazure resolution of the Schubert bound `Gr_{≤μ}` of
the Witt vector affine Grassmannian of `GL_n` has two descriptions as a functor. Its points over a
ring `A` with `p = 0` are

* the lattices `Λ ⊆ W(A)ⁿ` with a Demazure filtration of type `μ` of `W(A)ⁿ ⧸ Λ`, for `A` reduced
  (`TauCeti.AffineGrassmannian.wittDemazureResolution`);
* the Demazure chains `W(A)ⁿ = c 0 ⊇ c 1 ⊇ ⋯` of type `μ` of lattices, for `A` perfect
  (`TauCeti.AffineGrassmannian.demazureResolution`).

This file shows that the second functor is the restriction of the first to perfect rings. A chain
`c` corresponds to its last lattice `c h`, `h = sup μ`, with the filtration of `W(A)ⁿ ⧸ c h` by the
`c i ⧸ c h`. The isomorphism is compatible with the maps to the affine Grassmannian.

## Main definitions

* `TauCeti.AffineGrassmannian.demazureResolutionIso p n μ`: the isomorphism of functors.

## Main results

* `TauCeti.AffineGrassmannian.step_demazureResolutionIso_hom_app_apply`: the submodules of `W(A)ⁿ`
  given by the filtration are the lattices of the chain.
* `AffineGrassmannian.demazureResolutionIso_hom_comp_whiskerLeft_wittDemazureResolutionToLattice`:
  the isomorphism is compatible with the maps to the affine Grassmannian.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 8.4 and Proposition 8.6.
-/

public section

open CategoryTheory Finset

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u

variable (p n : ℕ) [Fact p.Prime] (μ : Fin n → ℕ)

/-- **The Demazure resolution in terms of chains and of filtrations.** The functor of Demazure
chains of type `μ` that start at the standard lattice is the restriction to perfect rings of the
functor of lattices `Λ ⊆ W(A)ⁿ` with a Demazure filtration of type `μ` of `W(A)ⁿ ⧸ Λ`. A chain goes
to its last lattice `Λ`, with the filtration by the quotients of its members by `Λ`
(`TauCeti.ProjectiveLattice.demazureChainEquivSublattice`). -/
noncomputable def demazureResolutionIso :
    demazureResolution.{u} p n μ ≅
      ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra ⋙
        wittDemazureResolution p n μ :=
  NatIso.ofComponents
    (fun _ ↦
      (demazureChainEquivSublattice μ _ WittVector.p_mem_nonZeroDivisors_of_isReduced).toIso)
    fun f ↦ ConcreteCategory.hom_ext _ _ fun c ↦
      (demazureChainEquivSublattice_apply _ _).trans <|
        (IsDemazureChain.toSublattice_awayNatCastBaseChange (WittVector.map f.hom.hom)
          (awayNatCastBaseChange_standard _) c.property.2 c.property.1 _ _ fun _ ↦ rfl).trans
            (congrArg _ (demazureChainEquivSublattice_apply _ c).symm)

variable {p n μ} {A : PerfAlg.{u} p}

/-- The lattice given by a Demazure chain is the last lattice of the chain. -/
@[simp]
theorem lattice_demazureResolutionIso_hom_app_apply (c : (demazureResolution p n μ).obj A) :
    dsimp% ((demazureResolutionIso p n μ).hom.app A c).lattice = c.val (univ.sup μ) :=
  congr($(demazureChainEquivSublattice_apply _ c).lattice).trans
    (c.property.2.lattice_toSublattice c.property.1)

/-- The preimage in `W(A)ⁿ` of the `i`-th step of the filtration given by a Demazure chain is the
`i`-th lattice of the chain. -/
@[simp]
theorem step_demazureResolutionIso_hom_app_apply (c : (demazureResolution p n μ).obj A) (i : ℕ) :
    dsimp% ((demazureResolutionIso p n μ).hom.app A c).step i = (c.val i).toSubmodule :=
  congr($(demazureChainEquivSublattice_apply _ c).step i).trans
    (c.property.2.step_toSublattice c.property.1 i)

/-- The `i`-th lattice of the Demazure chain given by a filtration of `W(A)ⁿ ⧸ Λ` is the preimage in
`W(A)ⁿ` of the `i`-th step. -/
@[simp]
theorem toSubmodule_demazureResolutionIso_inv_app_apply
    (x : (wittDemazureResolution p n μ).obj
      ((ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra).obj A)) (i : ℕ) :
    dsimp% (((demazureResolutionIso p n μ).inv.app A x).val i).toSubmodule = x.step i :=
  toSubmodule_demazureChainEquivSublattice_symm_apply
    WittVector.p_mem_nonZeroDivisors_of_isReduced x i

variable (p n μ) in
/-- **Compatibility with the maps to the affine Grassmannian.** The isomorphism between the two
descriptions of the Demazure resolution carries the last lattice of a chain to the lattice
underlying a filtration. -/
@[reassoc (attr := simp)]
theorem demazureResolutionIso_hom_comp_whiskerLeft_wittDemazureResolutionToLattice :
    (demazureResolutionIso.{u} p n μ).hom ≫
        Functor.whiskerLeft (ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra)
          (wittDemazureResolutionToLattice p n μ) =
      demazureResolutionEnd μ := by
  ext A c
  simp

end TauCeti.AffineGrassmannian
