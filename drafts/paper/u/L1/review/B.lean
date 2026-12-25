/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.TypeUnion

/-!
# The Demazure resolution as a functor of chains of lattices

Let `p` be a prime and `μ : Fin n → ℕ`. This file defines the Demazure resolution of the Schubert
bound `Gr_{≤μ}` of the Witt vector affine Grassmannian of `GL_n` as a functor on perfect rings `A`
with `p = 0`. Its points over `A` are the chains `W(A)ⁿ = c 0 ⊇ c 1 ⊇ ⋯` of finite projective
`W(A)`-lattices in `W(A)[1/p]ⁿ` such that `p` kills `c i ⧸ c (i + 1)`, and this quotient is finite
projective of rank `#{j | i < μ j}` over `W(A) ⧸ p = A`
(`TauCeti.ProjectiveLattice.IsDemazureChain`). Such a chain is constant from `h = sup μ` on, and
the resolution maps to the affine Grassmannian by the last lattice `c h`.

A map `A → A'` acts by base change of lattices. This is strictly functorial, so no comparison of
iterated base changes enters.

## Main definitions

* `TauCeti.AffineGrassmannian.demazureResolution p n μ`: the functor of Demazure chains of type `μ`
  that start at the standard lattice.
* `TauCeti.AffineGrassmannian.demazureResolutionStep μ i`: the `i`-th lattice of a chain, as a map
  to the Witt vector affine Grassmannian.
* `TauCeti.AffineGrassmannian.demazureResolutionEnd μ`: the last lattice of a chain.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8, especially 7.10–7.13 and the proof of Theorem 8.3.
-/

public section

open CategoryTheory

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

local notation "𝕎" => WittVector p

variable (p n) in
/-- **The Demazure resolution** of the Schubert bound `Gr_{≤μ}`, as a functor on perfect rings `A`
with `p = 0`: its points are the Demazure chains `W(A)ⁿ = c 0 ⊇ c 1 ⊇ ⋯` of type `μ` of lattices in
`W(A)[1/p]ⁿ` for the element `p`, and ring maps act by base change of lattices. An abbreviation, so
that its points can be used as chains. -/
noncomputable abbrev demazureResolution (μ : Fin n → ℕ) : PerfAlg.{u} p ⥤ Type u where
  obj A := {c : ℕ → WittLattice n A //
    c 0 = standard _ _ _ ∧ IsDemazureChain (p : 𝕎 A.obj) μ c}
  map f := ↾fun c ↦ ⟨fun i ↦ (perfectWittLatticeFunctor p n).map f (c.val i), by
    dsimp only
    rw [c.property.1, perfectWittLatticeFunctor_map_apply, awayNatCastBaseChange_standard],
    c.property.2.awayNatCastBaseChange _ (map_natCast _ p)⟩
  map_id A := by
    refine ConcreteCategory.hom_ext _ _ fun c ↦ Subtype.ext (funext fun i ↦ ?_)
    exact congr($((perfectWittLatticeFunctor p n).map_id A) (c.val i))
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun c ↦ Subtype.ext (funext fun i ↦ ?_)
    exact congr($((perfectWittLatticeFunctor p n).map_comp f g) (c.val i))

/-- Maps of perfect rings act on Demazure chains by base change of each lattice. -/
@[simp]
theorem demazureResolution_map_apply_coe (μ : Fin n → ℕ) {A B : PerfAlg.{u} p} (f : A ⟶ B)
    (c : (demazureResolution p n μ).obj A) (i : ℕ) :
    ((demazureResolution p n μ).map f c).val i = (perfectWittLatticeFunctor p n).map f (c.val i) :=
  rfl

/-- The `i`-th lattice of a Demazure chain, as a map from the Demazure resolution to the Witt vector
affine Grassmannian. -/
noncomputable def demazureResolutionStep (μ : Fin n → ℕ) (i : ℕ) :
    demazureResolution.{u} p n μ ⟶ perfectWittLatticeFunctor p n where
  app A := ↾fun c ↦ c.val i

/-- `demazureResolutionStep μ i` sends a chain to its `i`-th lattice. -/
@[simp]
theorem demazureResolutionStep_app_apply (μ : Fin n → ℕ) (i : ℕ) {A : PerfAlg.{u} p}
    (c : (demazureResolution p n μ).obj A) :
    dsimp% (demazureResolutionStep μ i).app A c = c.val i :=
  (rfl)

/-- The last lattice `c h`, `h = sup μ`, of a Demazure chain `c`: the map from the Demazure
resolution of `Gr_{≤μ}` to the Witt vector affine Grassmannian. -/
noncomputable abbrev demazureResolutionEnd (μ : Fin n → ℕ) :
    demazureResolution.{u} p n μ ⟶ perfectWittLatticeFunctor p n :=
  demazureResolutionStep μ (Finset.univ.sup μ)

end TauCeti.AffineGrassmannian
