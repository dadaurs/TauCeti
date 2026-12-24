/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Sections
public import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Perfect

/-!
# The v-sheaf of sections of a vector bundle on a perfect scheme

Let `X` be a perfect quasi-compact quasi-separated scheme over `𝔽_p` and `E` a finite locally free
module on `X`. The presheaf `(h : T ⟶ X) ↦ Γ(T, h^* E)` on the perfect quasi-compact quasi-separated
schemes `T` over `X` is a sheaf for the v-topology, because finite locally free modules form a stack
for this topology (Bhatt–Scholze 2017, Corollary 4.4 for morphisms and Theorem 4.1 (ii) for
objects).

This sheaf is `TauCeti.AlgebraicGeometry.sectionsSheafOver`, for the inclusion of the category of
perfect schemes into all schemes. This file records its version
`AlgebraicGeometry.PerfectQCQSScheme.bundleSheaf` with values in the abelian groups of
`Type (u + 1)`, on the site `ULiftHom (PerfectQCQSScheme p)`. The site of perfect schemes has its
objects in `Type (u + 1)` and no cofinal set of small coverings, so that the v-cohomology of `E` is
defined through this version.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Corollary 4.4 and Theorem 4.1 (ii), for Witt vectors of length one.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.PerfectQCQSScheme

variable {p : ℕ} [Fact p.Prime]

/-- The v-sheaf of sections of a finite locally free module on a perfect quasi-compact
quasi-separated scheme `X` over `𝔽_p`. To a finite locally free module `E` on `X` it attaches the
sheaf `(h : T ⟶ X) ↦ Γ(T, h^* E)`, with values lifted to `Type (u + 1)`, on the site of perfect
quasi-compact quasi-separated schemes over `X` with lifted morphisms. -/
abbrev bundleSheaf (X : ULiftHom.{u + 1} (PerfectQCQSScheme.{u} p)) :
    FiniteLocallyFreeSheaf (ULiftHom.down.obj X).obj ⥤
      Sheaf ((vTopology p).uliftHom.over X) AddCommGrpCat.{u + 1} :=
  uliftSectionsSheafOver (Scheme.isPerfectQCQS p).ι (vTopology p) X

end AlgebraicGeometry.PerfectQCQSScheme
