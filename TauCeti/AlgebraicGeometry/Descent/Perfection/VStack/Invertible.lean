/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.AlgebraicGeometry.LineBundle.PicardGroupoid.Pseudofunctor
public import TauCeti.AlgebraicGeometry.Sites.VTopology
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Invertible
import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Basic
import TauCeti.CategoryTheory.Sites.Descent.CompFunctor
import TauCeti.CategoryTheory.Sites.Descent.Core

/-!
# Invertible modules on perfections form a stack for the v-topology

Let `p` be a prime and let `C_p` be the category of quasi-compact quasi-separated schemes over
`𝔽_p` (`AlgebraicGeometry.QCQSCharPScheme`). The pseudofunctor `U ↦ Vect(U^perf)` of finite locally
free modules on the perfection is a stack for the v-topology of `C_p`
(`AlgebraicGeometry.QCQSCharPScheme.isStack_perfection_comp_vectPseudofunctor_vTopology`). This
file deduces the corresponding statements for invertible modules.

The perfection functor preserves fibre products, so descent data on the perfections relative to a
v-covering of `U` are descent data relative to the family of the perfections of its members. A
finite locally free module on `U^perf` is invertible as soon as its pullbacks to the perfections of
the members are, and effective descent of finite locally free modules restricts to invertible
modules:
`TauCeti.AlgebraicGeometry.Descent.isStackFor_invertiblePseudofunctor_of_vectPseudofunctor`.

## Main results

* `isStack_perfection_comp_invertiblePseudofunctor_vTopology`: the pseudofunctor which sends `U`
  to the invertible modules on `U^perf` and all their morphisms is a stack for the v-topology.
* `isStack_perfection_comp_picardGroupoidPseudofunctor_vTopology`: the restriction along the
  perfection functor of the pseudofunctor of Picard groupoids, which sends `U` to the invertible
  modules on `U^perf` and their isomorphisms, is a stack for the v-topology.
* `isEquivalence_toDescentData_invertiblePseudofunctor_perfection_map`: for a finite v-surjective
  family `X i ⟶ Y`, invertible modules on `Y^perf` are equivalent to descent data of invertible
  modules relative to the family `X i^perf ⟶ Y^perf`.

All of these are in the namespace `AlgebraicGeometry.QCQSCharPScheme`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (ii), for Witt vectors of length one.
-/

public section

universe w u

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent

namespace AlgebraicGeometry.QCQSCharPScheme

variable {p : ℕ} [Fact p.Prime]

/-- **Invertible modules on the perfection form a stack for the v-topology.** The pseudofunctor
on `C_p` which sends `U` to the category of invertible modules on the perfection `U^perf` is a
stack for the v-topology. -/
instance isStack_perfection_comp_invertiblePseudofunctor_vTopology :
    ((perfection.{u} p).op.toPseudofunctor.comp invertiblePseudofunctor).IsStack (vTopology p) :=
  .of_isStackFor fun _ R hR ↦ by
    have h := ((perfection.{u} p).op.toPseudofunctor.comp vectPseudofunctor).isStackFor' R hR
    rw [Pseudofunctor.isStackFor_toPseudofunctor_comp_iff] at h ⊢
    exact isStackFor_invertiblePseudofunctor_of_vectPseudofunctor h

/-- **The Picard groupoid of the perfection is a stack for the v-topology.** The restriction along
the perfection functor `C_p ⥤ Scheme` of the pseudofunctor of Picard groupoids, which sends `U` to
the invertible modules on the perfection `U^perf` and their isomorphisms, is a stack for the
v-topology. -/
instance isStack_perfection_comp_picardGroupoidPseudofunctor_vTopology :
    ((perfection.{u} p).op.toPseudofunctor.comp picardGroupoidPseudofunctor).IsStack
      (vTopology p) :=
  .of_isStackFor fun _ R hR ↦ by
    have h := ((perfection.{u} p).op.toPseudofunctor.comp invertiblePseudofunctor).isStackFor' R hR
    rw [Pseudofunctor.isStackFor_toPseudofunctor_comp_iff, Pseudofunctor.isStackFor_iff] at h ⊢
    let G := invertiblePseudofunctor.toDescentData
      fun f : (R.arrows.map (perfection p)).category ↦ f.obj.hom
    have : G.core.IsEquivalence := G.asEquivalence.core.isEquivalence_functor
    exact invertiblePseudofunctor.isEquivalence_core_toDescentData _

/-- Let `X i ⟶ Y` be a finite v-surjective family of quasi-compact quasi-separated schemes over
`𝔽_p`. Pullback is an equivalence from the category of invertible modules on the perfection of `Y`
to the category of descent data of invertible modules relative to the perfections
`X i^perf ⟶ Y^perf`. -/
theorem isEquivalence_toDescentData_invertiblePseudofunctor_perfection_map {ι : Type w} [Finite ι]
    {Y : QCQSCharPScheme.{u} p} {X : ι → QCQSCharPScheme.{u} p} (f : ∀ i, X i ⟶ Y)
    (hf : IsVSurjective fun i ↦ (f i).hom) :
    (invertiblePseudofunctor.toDescentData fun i ↦ (perfection p).map (f i)).IsEquivalence := by
  rw [← Pseudofunctor.isStackFor_ofArrows_iff,
    ← Pseudofunctor.isStackFor_toPseudofunctor_comp_ofArrows_iff]
  exact Pseudofunctor.isStackFor (J := vTopology p) _ _ (ofArrows_mem_vTopology f hf)

end AlgebraicGeometry.QCQSCharPScheme
