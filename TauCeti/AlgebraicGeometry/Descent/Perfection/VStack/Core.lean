/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid.Discrete
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Pseudofunctor
public import TauCeti.AlgebraicGeometry.Sites.VTopology.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.Core
import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Basic
import TauCeti.CategoryTheory.Sites.Descent.CompFunctor
import TauCeti.CategoryTheory.Sites.Descent.Core

/-!
# The groupoid of vector bundles on perfections is a stack for the v-topology

Let `p` be a prime and let `C_p` be the category of quasi-compact quasi-separated schemes over
`𝔽_p` (`AlgebraicGeometry.QCQSCharPScheme`). Write `Vect(U^perf)` for the category of finite
locally free modules on the perfection of an object `U` of `C_p`. The pseudofunctor
`U ↦ Vect(U^perf)` is a stack for the v-topology of `C_p`
(`AlgebraicGeometry.QCQSCharPScheme.isStack_perfection_comp_vectPseudofunctor_vTopology`). This
file draws two consequences.

* The pseudofunctor in groupoids which sends `U` to the core of `Vect(U^perf)`, that is, to finite
  locally free modules on `U^perf` and their isomorphisms, is a stack for the v-topology.
* For a finite v-surjective family `X i ⟶ Y` in `C_p`, for instance a single v-cover `X ⟶ Y`,
  every descent datum of finite locally free modules on the perfections of the `X i` comes from a
  finite locally free module on the perfection of `Y`, which is unique up to a unique isomorphism.
  Here descent data are taken relative to the family of perfections in the category of all
  schemes: the test objects are arbitrary schemes over the perfection of `Y` and not only
  perfections of objects of `C_p`.

## Main results

* `AlgebraicGeometry.QCQSCharPScheme.isStack_core_perfection_comp_vectPseudofunctor_vTopology`:
  the core of `U ↦ Vect(U^perf)` is a stack for the v-topology of `C_p`.
* `AlgebraicGeometry.QCQSCharPScheme.isEquivalence_toDescentData_perfection_map`: effective descent
  relative to the perfections of a finite v-surjective family, for every pseudofunctor `F` on
  schemes such that `U ↦ F(U^perf)` is a stack for the v-topology of `C_p`.
* `AlgebraicGeometry.QCQSCharPScheme.isEquivalence_toDescentData_vectPseudofunctor_perfection_map`:
  for a finite v-surjective family `X i ⟶ Y`, the category `Vect(Y^perf)` is equivalent to the
  category of descent data relative to the family `X i^perf ⟶ Y^perf`.
* `AlgebraicGeometry.QCQSCharPScheme.exists_iso_descentData_vectPseudofunctor_perfection_map`:
  the resulting statement for a single descent datum.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (ii), for Witt vectors of length one.
-/

public section

universe w v' u' u

open CategoryTheory Opposite TauCeti.AlgebraicGeometry.Descent

namespace AlgebraicGeometry.QCQSCharPScheme

variable {p : ℕ} [Fact p.Prime]

/-- **The groupoid of vector bundles on the perfection is a stack for the v-topology**
(Bhatt–Scholze 2017, Theorem 4.1 (ii), for Witt vectors of length one). The pseudofunctor in
groupoids on `C_p` which sends `U` to the finite locally free modules on the perfection `U^perf`
and their isomorphisms is a stack for the v-topology. -/
theorem isStack_core_perfection_comp_vectPseudofunctor_vTopology :
    ((perfection.{u} p).op.toPseudofunctor.comp vectPseudofunctor).core.IsStack (vTopology p) :=
  inferInstance

section

variable {ι : Type w} [Finite ι] {Y : QCQSCharPScheme.{u} p} {X : ι → QCQSCharPScheme.{u} p}
  (f : ∀ i, X i ⟶ Y)

/-- Let `F` be a pseudofunctor on schemes such that `U ↦ F(U^perf)` is a stack for the v-topology
of `C_p`, and let `X i ⟶ Y` be a finite v-surjective family of quasi-compact quasi-separated schemes
over `𝔽_p`. Then `F` has effective descent relative to the perfections `X i^perf ⟶ Y^perf`. The
descent data are relative to these morphisms in the category of all schemes. -/
theorem isEquivalence_toDescentData_perfection_map
    (F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{v', u'})
    [((perfection p).op.toPseudofunctor.comp F).IsStack (vTopology p)]
    (hf : IsVSurjective fun i ↦ (f i).hom) :
    (F.toDescentData fun i ↦ (perfection p).map (f i)).IsEquivalence := by
  rw [← Pseudofunctor.isStackFor_ofArrows_iff,
    ← Pseudofunctor.isStackFor_toPseudofunctor_comp_ofArrows_iff]
  exact Pseudofunctor.isStackFor (J := vTopology p) _ _ (ofArrows_mem_vTopology f hf)

/-- Let `X i ⟶ Y` be a finite v-surjective family of quasi-compact quasi-separated schemes over
`𝔽_p`. Pullback is an equivalence from the category of finite locally free modules on the
perfection of `Y` to the category of descent data of finite locally free modules relative to the
perfections `X i^perf ⟶ Y^perf`. -/
theorem isEquivalence_toDescentData_vectPseudofunctor_perfection_map
    (hf : IsVSurjective fun i ↦ (f i).hom) :
    (vectPseudofunctor.toDescentData fun i ↦ (perfection p).map (f i)).IsEquivalence :=
  isEquivalence_toDescentData_perfection_map f vectPseudofunctor hf

/-- **Descent of vector bundles on perfections along v-covers.** Let `X i ⟶ Y` be a finite
v-surjective family of quasi-compact quasi-separated schemes over `𝔽_p`, for instance a single
v-cover `X ⟶ Y`. Every descent datum `D` of finite locally free modules relative to the perfections
`X i^perf ⟶ Y^perf` is isomorphic to the descent datum of a finite locally free module `M` on
`Y^perf`. The pair of `M` and the isomorphism `e` is unique up to a unique isomorphism. -/
theorem exists_iso_descentData_vectPseudofunctor_perfection_map
    (hf : IsVSurjective fun i ↦ (f i).hom)
    (D : vectPseudofunctor.DescentData fun i ↦ (perfection p).map (f i)) :
    ∃ (M : vectPseudofunctor.obj (.mk (op ((perfection p).obj Y))))
      (e : (vectPseudofunctor.toDescentData _).obj M ≅ D),
      ∀ (M' : vectPseudofunctor.obj (.mk (op ((perfection p).obj Y))))
        (e' : (vectPseudofunctor.toDescentData _).obj M' ≅ D),
        ∃! u : M ≅ M', (vectPseudofunctor.toDescentData _).mapIso u ≪≫ e' = e := by
  have := isEquivalence_toDescentData_vectPseudofunctor_perfection_map f hf
  generalize vectPseudofunctor.toDescentData (fun i ↦ (perfection p).map (f i)) = G at this ⊢
  exact ⟨G.objPreimage D, G.objObjPreimageIso D, fun M' e' ↦
    ⟨G.preimageIso (G.objObjPreimageIso D ≪≫ e'.symm), Iso.ext (by simp),
      fun v hv ↦ G.mapIso_injective (Iso.ext (by simp [← hv]))⟩⟩

end

end AlgebraicGeometry.QCQSCharPScheme
