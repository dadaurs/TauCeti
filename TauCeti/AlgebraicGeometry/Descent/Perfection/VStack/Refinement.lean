/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Perfect
import TauCeti.CategoryTheory.Sites.Descent.Refinement

/-!
# Refinement of v-covers and descent of vector bundles on perfect schemes

Let `p` be a prime, and let `f i : X i ⟶ Y` be a finite v-surjective family of perfect quasi-compact
quasi-separated schemes over `𝔽_p`. Finite locally free modules on `Y` are equivalent to descent
data of such modules relative to `f`
(`AlgebraicGeometry.IsVSurjective.isEquivalence_toDescentData_vectPseudofunctor`). This file shows
that the category of descent data does not change if `f` is replaced by a refinement: for a finite
v-surjective family `g j : Z j ⟶ Y` of the same kind whose members factor through members of `f`,
restriction of descent data from `f` to `g` is an equivalence. The same holds for invertible modules
and for the groupoids of finite locally free and of invertible modules and their isomorphisms.

For a refinement over a morphism `Y' ⟶ Y`, the functors to descent data intertwine restriction of
descent data with pullback along `Y' ⟶ Y`. This holds for every pseudofunctor
(`CategoryTheory.Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso`), and so do the
compatibilities with identities and with the composition of refinements. If the pseudofunctor has
effective descent relative to both families, then the inverse equivalences commute with pullback as
well (`CategoryTheory.Pseudofunctor.DescentData.invToDescentDataCompMapIso`). See the module
`TauCeti.CategoryTheory.Sites.Descent.Refinement`. For finite v-surjective families of perfect
schemes as above, this says that the bundle obtained by descent from the restriction of a descent
datum is the pullback of the bundle obtained by descent from the datum itself
(`AlgebraicGeometry.IsVSurjective.descentEquivalenceInverseCompMapIso`).

## Main results

All declarations are in the namespace `AlgebraicGeometry.IsVSurjective`.

* `isEquivalence_pullFunctor_of_isPerfect`: restriction to a refinement is an equivalence on the
  descent data of a pseudofunctor `F` on schemes for which `U ↦ F(U^perf)` is a stack for the
  v-topology.
* `isEquivalence_pullFunctor_vectPseudofunctor`, `isEquivalence_pullFunctor_core_vectPseudofunctor`,
  `isEquivalence_pullFunctor_invertiblePseudofunctor` and
  `isEquivalence_pullFunctor_picardGroupoidPseudofunctor`: the cases of finite locally free modules,
  of invertible modules and of their groupoids.
* `descentEquivalenceInverseCompMapIso`: the inverses of the descent equivalences commute with
  pullback along a morphism `Y' ⟶ Y`, with the characterization
  `map_descentEquivalenceInverseCompMapIso_hom_app`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (ii), for Witt vectors of length one.
* The Stacks Project, Chapter 8, *Stacks*, Section 8.3, *Descent data in fibred categories*.
-/

public section

universe w w' v' u' u

open CategoryTheory Opposite Bicategory TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Descent
open CategoryTheory.Pseudofunctor (DescentData)

namespace AlgebraicGeometry.IsVSurjective

variable (p : ℕ) [Fact p.Prime] {Y : Scheme.{u}} [QuasiSeparatedSpace Y] [Y.IsPerfect p]
  {ι : Type w} {X : ι → Scheme.{u}} [∀ i, CompactSpace (X i)]
  [∀ i, QuasiSeparatedSpace (X i)] [∀ i, (X i).IsPerfect p] {f : ∀ i, X i ⟶ Y}
  {κ : Type w'} [Finite κ] {Z : κ → Scheme.{u}} [∀ j, CompactSpace (Z j)]
  [∀ j, QuasiSeparatedSpace (Z j)] [∀ j, (Z j).IsPerfect p] {g : ∀ j, Z j ⟶ Y}
  {α : κ → ι} {a : ∀ j, Z j ⟶ X (α j)}

include p in
/-- **Descent data on perfect schemes do not change under refinement of v-covers.** Let `F` be a
pseudofunctor on schemes such that `U ↦ F(U^perf)` is a stack for the v-topology on quasi-compact
quasi-separated schemes over `𝔽_p`. Let `f i : X i ⟶ Y` and `g j : Z j ⟶ Y` be families of perfect
quasi-compact quasi-separated schemes, and suppose that `g` is finite and v-surjective and that
`g j` factors as `Z j ⟶ X (α j) ⟶ Y`. Restriction along these factorizations is an equivalence from
the descent data relative to `f` to the descent data relative to `g`.

The family `f` is then v-surjective as well. It need not be finite. -/
theorem isEquivalence_pullFunctor_of_isPerfect (hg : IsVSurjective g)
    (w : ∀ j, a j ≫ f (α j) = g j) (F : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{v', u'})
    [((QCQSCharPScheme.perfection p).op.toPseudofunctor.comp F).IsStack
      (QCQSCharPScheme.vTopology p)] :
    (DescentData.pullFunctor F (p := 𝟙 Y) (f := f) (f' := g) (p' := a)
      (by simpa)).IsEquivalence := by
  have := hg.isEquivalence_toDescentData_of_isPerfect_of_refinement p
    (fun j ↦ ⟨α j, a j, w j⟩) F
  have := hg.isEquivalence_toDescentData_of_isPerfect p F
  exact DescentData.isEquivalence_pullFunctor F _

include p in
/-- **Descent data of vector bundles do not change under refinement of v-covers.** Let
`g j : Z j ⟶ Y` be a finite v-surjective family of perfect quasi-compact quasi-separated schemes
over `𝔽_p` which refines a family `f i : X i ⟶ Y` of such schemes. Restriction is an
equivalence from the descent data of finite locally free modules relative to `f` to those relative
to `g`. -/
theorem isEquivalence_pullFunctor_vectPseudofunctor (hg : IsVSurjective g)
    (w : ∀ j, a j ≫ f (α j) = g j) :
    (DescentData.pullFunctor vectPseudofunctor (p := 𝟙 Y) (f := f) (f' := g) (p' := a)
      (by simpa)).IsEquivalence :=
  hg.isEquivalence_pullFunctor_of_isPerfect p w _

include p in
/-- Let `g j : Z j ⟶ Y` be a finite v-surjective family of perfect quasi-compact quasi-separated
schemes over `𝔽_p` which refines a family `f i : X i ⟶ Y` of such schemes. Restriction is an
equivalence from the groupoid of descent data of finite locally free modules relative to `f` to that
relative to `g`. -/
theorem isEquivalence_pullFunctor_core_vectPseudofunctor (hg : IsVSurjective g)
    (w : ∀ j, a j ≫ f (α j) = g j) :
    (DescentData.pullFunctor vectPseudofunctor.core (p := 𝟙 Y) (f := f) (f' := g) (p' := a)
      (by simpa)).IsEquivalence :=
  hg.isEquivalence_pullFunctor_of_isPerfect p w _

include p in
/-- Let `g j : Z j ⟶ Y` be a finite v-surjective family of perfect quasi-compact quasi-separated
schemes over `𝔽_p` which refines a family `f i : X i ⟶ Y` of such schemes. Restriction is an
equivalence from the descent data of invertible modules relative to `f` to those relative to `g`. -/
theorem isEquivalence_pullFunctor_invertiblePseudofunctor (hg : IsVSurjective g)
    (w : ∀ j, a j ≫ f (α j) = g j) :
    (DescentData.pullFunctor invertiblePseudofunctor (p := 𝟙 Y) (f := f) (f' := g) (p' := a)
      (by simpa)).IsEquivalence :=
  hg.isEquivalence_pullFunctor_of_isPerfect p w _

include p in
/-- Let `g j : Z j ⟶ Y` be a finite v-surjective family of perfect quasi-compact quasi-separated
schemes over `𝔽_p` which refines a family `f i : X i ⟶ Y` of such schemes. Restriction is an
equivalence from the groupoid of descent data for Picard groupoids relative to `f` to that relative
to `g`. -/
theorem isEquivalence_pullFunctor_picardGroupoidPseudofunctor (hg : IsVSurjective g)
    (w : ∀ j, a j ≫ f (α j) = g j) :
    (DescentData.pullFunctor picardGroupoidPseudofunctor (p := 𝟙 Y) (f := f) (f' := g) (p' := a)
      (by simpa)).IsEquivalence :=
  hg.isEquivalence_pullFunctor_of_isPerfect p w _

/-! ### Pullback of the objects obtained by descent -/

section Pullback

variable [Finite ι] {Y' : Scheme.{u}} [QuasiSeparatedSpace Y'] [Y'.IsPerfect p] {q : Y' ⟶ Y}
  {Z' : κ → Scheme.{u}} [∀ j, CompactSpace (Z' j)] [∀ j, QuasiSeparatedSpace (Z' j)]
  [∀ j, (Z' j).IsPerfect p] {g' : ∀ j, Z' j ⟶ Y'} {a' : ∀ j, Z' j ⟶ X (α j)}
  (F : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{v', u'})
  [((QCQSCharPScheme.perfection p).op.toPseudofunctor.comp F).IsStack (QCQSCharPScheme.vTopology p)]

/-- **Descent along v-covers commutes with pullback.** Let `F` be a pseudofunctor on schemes such
that `U ↦ F(U^perf)` is a stack for the v-topology on quasi-compact quasi-separated schemes over
`𝔽_p`. Let `f i : X i ⟶ Y` and `g' j : Z' j ⟶ Y'` be finite v-surjective families of perfect
quasi-compact quasi-separated schemes, and let `q : Y' ⟶ Y` be a morphism such that `g' j ≫ q`
factors as `Z' j ⟶ X (α j) ⟶ Y`. The pullback along `q` of the object which descends a descent datum
`D` relative to `f` is the object which descends the restriction of `D` to `g'`. -/
noncomputable def descentEquivalenceInverseCompMapIso (hf : IsVSurjective f)
    (hg' : IsVSurjective g') (w : ∀ j, a' j ≫ f (α j) = g' j ≫ q) :
    (hf.descentEquivalence p F).inverse ⋙ (F.map q.op.toLoc).toFunctor ≅
      DescentData.pullFunctor F w ⋙ (hg'.descentEquivalence p F).inverse :=
  have := hf.isEquivalence_toDescentData_of_isPerfect p F
  have := hg'.isEquivalence_toDescentData_of_isPerfect p F
  DescentData.invToDescentDataCompMapIso F w

/-- The isomorphism `descentEquivalenceInverseCompMapIso` is compatible with the identifications of
`D`, and of its restriction to `g'`, with the canonical descent data of the objects which descend
them. As pullback to descent data is faithful, this property characterizes it. -/
@[reassoc]
theorem map_descentEquivalenceInverseCompMapIso_hom_app (hf : IsVSurjective f)
    (hg' : IsVSurjective g') (w : ∀ j, a' j ≫ f (α j) = g' j ≫ q) (D : F.DescentData f) :
    (F.toDescentData g').map ((descentEquivalenceInverseCompMapIso p F hf hg' w).hom.app D) ≫
        (hg'.descentEquivalence p F).counitIso.hom.app ((DescentData.pullFunctor F w).obj D) =
      (DescentData.toDescentDataCompPullFunctorIso F w).inv.app
          ((hf.descentEquivalence p F).inverse.obj D) ≫
        (DescentData.pullFunctor F w).map ((hf.descentEquivalence p F).counitIso.hom.app D) :=
  have := hf.isEquivalence_toDescentData_of_isPerfect p F
  have := hg'.isEquivalence_toDescentData_of_isPerfect p F
  DescentData.map_invToDescentDataCompMapIso_hom_app F w D

end Pullback

end AlgebraicGeometry.IsVSurjective
