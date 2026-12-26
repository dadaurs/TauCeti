/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Basic
public import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Invertible
public import TauCeti.AlgebraicGeometry.Sites.VTopology.Perfect
public import TauCeti.CategoryTheory.Sites.Descent.Restriction
import TauCeti.CategoryTheory.Sites.Descent.CompFunctor
import TauCeti.CategoryTheory.Sites.Descent.DescentData

/-!
# Vector bundles on perfect schemes form a stack for the v-topology

Let `p` be a prime. The pseudofunctor `U ↦ Vect(U^perf)` of finite locally free modules on the
perfection is a stack for the v-topology on the category `C_p` of quasi-compact quasi-separated
schemes over `𝔽_p`
(`AlgebraicGeometry.QCQSCharPScheme.isStack_perfection_comp_vectPseudofunctor_vTopology`). A perfect
scheme is its own perfection. Hence finite locally free modules on perfect quasi-compact
quasi-separated schemes satisfy v-descent themselves, without passing to perfections:

* the pseudofunctor `X ↦ Vect(X)` on the category of perfect quasi-compact quasi-separated schemes
  (`AlgebraicGeometry.PerfectQCQSScheme`) is a stack for the v-topology;
* for `M` and `N` in `Vect(X)`, the homomorphisms between the pullbacks of `M` and `N` form a sheaf
  for the v-topology on perfect quasi-compact quasi-separated schemes over `X`, and so do the
  isomorphisms;
* for a finite v-surjective family `f i : X i ⟶ Y` of such schemes, pullback is an equivalence from
  `Vect(Y)` to the category of descent data relative to the family `f`. The test objects of these
  descent data are arbitrary schemes over `Y`;
* for `M` and `N` in `Vect(Y)`, morphisms `(f i)^* M ⟶ (f i)^* N` which agree on the fibre products
  `X i ×[Y] X j` glue to a unique morphism `M ⟶ N`.

The same holds for invertible modules, and for the groupoids of finite locally free and of
invertible modules and their isomorphisms, so that isomorphisms glue as well. For finite locally
free modules of a fixed rank see `TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.FixedRank`.

These statements are proved for every pseudofunctor `F` on schemes such that `U ↦ F(U^perf)` is a
stack for the v-topology of `C_p`. No descent condition on `F` itself is needed.

Perfectness cannot be omitted. For the closed immersion `Spec 𝔽_p ⟶ Spec 𝔽_p[ε]`, which is
v-surjective, pullback of finite locally free modules is not faithful: it sends the automorphism
`1 + ε` of the structure sheaf to the identity.

## Main results

For a pseudofunctor `F` on schemes as above:

* `AlgebraicGeometry.PerfectQCQSScheme.isStack_ι_comp`: the restriction of `F` to perfect schemes is
  a stack for the v-topology.
* `AlgebraicGeometry.PerfectQCQSScheme.isSheaf_presheafHom_ι_comp`: the morphisms between the
  pullbacks of two objects of `F` form a sheaf for the v-topology.
* `AlgebraicGeometry.IsVSurjective.isEquivalence_toDescentData_of_isPerfect`: `F` has effective
  descent relative to a finite v-surjective family of perfect schemes. The equivalence is
  `AlgebraicGeometry.IsVSurjective.descentEquivalence`. More generally, the family may be infinite
  if it has a refinement of this kind
  (`AlgebraicGeometry.IsVSurjective.isEquivalence_toDescentData_of_isPerfect_of_refinement`).
* `AlgebraicGeometry.IsVSurjective.existsUnique_map_eq_of_isPerfect`: gluing of morphisms of `F`
  along such a family.

The cases of finite locally free modules, of invertible modules and of their groupoids are:

* `isStack_ι_comp_vectPseudofunctor`, `isStack_ι_comp_core_vectPseudofunctor`,
  `isStack_ι_comp_invertiblePseudofunctor` and `isStack_ι_comp_picardGroupoidPseudofunctor`, in the
  namespace `AlgebraicGeometry.PerfectQCQSScheme`.
* `isSheaf_presheafHom_vectPseudofunctor` and `isSheaf_presheafHom_core_vectPseudofunctor`, in the
  same namespace: the Hom sheaf and the Isom sheaf of two finite locally free modules.
* `isEquivalence_toDescentData_vectPseudofunctor`,
  `isEquivalence_toDescentData_core_vectPseudofunctor`,
  `isEquivalence_toDescentData_invertiblePseudofunctor`,
  `isEquivalence_toDescentData_picardGroupoidPseudofunctor` and
  `existsUnique_map_eq_vectPseudofunctor`, in the namespace `AlgebraicGeometry.IsVSurjective`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Corollary 4.4 for morphisms and Theorem 4.1 (ii) for objects, both for Witt vectors of
  length one.
-/

public section

universe w w' v' u' u

open CategoryTheory Limits Opposite Bicategory TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Descent
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat (pullHom)

namespace AlgebraicGeometry

/-! ### Stacks on the category of perfect schemes -/

namespace PerfectQCQSScheme

variable {p : ℕ} [Fact p.Prime]

/-- Let `F` be a pseudofunctor on schemes such that `U ↦ F(U^perf)` is a stack for the v-topology on
quasi-compact quasi-separated schemes over `𝔽_p`. Then the restriction of `F` to perfect
quasi-compact quasi-separated schemes is a stack for the v-topology. -/
instance isStack_ι_comp (F : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{v', u'})
    [((QCQSCharPScheme.perfection p).op.toPseudofunctor.comp F).IsStack
      (QCQSCharPScheme.vTopology p)] :
    ((Scheme.isPerfectQCQS p).ι.op.toPseudofunctor.comp F).IsStack (vTopology p) :=
  F.isStack_toPseudofunctor_comp_of_iso
    (Functor.IsDenseSubsite.coverPreserving _ (QCQSCharPScheme.vTopology p) _) (perfectionIso p)

/-- **Vector bundles on perfect schemes form a stack for the v-topology** (Bhatt–Scholze 2017,
Theorem 4.1 (ii), for Witt vectors of length one). The pseudofunctor `X ↦ Vect(X)` of finite locally
free modules on perfect quasi-compact quasi-separated schemes over `𝔽_p` is a stack for the
v-topology. -/
theorem isStack_ι_comp_vectPseudofunctor :
    ((Scheme.isPerfectQCQS p).ι.op.toPseudofunctor.comp vectPseudofunctor.{u}).IsStack
      (vTopology p) :=
  inferInstance

/-- The pseudofunctor in groupoids which sends a perfect quasi-compact quasi-separated scheme over
`𝔽_p` to the finite locally free modules on it and their isomorphisms is a stack for the
v-topology. -/
theorem isStack_ι_comp_core_vectPseudofunctor :
    ((Scheme.isPerfectQCQS p).ι.op.toPseudofunctor.comp vectPseudofunctor.{u}.core).IsStack
      (vTopology p) :=
  inferInstance

/-- Invertible modules on perfect quasi-compact quasi-separated schemes over `𝔽_p` form a stack for
the v-topology. -/
theorem isStack_ι_comp_invertiblePseudofunctor :
    ((Scheme.isPerfectQCQS p).ι.op.toPseudofunctor.comp invertiblePseudofunctor.{u}).IsStack
      (vTopology p) :=
  inferInstance

/-- The pseudofunctor which sends a perfect quasi-compact quasi-separated scheme over `𝔽_p` to its
Picard groupoid is a stack for the v-topology. -/
theorem isStack_ι_comp_picardGroupoidPseudofunctor :
    ((Scheme.isPerfectQCQS p).ι.op.toPseudofunctor.comp picardGroupoidPseudofunctor.{u}).IsStack
      (vTopology p) :=
  inferInstance

/-! ### Hom sheaves -/

/-- Let `F` be a pseudofunctor on schemes such that `U ↦ F(U^perf)` is a stack for the v-topology on
quasi-compact quasi-separated schemes over `𝔽_p`. Let `X` be a perfect quasi-compact quasi-separated
scheme and let `M` and `N` be objects of `F` over `X`. The presheaf `T ↦ Hom(M|_T, N|_T)` on perfect
quasi-compact quasi-separated schemes `T` over `X` is a sheaf for the v-topology. -/
theorem isSheaf_presheafHom_ι_comp (F : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{v', u'})
    [((QCQSCharPScheme.perfection p).op.toPseudofunctor.comp F).IsStack
      (QCQSCharPScheme.vTopology p)]
    (X : PerfectQCQSScheme.{u} p) (M N : F.obj (.mk (op X.obj))) :
    Presheaf.IsSheaf ((vTopology p).over X)
      (((Scheme.isPerfectQCQS p).ι.op.toPseudofunctor.comp F).presheafHom (S := X) M N) :=
  Pseudofunctor.IsPrestack.isSheaf _ _ _

/-- **Homomorphisms of vector bundles on perfect schemes form a sheaf for the v-topology**
(Bhatt–Scholze 2017, Corollary 4.4, for Witt vectors of length one). Let `M` and `N` be finite
locally free modules on a perfect quasi-compact quasi-separated scheme `X` over `𝔽_p`. The presheaf
which sends a perfect quasi-compact quasi-separated scheme `T ⟶ X` to the set of homomorphisms from
the pullback of `M` to the pullback of `N` is a sheaf for the v-topology. -/
theorem isSheaf_presheafHom_vectPseudofunctor (X : PerfectQCQSScheme.{u} p)
    (M N : vectPseudofunctor.obj (.mk (op X.obj))) :
    Presheaf.IsSheaf ((vTopology p).over X)
      (((Scheme.isPerfectQCQS p).ι.op.toPseudofunctor.comp vectPseudofunctor).presheafHom
        (S := X) M N) :=
  isSheaf_presheafHom_ι_comp vectPseudofunctor X M N

/-- **Isomorphisms of vector bundles on perfect schemes form a sheaf for the v-topology.** Let `M`
and `N` be finite locally free modules on a perfect quasi-compact quasi-separated scheme `X` over
`𝔽_p`, viewed as objects of the groupoid of such modules. The presheaf which sends a perfect
quasi-compact quasi-separated scheme `T ⟶ X` to the set of isomorphisms from the pullback of `M` to
the pullback of `N` is a sheaf for the v-topology. -/
theorem isSheaf_presheafHom_core_vectPseudofunctor (X : PerfectQCQSScheme.{u} p)
    (M N : vectPseudofunctor.core.obj (.mk (op X.obj))) :
    Presheaf.IsSheaf ((vTopology p).over X)
      (((Scheme.isPerfectQCQS p).ι.op.toPseudofunctor.comp vectPseudofunctor.core).presheafHom
        (S := X) M N) :=
  isSheaf_presheafHom_ι_comp vectPseudofunctor.core X M N

end PerfectQCQSScheme

/-! ### Descent along a finite v-surjective family of perfect schemes -/

namespace IsVSurjective

variable (p : ℕ) [Fact p.Prime] {ι : Type w} [Finite ι] {Y : Scheme.{u}} {X : ι → Scheme.{u}}
  [QuasiSeparatedSpace Y] [Y.IsPerfect p] [∀ i, CompactSpace (X i)] [∀ i, QuasiSeparatedSpace (X i)]
  [∀ i, (X i).IsPerfect p] {f : ∀ i, X i ⟶ Y}

omit [Finite ι] in
include p in
/-- Let `F` be a pseudofunctor on schemes such that `U ↦ F(U^perf)` is a stack for the v-topology on
quasi-compact quasi-separated schemes over `𝔽_p`. Let `f i : X i ⟶ Y` be a family of perfect
quasi-compact quasi-separated schemes, not necessarily finite, which is refined by a finite
v-surjective family `g j : Z j ⟶ Y` of such schemes: each `g j` factors through some `f i`. Pullback
is an equivalence from the category of objects of `F` over `Y` to the category of descent data
relative to the family `f`.

Quasi-compactness of `Y` is not a hypothesis: `Y` is a finite union of images of the quasi-compact
schemes `Z j`. -/
theorem isEquivalence_toDescentData_of_isPerfect_of_refinement {κ : Type w'} [Finite κ]
    {Z : κ → Scheme.{u}} [∀ j, CompactSpace (Z j)] [∀ j, QuasiSeparatedSpace (Z j)]
    [∀ j, (Z j).IsPerfect p] {g : ∀ j, Z j ⟶ Y} (hg : IsVSurjective g)
    (H : ∀ j, ∃ (i : ι) (a : Z j ⟶ X i), a ≫ f i = g j)
    (F : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{v', u'})
    [((QCQSCharPScheme.perfection p).op.toPseudofunctor.comp F).IsStack
      (QCQSCharPScheme.vTopology p)] :
    (F.toDescentData f).IsEquivalence := by
  have : CompactSpace Y := ⟨by
    rw [← Set.iUnion_eq_univ_iff.2 hg.exists_mem_range]
    exact isCompact_iUnion fun j ↦ isCompact_range (g j).continuous⟩
  let Y' : PerfectQCQSScheme.{u} p := ⟨Y, Scheme.isPerfectQCQS_iff.2 ⟨‹_›, ‹_›, ‹_›⟩⟩
  let X' (i : ι) : PerfectQCQSScheme.{u} p :=
    ⟨X i, Scheme.isPerfectQCQS_iff.2 ⟨inferInstance, inferInstance, inferInstance⟩⟩
  let Z' (j : κ) : PerfectQCQSScheme.{u} p :=
    ⟨Z j, Scheme.isPerfectQCQS_iff.2 ⟨inferInstance, inferInstance, inferInstance⟩⟩
  let f' (i : ι) : X' i ⟶ Y' := ObjectProperty.homMk (f i)
  let g' (j : κ) : Z' j ⟶ Y' := ObjectProperty.homMk (g j)
  -- The sieve generated by `f` contains the covering sieve generated by `g`.
  have hle : Sieve.ofArrows Z' g' ≤ Sieve.ofArrows X' f' := by
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨j⟩
    obtain ⟨i, a, ha⟩ := H j
    exact ⟨X' i, ObjectProperty.homMk a, f' i, ⟨i⟩, ObjectProperty.hom_ext _ ha⟩
  have h := ((Scheme.isPerfectQCQS p).ι.op.toPseudofunctor.comp F).isStackFor _
    ((PerfectQCQSScheme.vTopology p).superset_covering hle
      (PerfectQCQSScheme.ofArrows_mem_vTopology g' hg))
  rwa [Pseudofunctor.isStackFor_toPseudofunctor_comp_ofArrows_iff,
    Pseudofunctor.isStackFor_ofArrows_iff] at h

include p in
/-- Let `F` be a pseudofunctor on schemes such that `U ↦ F(U^perf)` is a stack for the v-topology on
quasi-compact quasi-separated schemes over `𝔽_p`, and let `f i : X i ⟶ Y` be a finite v-surjective
family of perfect quasi-compact quasi-separated schemes. Pullback is an equivalence from the
category of objects of `F` over `Y` to the category of descent data relative to the family `f`. -/
theorem isEquivalence_toDescentData_of_isPerfect (hf : IsVSurjective f)
    (F : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{v', u'})
    [((QCQSCharPScheme.perfection p).op.toPseudofunctor.comp F).IsStack
      (QCQSCharPScheme.vTopology p)] :
    (F.toDescentData f).IsEquivalence :=
  hf.isEquivalence_toDescentData_of_isPerfect_of_refinement p
    (fun i ↦ ⟨i, 𝟙 _, Category.id_comp _⟩) F

/-- Let `F` be a pseudofunctor on schemes such that `U ↦ F(U^perf)` is a stack for the v-topology on
quasi-compact quasi-separated schemes over `𝔽_p`, and let `f i : X i ⟶ Y` be a finite v-surjective
family of perfect quasi-compact quasi-separated schemes. This is the equivalence from the category
of objects of `F` over `Y` to the category of descent data relative to the family `f`. Its inverse
sends a descent datum to the object over `Y` obtained by descent. -/
@[expose, simps! functor]
noncomputable def descentEquivalence (hf : IsVSurjective f)
    (F : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{v', u'})
    [((QCQSCharPScheme.perfection p).op.toPseudofunctor.comp F).IsStack
      (QCQSCharPScheme.vTopology p)] :
    F.obj (.mk (op Y)) ≌ F.DescentData f :=
  have := hf.isEquivalence_toDescentData_of_isPerfect p F
  (F.toDescentData f).asEquivalence

include p in
/-- Let `F` be a pseudofunctor on schemes such that `U ↦ F(U^perf)` is a stack for the v-topology on
quasi-compact quasi-separated schemes over `𝔽_p`, and let `f i : X i ⟶ Y` be a finite v-surjective
family of perfect quasi-compact quasi-separated schemes. Let `M` and `N` be objects of `F` over `Y`.
Morphisms `φ i : (f i)^* M ⟶ (f i)^* N` whose pullbacks to `X i ×[Y] X j` agree are the pullbacks of
a unique morphism `M ⟶ N`. -/
theorem existsUnique_map_eq_of_isPerfect (hf : IsVSurjective f)
    (F : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{v', u'})
    [((QCQSCharPScheme.perfection p).op.toPseudofunctor.comp F).IsStack
      (QCQSCharPScheme.vTopology p)] {M N : F.obj (.mk (op Y))}
    (φ : ∀ i, (F.map (f i).op.toLoc).toFunctor.obj M ⟶ (F.map (f i).op.toLoc).toFunctor.obj N)
    (hφ : ∀ i j, pullHom (φ i) (pullback.fst (f i) (f j)) (pullback.fst (f i) (f j) ≫ f i)
        (pullback.fst (f i) (f j) ≫ f i) =
      pullHom (φ j) (pullback.snd (f i) (f j)) (pullback.fst (f i) (f j) ≫ f i)
        (pullback.fst (f i) (f j) ≫ f i) pullback.condition.symm pullback.condition.symm) :
    ∃! ψ : M ⟶ N, ∀ i, (F.map (f i).op.toLoc).toFunctor.map ψ = φ i :=
  ((F.isStackFor_ofArrows_iff f).2 <|
    hf.isEquivalence_toDescentData_of_isPerfect p F).isPrestackFor
      |>.existsUnique_map_eq_ofArrows_pullback φ hφ

include p in
/-- **Descent of vector bundles on perfect schemes along v-covers** (Bhatt–Scholze 2017,
Theorem 4.1 (ii), for Witt vectors of length one). Let `f i : X i ⟶ Y` be a finite v-surjective
family of perfect quasi-compact quasi-separated schemes over `𝔽_p`. Pullback is an equivalence from
the category of finite locally free modules on `Y` to the category of descent data of finite locally
free modules relative to the family `f`. -/
theorem isEquivalence_toDescentData_vectPseudofunctor (hf : IsVSurjective f) :
    (vectPseudofunctor.toDescentData f).IsEquivalence :=
  hf.isEquivalence_toDescentData_of_isPerfect p _

include p in
/-- Let `f i : X i ⟶ Y` be a finite v-surjective family of perfect quasi-compact quasi-separated
schemes over `𝔽_p`. Pullback is an equivalence from the groupoid of finite locally free modules on
`Y` and their isomorphisms to the groupoid of descent data relative to the family `f`. -/
theorem isEquivalence_toDescentData_core_vectPseudofunctor (hf : IsVSurjective f) :
    (vectPseudofunctor.core.toDescentData f).IsEquivalence :=
  hf.isEquivalence_toDescentData_of_isPerfect p _

include p in
/-- Let `f i : X i ⟶ Y` be a finite v-surjective family of perfect quasi-compact quasi-separated
schemes over `𝔽_p`. Pullback is an equivalence from the category of invertible modules on `Y` to the
category of descent data of invertible modules relative to the family `f`. -/
theorem isEquivalence_toDescentData_invertiblePseudofunctor (hf : IsVSurjective f) :
    (invertiblePseudofunctor.toDescentData f).IsEquivalence :=
  hf.isEquivalence_toDescentData_of_isPerfect p _

include p in
/-- Let `f i : X i ⟶ Y` be a finite v-surjective family of perfect quasi-compact quasi-separated
schemes over `𝔽_p`. Pullback is an equivalence from the Picard groupoid of `Y` to the groupoid of
descent data for Picard groupoids relative to the family `f`. -/
theorem isEquivalence_toDescentData_picardGroupoidPseudofunctor (hf : IsVSurjective f) :
    (picardGroupoidPseudofunctor.toDescentData f).IsEquivalence :=
  hf.isEquivalence_toDescentData_of_isPerfect p _

include p in
/-- **Gluing of morphisms of vector bundles on perfect schemes along v-covers** (Bhatt–Scholze 2017,
Corollary 4.4, for Witt vectors of length one). Let `f i : X i ⟶ Y` be a finite v-surjective family
of perfect quasi-compact quasi-separated schemes over `𝔽_p`, and let `M` and `N` be finite locally
free modules on `Y`. Morphisms `φ i : (f i)^* M ⟶ (f i)^* N` whose pullbacks to `X i ×[Y] X j` agree
are the pullbacks of a unique morphism `M ⟶ N`. -/
theorem existsUnique_map_eq_vectPseudofunctor (hf : IsVSurjective f)
    {M N : vectPseudofunctor.obj (.mk (op Y))}
    (φ : ∀ i, (vectPseudofunctor.map (f i).op.toLoc).toFunctor.obj M ⟶
      (vectPseudofunctor.map (f i).op.toLoc).toFunctor.obj N)
    (hφ : ∀ i j, pullHom (φ i) (pullback.fst (f i) (f j)) (pullback.fst (f i) (f j) ≫ f i)
        (pullback.fst (f i) (f j) ≫ f i) =
      pullHom (φ j) (pullback.snd (f i) (f j)) (pullback.fst (f i) (f j) ≫ f i)
        (pullback.fst (f i) (f j) ≫ f i) pullback.condition.symm pullback.condition.symm) :
    ∃! ψ : M ⟶ N, ∀ i, (vectPseudofunctor.map (f i).op.toLoc).toFunctor.map ψ = φ i :=
  hf.existsUnique_map_eq_of_isPerfect p _ φ hφ

end IsVSurjective

end AlgebraicGeometry
