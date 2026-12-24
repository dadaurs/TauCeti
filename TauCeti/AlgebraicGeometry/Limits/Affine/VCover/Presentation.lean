/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Ind
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import TauCeti.RingTheory.RingHom.VCover
import TauCeti.Algebra.Category.Ring.AdjoinFinset.BaseChange
import TauCeti.Algebra.Category.Ring.Approximation
import TauCeti.AlgebraicGeometry.Limits.Affine.VCoverStage

/-!
# Presentations of v-covers as filtered colimits of v-covers of finite type algebras

A v-cover of rings is reached from v-covers of finite presentation of finitely generated
algebras in two steps, each a filtered colimit in the category of commutative rings.

* A v-cover `A ⟶ B` is the filtered colimit of v-covers `A ⟶ B i` of finite presentation of the
  same ring `A` (`RingHom.IsVCover.ind_finitePresentation`): the ring `B` is the filtered colimit
  of `A`-algebras of finite presentation, and each of them receives `A` by a v-cover because the
  v-cover `A ⟶ B` factors through it. The same presentation is stated for the spectra, as a
  limit of schemes over `Spec A`, in `RingHom.IsVCover.exists_isLimit_spec_finitePresentation`.
* Let `A` be an algebra over a ring `R`. A v-cover `A ⟶ B` of finite presentation is the
  filtered colimit of v-covers `A i ⟶ B i` of finite presentation, where the `A i` are
  subalgebras of `A` that are finitely generated over `R`, and it is the base change of each of
  them (`RingHom.IsVCover.exists_isColimit_finiteType_of_finitePresentation`). Indeed `A ⟶ B` is
  the base change of a v-cover `K ⟶ M` of finite presentation of a finitely generated subalgebra
  `K` of `A` (`RingHom.IsVCover.exists_subalgebra_fg_isVCover`), the ring `A` is the directed
  union of its subalgebras `A i` that are finitely generated over `K`, and `B` is the filtered
  colimit of the base changes `B i = A i ⊗[K] M`
  (`TauCeti.CommRingCat.isColimitAdjoinFinsetBaseChangeCocone`).

For `R = ℤ`, or for `R` a field, the rings `A i` of the second step are Noetherian. So the two
steps reduce a statement about v-covers of rings that passes to filtered colimits of ring
homomorphisms to the case of v-covers of finite type of Noetherian rings.

Both presentations are stated as colimit cocones of rings, with the stage homomorphisms as a
morphism of diagrams. Applying `Spec` turns them into limit cones of schemes over inverse systems
with affine transition maps; for rings in which a number `p` vanishes this is
`AlgebraicGeometry.QCQSCharPScheme.isLimitSpecCone`, with the morphism of inverse systems
`AlgebraicGeometry.QCQSCharPScheme.specNatTrans`. The fibre products of the stages are then
inverse systems whose limits are the fibre products of the limits
(`CategoryTheory.Limits.isLimitConePullback`), which is the form in which limit arguments for
descent such as `CategoryTheory.Pseudofunctor.isStackFor_singleton_of_conePullback` take a limit
of covers.

## Main results

* `RingHom.IsVCover.ind_finitePresentation`: a v-cover is a filtered colimit of v-covers of
  finite presentation of the same ring.
* `RingHom.IsVCover.exists_isColimit_finiteType_of_finitePresentation`: a v-cover of finite
  presentation of an `R`-algebra is a filtered colimit of v-covers of finite presentation of
  finitely generated `R`-algebras, of each of which it is the base change.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 2.12 and the proof of Theorem 4.1.
* D. Rydh, *Submersions and effective descent of étale morphisms*, Bull. Soc. Math. France 138
  (2010), Theorem 6.4.
-/

public section

universe u

open CategoryTheory Limits TensorProduct TauCeti.CommRingCat

namespace RingHom.IsVCover

variable {A B : CommRingCat.{u}} {φ : A ⟶ B}

/-- **A v-cover of rings is a filtered colimit of v-covers of finite presentation** of the same
ring: if `φ : A ⟶ B` is a v-cover, then `B` is the colimit of a small filtered diagram of rings
`B i` with compatible homomorphisms `A ⟶ B i` that are v-covers of finite presentation and whose
composites with `B i ⟶ B` are `φ`. -/
theorem ind_finitePresentation (hφ : φ.hom.IsVCover) :
    MorphismProperty.ind.{u} (toMorphismProperty FinitePresentation ⊓ toMorphismProperty IsVCover)
      φ := by
  obtain ⟨I, hI, hfil, D, t, s, hs, h⟩ := CommRingCat.ind_finitePresentation φ
  refine ⟨I, hI, hfil, D, t, s, hs, fun i ↦ ⟨⟨(h i).1, ?_⟩, (h i).2⟩⟩
  refine of_comp (g := (s.app i).hom) ?_
  rwa [← CommRingCat.hom_comp, (h i).2]

/-- **A v-cover of finite presentation is a filtered colimit of v-covers of finite presentation of
finitely generated algebras.** Let `A` be an algebra over a ring `R` and let `φ : A ⟶ B` be a
v-cover of finite presentation. Then there are small filtered diagrams of rings `DA` and `DB` with
colimits `A` and `B`, and a morphism of diagrams `g : DA ⟶ DB` with colimit `φ`, such that every
`DA.obj i` is a subring of `A` that receives `R` by a homomorphism of finite type lifting the
structure map of `A`, and every `g.app i` is a v-cover of finite presentation with base change
`φ`. -/
theorem exists_isColimit_finiteType_of_finitePresentation (R : Type*) [CommRing R] [Algebra R A]
    (hφ : φ.hom.IsVCover) (hfp : φ.hom.FinitePresentation) :
    ∃ (I : Type u) (_ : SmallCategory I) (_ : IsFiltered I) (DA DB : I ⥤ CommRingCat.{u})
      (g : DA ⟶ DB) (a : DA ⟶ (Functor.const I).obj A) (b : DB ⟶ (Functor.const I).obj B),
      Nonempty (IsColimit (Cocone.mk A a)) ∧ Nonempty (IsColimit (Cocone.mk B b)) ∧
        ∀ i, IsPushout (a.app i) (g.app i) φ (b.app i) ∧ Function.Injective (a.app i).hom ∧
          (∃ r : R →+* DA.obj i, r.FiniteType ∧ (a.app i).hom.comp r = algebraMap R A) ∧
          (g.app i).hom.IsVCover ∧ (g.app i).hom.FinitePresentation := by
  let _ : Algebra A B := φ.hom.toAlgebra
  have : Algebra.FinitePresentation A B := hfp
  -- `φ` is the base change of a v-cover `K → M` of a finitely generated subalgebra `K` of `A`
  obtain ⟨K, M, _, _, hK, _, hM, ⟨e⟩⟩ := exists_subalgebra_fg_isVCover R (A := A) (B := B) hφ
  have : Algebra.FiniteType R K := (Subalgebra.fg_iff_finiteType K).mp hK
  let ε : CommRingCat.of (A ⊗[K] M) ≅ B := e.toRingEquiv.toCommRingCatIso
  have hε : CommRingCat.ofHom (algebraMap A (A ⊗[K] M)) ≫ ε.hom = φ := by
    ext x
    exact e.commutes x
  have hcB : IsColimit ((adjoinFinsetBaseChangeCocone K A M).extend ε.hom) :=
    (isColimitAdjoinFinsetBaseChangeCocone K A M).ofIsoColimit
      (Cocone.extendIso (adjoinFinsetBaseChangeCocone K A M) ε)
  -- the stages are the subalgebras `K[s]` of `A` and their base changes `K[s] ⊗[K] M`
  refine ⟨Finset A, inferInstance, inferInstance, adjoinFinsetDiagram K A,
    adjoinFinsetBaseChangeDiagram K A M, adjoinFinsetBaseChangeHom K A M,
    (adjoinFinsetCocone K A).ι, ((adjoinFinsetBaseChangeCocone K A M).extend ε.hom).ι,
    ⟨isColimitAdjoinFinsetCocone K A⟩, ⟨hcB⟩, fun s ↦ ⟨?_, Subtype.val_injective, ?_, ?_, ?_⟩⟩
  · exact (isPushout_adjoinFinsetBaseChangeHom_app K A M s).of_iso (Iso.refl _) (Iso.refl _)
      (Iso.refl _) ε ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      (hε.trans (Category.id_comp _).symm) (Category.id_comp _).symm
  · refine ⟨(algebraMap K (Algebra.adjoin K (s : Set A))).comp (algebraMap R K), ?_, ?_⟩
    · exact (finiteType_algebraMap.mpr ((Subalgebra.fg_iff_finiteType _).mp
        (Subalgebra.fg_adjoin_finset s))).comp (finiteType_algebraMap.mpr inferInstance)
    · -- The structure maps of the subalgebras `K` and `K[s]` are restrictions of that of `A`.
      rfl
  · rw [adjoinFinsetBaseChangeHom_app]
    exact isStableUnderBaseChange.tensorProduct (Algebra.adjoin K (s : Set A)) hM
  · rw [adjoinFinsetBaseChangeHom_app]
    exact (finitePresentation_algebraMap (A := Algebra.adjoin K (s : Set A))
      (B := Algebra.adjoin K (s : Set A) ⊗[K] M)).mpr inferInstance

end RingHom.IsVCover
