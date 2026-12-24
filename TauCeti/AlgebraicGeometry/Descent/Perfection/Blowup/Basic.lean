/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.PerfectionFppf
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import TauCeti.AlgebraicGeometry.Morphisms.AbstractBlowupSquare
public import TauCeti.CategoryTheory.Sites.Descent.Pair
import TauCeti.AlgebraicGeometry.Blowup.Ample
import TauCeti.AlgebraicGeometry.Descent.Perfection.Blowup.Local
import TauCeti.CategoryTheory.Sites.Descent.LocalEssImage
import TauCeti.CategoryTheory.Sites.Descent.Section

/-!
# Effective descent of vector bundles on perfections for a blowup and its centre

Let `p` be a prime and `C_p` the category of quasi-compact quasi-separated schemes over `𝔽_p`
(`AlgebraicGeometry.QCQSCharPScheme`). This file proves that the pseudofunctor `U ↦ Vect(U^perf)`
of finite locally free modules on the perfection has effective descent relative to the pair
consisting of the blowup `Bl_I(S) ⟶ S` of a Noetherian scheme `S` of `C_p` along an ideal sheaf
`I` and of its centre `V(I) ⟶ S`: a vector bundle on `S^perf` is the same as a vector bundle on
`Bl_I(S)^perf` and one on `V(I)^perf` with compatible identifications of their pullbacks to the
perfections of the fibre products over `S`.

There is no condition on `I`. If `I` is nilpotent then the blowup is empty, and the statement is
that vector bundles on `S^perf` and on `V(I)^perf` are the same; if `I` is the unit ideal then the
centre is empty and the blowup is an isomorphism. The blowup need not be birational.

The result is proved for every abstract blowup square
```
E -----> X
|        |
|        f
v        v
Z --j--> S
```
of `C_p` with `S` locally Noetherian whose exceptional divisor `E` is the closed subscheme of an
effective Cartier ideal sheaf on `X` with class relatively ample for `f`. For the blowup this
ideal sheaf is the inverse image of `I`.

## Outline of the proof

The pair `{f, j}` is a covering for the v-topology and `U ↦ Vect(U^perf)` is a prestack for the
v-topology, so passing to descent data relative to `{f, j}` is fully faithful, and it remains to
show that every descent datum `D` is effective. As vector bundles on perfections satisfy Zariski
descent, this can be checked locally on `S`
(`CategoryTheory.Pseudofunctor.DescentData.essImage_toDescentData_of_pullback`). Near a point of
the centre it is the main theorem of
`TauCeti.AlgebraicGeometry.Descent.Perfection.Blowup.Local`. Over the complement of the centre
`f` is an isomorphism, so the covering has a section there and the restriction of `D` is effective
for formal reasons
(`CategoryTheory.Pseudofunctor.DescentData.essImage_toDescentData_pullFunctor_obj_of_comp_eq`).

## Main results

All are in the namespace `AlgebraicGeometry.QCQSCharPScheme`.

* `isStackFor_perfection_comp_vectPseudofunctor_of_isAbstractBlowupSquare`: effective descent for
  the pair `{f, j}` of an abstract blowup square whose exceptional divisor is effective Cartier
  and relatively ample.
* `isStackFor_perfection_comp_vectPseudofunctor_blowupToBase`: effective descent for the blowup of
  a locally Noetherian scheme of `C_p` along an ideal sheaf together with its centre.
* `isStackFor_perfection_comp_vectPseudofunctor_blowupToBase_specMap`: the case of
  `Bl_I(Spec R) ⟶ Spec R` and `Spec (R ⧸ I) ⟶ Spec R`, for an ideal `I` of a Noetherian ring `R`
  in which `p` vanishes.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*,
  Invent. Math. 209 (2017), Section 4, Theorem 4.1, for descent of vector bundles on perfect
  schemes for the v-topology.
-/

public section

universe u

open CategoryTheory Limits WalkingPair
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent

namespace AlgebraicGeometry.QCQSCharPScheme

open Pseudofunctor Scheme IdealSheafData

variable {p : ℕ} [Fact p.Prime] {S : QCQSCharPScheme.{u} p} [IsLocallyNoetherian S.obj]

section AbstractBlowupSquare

variable {X Z : QCQSCharPScheme.{u} p} {f : X ⟶ S} {j : Z ⟶ S} {J : X.obj.IdealSheafData}
  (hJ : J.IsEffectiveCartier)
  (hA : (LineBundleClass.mk hJ.toInvertibleSheaf).IsRelativelyAmple f.hom)
  {q : J.subscheme ⟶ Z.obj} (h : IsAbstractBlowupSquare J.subschemeι q f.hom j.hom)

include hJ hA h in
/-- Every point `s` of `S` has an open neighbourhood `U` such that the base change of a given
descent datum along every morphism to `S` with image in `U` is effective. For `s` in the centre
this is the theorem on descent data near the centre, and otherwise `U` is the complement of the
centre, over which `f` is an isomorphism. -/
private theorem exists_opens_essImage_toDescentData_pullback
    (D : ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).DescentData (pairArrows f j))
    (s : S.obj) :
    ∃ U : S.obj.Opens, s ∈ U ∧ ∀ ⦃T : QCQSCharPScheme.{u} p⦄ (v : T ⟶ S),
      Set.range v.hom ⊆ U →
        (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).toDescentData
          fun i ↦ pullback.snd (pairArrows f j i) v).essImage
            ((DescentData.pullFunctor ((perfection p).op.toPseudofunctor.comp vectPseudofunctor)
              (p := v) (p' := fun i ↦ pullback.fst (pairArrows f j i) v)
                fun _ ↦ pullback.condition).obj D) := by
  by_cases hs : s ∈ Set.range j.hom
  · obtain ⟨z, rfl⟩ := hs
    obtain ⟨U, hzU, hU⟩ :=
      exists_opens_essImage_toDescentData_pullFunctor_obj_of_isAbstractBlowupSquare.{0, u}
        hJ hA h D z
    exact ⟨U, hzU, fun T v hv ↦ hU v hv _ _⟩
  · have := h.isClosedImmersion
    refine ⟨⟨(Set.range j.hom)ᶜ, j.hom.isClosedEmbedding.isClosed_range.isOpen_compl⟩, hs,
      fun T v hv ↦ ?_⟩
    -- The base change of `f` along `v` is an isomorphism, so `v` factors through `f`.
    have : IsIso (pullback.snd f.hom v.hom) := by
      rw [← Hom.isoLocus_eq_top_iff, eq_top_iff]
      exact fun t _ ↦ f.hom.preimage_isoLocus_le_of_isPullback (.flip (.of_hasPullback _ _))
        (h.compl_range_subset_isoLocus (hv ⟨t, rfl⟩))
    exact DescentData.essImage_toDescentData_pullFunctor_obj_of_comp_eq D (i := left)
      (ObjectProperty.homMk (inv (pullback.snd f.hom v.hom) ≫ pullback.fst f.hom v.hom))
      (ObjectProperty.hom_ext _ (by simp [pullback.condition])) _

include hJ hA h in
/-- **Effective descent for abstract blowup squares with ample exceptional divisor.** Consider an
abstract blowup square of quasi-compact quasi-separated schemes over `𝔽_p`, with `f : X ⟶ S`
proper, `S` locally Noetherian and `j : Z ⟶ S` the closed immersion of the centre, whose
exceptional divisor is the closed subscheme of an effective Cartier ideal sheaf `J` on `X` with
relatively ample class. Then the pseudofunctor `U ↦ Vect(U^perf)` of finite locally free modules
on the perfection has effective descent relative to the pair `{f, j}`. -/
theorem isStackFor_perfection_comp_vectPseudofunctor_of_isAbstractBlowupSquare :
    ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).IsStackFor
      (.ofArrows _ (pairArrows f j)) := by
  have hfj : Sieve.ofArrows _ (pairArrows f j) ∈ vTopology p S :=
    IsAbstractBlowupSquare.ofArrows_pairArrows_mem_vTopology
      (E := ⟨J.subscheme, X.property.of_hom J.subschemeι⟩)
      (e := ObjectProperty.homMk J.subschemeι) (q := ObjectProperty.homMk q) h
  have hff := ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).fullyFaithfulToDescentData
    _ hfj
  refine (isStackFor_ofArrows_iff _ _).2
    { faithful := hff.faithful, full := hff.full, essSurj := ⟨fun D ↦ ?_⟩ }
  choose U hsU hU using exists_opens_essImage_toDescentData_pullback hJ hA h D
  -- Affine opens contained in the opens `U s` form a Zariski covering of `S`.
  have hW' (s : S.obj) : ∃ W : S.obj.Opens, IsAffineOpen W ∧ s ∈ W ∧ W ≤ U s :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.1 S.obj.isBasis_affineOpens (hsU s)
  choose W hW hsW hWU using hW'
  have (s : S.obj) : CompactSpace (W s).toScheme :=
    isCompact_iff_compactSpace.mp (IsAffineOpen.isCompact (hW s))
  let v (s : S.obj) :
      (⟨(W s).toScheme, S.property.of_hom_of_compactSpace (W s).ι⟩ : QCQSCharPScheme.{u} p) ⟶ S :=
    ObjectProperty.homMk (W s).ι
  have hv : Presieve.ofArrows _ v ∈ zariskiPrecoverage p S :=
    ofArrows_mem_zariskiPrecoverage_iff.2 ⟨fun s ↦ ⟨s, (W s).range_ι ▸ hsW s⟩,
      fun s ↦ inferInstanceAs (IsOpenImmersion (W s).ι)⟩
  exact DescentData.essImage_toDescentData_of_pullback (J := vTopology p) hfj
    (zariskiTopology_le_vTopology S (Precoverage.generate_mem_toGrothendieck hv))
    (isStackFor_perfection_comp_of_mem_zariskiPrecoverage vectPseudofunctor hv) D
    fun s ↦ hU s (v s) ((W s).range_ι.trans_subset (hWU s))

end AbstractBlowupSquare

/-- **Effective descent for a blowup and its centre.** Let `S` be a locally Noetherian
quasi-compact quasi-separated scheme over `𝔽_p` and let `I` be an ideal sheaf on `S`. Then the
pseudofunctor `U ↦ Vect(U^perf)` of finite locally free modules on the perfection has effective
descent relative to the pair consisting of the blowup `Bl_I(S) ⟶ S` and the centre. The centre is
given by any closed immersion `j` with ideal sheaf `I`, for instance `I.subschemeι`. -/
theorem isStackFor_perfection_comp_vectPseudofunctor_blowupToBase {Z : QCQSCharPScheme.{u} p}
    {I : S.obj.IdealSheafData} (j : Z ⟶ S) [IsClosedImmersion j.hom] (hj : j.hom.ker = I) :
    ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).IsStackFor (.ofArrows _
      (pairArrows
        (ObjectProperty.homMk I.blowupToBase :
          (⟨I.blowup, S.property.of_hom I.blowupToBase⟩ : QCQSCharPScheme.{u} p) ⟶ S) j)) := by
  subst hj
  -- The closed immersion `j` is the inclusion of the closed subscheme of its ideal sheaf, up to
  -- an isomorphism.
  have hι : inv j.hom.toImage ≫ j.hom = j.hom.ker.subschemeι := by
    rw [IsIso.inv_comp_eq, Hom.toImage_imageι]
  have hE := (j.hom.ker.isPullback_comap_subschemeι j.hom.ker.blowupToBase).paste_vert
    (.of_vert_isIso ⟨(Category.comp_id _).trans hι.symm⟩ :
      IsPullback j.hom.ker.subschemeι (inv j.hom.toImage) (𝟙 _) j.hom)
  rw [Category.comp_id] at hE
  refine isStackFor_perfection_comp_vectPseudofunctor_of_isAbstractBlowupSquare
    j.hom.ker.isEffectiveCartier_comap_blowupToBase
    (j.hom.ker.isRelativelyAmple_comap_blowupToBase_iff.2 inferInstance)
    (j.hom.ker.isAbstractBlowupSquare_blowup.of_range_subset hE ?_)
  rw [← hι, Hom.comp_base, TopCat.coe_comp]
  exact Set.range_comp_subset_range _ _

/-- **Effective descent for the blowup of a Noetherian ring in an ideal.** Let `R` be a Noetherian
ring in which the prime `p` vanishes and let `I` be an ideal of `R`. Then the pseudofunctor
`U ↦ Vect(U^perf)` of finite locally free modules on the perfection has effective descent relative
to the pair consisting of the blowup `Bl_I(Spec R) ⟶ Spec R` and `Spec (R ⧸ I) ⟶ Spec R`. -/
theorem isStackFor_perfection_comp_vectPseudofunctor_blowupToBase_specMap (R : Type u) [CommRing R]
    [IsNoetherianRing R] (I : Ideal R) (hR : (p : R) = 0) (hI : (p : R ⧸ I) = 0) :
    ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).IsStackFor (.ofArrows _
      (pairArrows
        (ObjectProperty.homMk (ofIdealTop (I.map (ΓSpecIso (.of R)).inv.hom)).blowupToBase :
          (⟨_, (spec (.of R) hR).property.of_hom (blowupToBase _)⟩ : QCQSCharPScheme.{u} p) ⟶
            spec (.of R) hR)
        (specMap (CommRingCat.ofHom (Ideal.Quotient.mk I)) hR hI))) := by
  have : IsLocallyNoetherian (spec (.of R) hR).obj :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of R)))
  have : IsClosedImmersion (specMap (CommRingCat.ofHom (Ideal.Quotient.mk I)) hR hI).hom :=
    .spec_of_surjective _ Ideal.Quotient.mk_surjective
  refine isStackFor_perfection_comp_vectPseudofunctor_blowupToBase
    (specMap (CommRingCat.ofHom (Ideal.Quotient.mk I)) hR hI) ?_
  exact (Hom.ker_Spec_map _).trans (by rw [CommRingCat.hom_ofHom, Ideal.mk_ker])

end AlgebraicGeometry.QCQSCharPScheme
