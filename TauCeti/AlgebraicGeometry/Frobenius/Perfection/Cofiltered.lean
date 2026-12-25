/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Lift
public import TauCeti.AlgebraicGeometry.Limits.Affine.Transition
public import TauCeti.AlgebraicGeometry.Sites.VTopology.Basic

/-!
# The perfection commutes with cofiltered limits with affine transition maps

Let `p` be a prime and let `C_p` be the category of quasi-compact quasi-separated schemes over
`𝔽_p` (`AlgebraicGeometry.QCQSCharPScheme`). We show that the perfection functor `C_p ⥤ Scheme`
preserves every limit of `C_p` which is computed in schemes, that is, which the inclusion
`C_p ⥤ Scheme` preserves: the perfection of `lim Dⱼ` is the limit of the perfections of the
`Dⱼ`, in the category of all schemes. There is no condition on the shape of the diagram.

The perfection of a scheme `X` over `𝔽_p` is the limit of the Frobenius tower of `X`, so a
morphism from a scheme `T` to it is a sequence of morphisms `gₙ : T ⟶ X` such that `gₙ₊₁`
followed by the absolute Frobenius of `X` is `gₙ`. If `X` is the limit of the `Dⱼ` in schemes,
such a sequence is a family of such sequences `T ⟶ Dⱼ`, compatible with the transition maps,
that is, a compatible family of morphisms from `T` to the perfections of the `Dⱼ`.

This applies to the cofiltered diagrams of `C_p` with affine transition maps. The limit of such
a diagram in the category of schemes exists, and it is quasi-compact and quasi-separated since
its projections to the `Dⱼ` are affine; so the inclusion `C_p ⥤ Scheme` creates the limit.

## Main results

* `AlgebraicGeometry.isAffineHom_of_isPullback`: a morphism between fibre products induced by
  affine morphisms of the factors over a separated morphism of the bases is affine. So the
  transition maps of a fibre product of diagrams of `C_p` are affine
  (`AlgebraicGeometry.QCQSCharPScheme.isAffineHom_pullback_map_hom`) as soon as those of the two
  factors are and those of the base are separated.
* `AlgebraicGeometry.Scheme.isQCQSCharP_of_isLimit`: the limit of a cofiltered diagram of
  schemes with affine transition maps is quasi-compact, quasi-separated and of characteristic
  `p` as soon as one member is.
* `AlgebraicGeometry.QCQSCharPScheme.createsLimitι`: the inclusion `C_p ⥤ Scheme` creates
  cofiltered limits with affine transition maps. So these limits exist in `C_p`
  (`AlgebraicGeometry.QCQSCharPScheme.hasLimit_of_isAffineHom`), and instance search finds
  that the inclusion preserves them.
* `AlgebraicGeometry.QCQSCharPScheme.preservesLimit_perfection_of_preservesLimit_ι`: the
  perfection functor preserves every limit which the inclusion `C_p ⥤ Scheme` preserves.
* `AlgebraicGeometry.QCQSCharPScheme.preservesLimit_perfection`: the perfection functor preserves
  cofiltered limits with affine transition maps.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 3.
-/

public section

universe w' w u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- A morphism between fibre products induced by affine morphisms of the factors over a
separated morphism of the bases is affine. -/
theorem isAffineHom_of_isPullback {P' X' Y' S' P X Y S : Scheme.{u}} {p₁' : P' ⟶ X'}
    {p₂' : P' ⟶ Y'} {f' : X' ⟶ S'} {g' : Y' ⟶ S'} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ S}
    {g : Y ⟶ S} (h' : IsPullback p₁' p₂' f' g') (h : IsPullback p₁ p₂ f g) {m : P' ⟶ P}
    {u : X' ⟶ X} {v : Y' ⟶ Y} {w : S' ⟶ S} (hu : m ≫ p₁ = p₁' ≫ u) (hv : m ≫ p₂ = p₂' ≫ v)
    (hf : f' ≫ w = u ≫ f) (hg : g' ≫ w = v ≫ g) [IsAffineHom u] [IsAffineHom v]
    [IsSeparated w] : IsAffineHom m := by
  -- The morphism `X' ×_S Y' ⟶ X ×_S Y` is induced by `u` and `v` over `S`.
  let b : pullback (f' ≫ w) (g' ≫ w) ⟶ pullback f g :=
    pullback.map (f' ≫ w) (g' ≫ w) f g u v (𝟙 S) ((Category.comp_id _).trans hf)
      ((Category.comp_id _).trans hg)
  have : IsAffineHom b :=
    have : MorphismProperty.IsStableUnderComposition @IsAffineHom.{u} :=
      (inferInstance :
        MorphismProperty.IsMultiplicative @IsAffineHom.{u}).toIsStableUnderComposition
    MorphismProperty.pullbackMap (P := @IsAffineHom.{u}) ‹_› ‹_› hf hg
  -- The morphism `X' ×_{S'} Y' ⟶ X' ×_S Y'` is a base change of the diagonal of `w`, hence a
  -- closed immersion.
  have hm : m = h'.isoPullback.hom ≫ pullback.mapDesc f' g' w ≫ b ≫ h.isoPullback.inv := by
    apply h.hom_ext
    · simp [b, hu]
    · simp [b, hv]
  rw [hm]
  infer_instance

namespace Scheme

/-- The limit of a cofiltered diagram of schemes with affine transition maps is quasi-compact
and quasi-separated, and `p` vanishes in it, as soon as one member of the diagram has these
properties. -/
theorem isQCQSCharP_of_isLimit {I : Type u} [Category.{u} I] [IsCofilteredOrEmpty I]
    {D : I ⥤ Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] {c : Cone D}
    (hc : IsLimit c) {p : ℕ} (i : I) (hD : isQCQSCharP p (D.obj i)) : isQCQSCharP p c.pt :=
  have := TauCeti.AlgebraicGeometry.Scheme.isAffineHom_π_app hc i
  hD.of_hom (c.π.app i)

end Scheme

namespace QCQSCharPScheme

variable {p : ℕ}

section Inclusion

variable {J : Type u} [Category.{u} J] (D : J ⥤ QCQSCharPScheme.{u} p)

/-- A transition map of the diagram of schemes underlying a diagram of `C_p` is affine if the
underlying morphism of schemes of the transition map of the diagram of `C_p` is. -/
instance isAffineHom_comp_ι_map {i j : J} (f : i ⟶ j) [IsAffineHom (D.map f).hom] :
    IsAffineHom ((D ⋙ (Scheme.isQCQSCharP p).ι).map f) :=
  inferInstanceAs (IsAffineHom (D.map f).hom)

variable [IsCofiltered J] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f).hom]

/-- The inclusion of `C_p` in schemes creates cofiltered limits with affine transition maps. -/
noncomputable instance createsLimitι : CreatesLimit D (Scheme.isQCQSCharP p).ι :=
  createsLimitFullSubcategoryInclusion D
    (Scheme.isQCQSCharP_of_isLimit (limit.isLimit _) IsCofiltered.nonempty.some
      (D.obj _).property)

/-- A cofiltered diagram of `C_p` with affine transition maps has a limit in `C_p`. -/
instance hasLimit_of_isAffineHom : HasLimit D :=
  hasLimit_of_created D (Scheme.isQCQSCharP p).ι

end Inclusion

/-- The transition maps of the fibre product of two inverse systems of `C_p` over a third are
affine if those of the two systems are affine and those of the third are separated. -/
instance isAffineHom_pullback_map_hom {J : Type w} [Category.{w'} J]
    {X Y S : J ⥤ QCQSCharPScheme.{u} p} (f : X ⟶ S) (g : Y ⟶ S)
    {i j : J} (a : i ⟶ j) [IsAffineHom (X.map a).hom] [IsAffineHom (Y.map a).hom]
    [IsSeparated (S.map a).hom] : IsAffineHom ((pullback f g).map a).hom :=
  isAffineHom_of_isPullback
    (((IsPullback.of_hasPullback f g).app i).map (Scheme.isQCQSCharP p).ι)
    (((IsPullback.of_hasPullback f g).app j).map (Scheme.isQCQSCharP p).ι)
    (congrArg (fun φ ↦ φ.hom) ((pullback.fst f g).naturality a))
    (congrArg (fun φ ↦ φ.hom) ((pullback.snd f g).naturality a))
    (congrArg (fun φ ↦ φ.hom) (f.naturality a)).symm
    (congrArg (fun φ ↦ φ.hom) (g.naturality a)).symm

variable [Fact p.Prime]

section Diagram

variable {J : Type w} [Category.{w'} J] (D : J ⥤ QCQSCharPScheme.{u} p)

/-- A transition map of the diagram of perfections of a diagram of `C_p` is affine if the
transition map of the diagram of `C_p` is. -/
instance isAffineHom_comp_perfection_map {i j : J} (f : i ⟶ j) [IsAffineHom (D.map f).hom] :
    IsAffineHom ((D ⋙ perfection p).map f) :=
  inferInstanceAs (IsAffineHom ((perfection p).map (D.map f)))

/-- The members of the diagram of perfections of a diagram of `C_p` are quasi-compact. -/
instance compactSpace_comp_perfection_obj (j : J) : CompactSpace ↥((D ⋙ perfection p).obj j) :=
  inferInstanceAs (CompactSpace ↥((perfection p).obj (D.obj j)))

/-- The members of the diagram of perfections of a diagram of `C_p` are quasi-separated. -/
instance quasiSeparatedSpace_comp_perfection_obj (j : J) :
    QuasiSeparatedSpace ↥((D ⋙ perfection p).obj j) :=
  inferInstanceAs (QuasiSeparatedSpace ↥((perfection p).obj (D.obj j)))

end Diagram

section Family

/-! Throughout this section `c` is a cone over a diagram `D` of `C_p` which is a limit cone in
schemes, and `π` is a family of morphisms from a scheme `T` to the perfections of the members of
`D`, compatible with the perfections of the transition maps. -/

variable {J : Type w} [Category.{w'} J] {D : J ⥤ QCQSCharPScheme.{u} p} {c : Cone D}
  (hc : IsLimit ((Scheme.isQCQSCharP p).ι.mapCone c)) {T : Scheme.{u}}
  (π : ∀ j, T ⟶ (D.obj j).obj.perfection p (D.obj j).natCast_eq_zero)
  (hπ : ∀ {i j} (f : i ⟶ j), π i ≫ (D.map f).hom.perfection p (D.obj i).natCast_eq_zero
    (D.obj j).natCast_eq_zero = π j)

/-- The cone over the diagram of schemes underlying `D` whose projections are the morphisms
`π j` followed by the projections from the perfections of the members of `D` to the `n`-th
stages of their Frobenius towers. -/
private noncomputable def stageCone (n : ℕ) : Cone (D ⋙ (Scheme.isQCQSCharP p).ι) where
  pt := T
  π :=
    { app j := π j ≫ (D.obj j).obj.fromPerfectionStage p (D.obj j).natCast_eq_zero n
      naturality i j f := by
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Functor.comp_obj,
          Functor.comp_map, ObjectProperty.ι_obj, ObjectProperty.ι_map]
        rw [Category.id_comp, ← hπ f, Category.assoc, Category.assoc,
          Scheme.Hom.perfection_fromPerfectionStage] }

/-- The morphism from `T` to the limit of `D` induced by the morphisms `π j` followed by the
projections from the perfections of the members of `D` to the `n`-th stages of their Frobenius
towers. -/
private noncomputable def stageLift (n : ℕ) : T ⟶ c.pt.obj :=
  hc.lift (stageCone π hπ n)

@[reassoc]
private theorem stageLift_comp (n : ℕ) (j : J) :
    stageLift hc π hπ n ≫ (c.π.app j).hom =
      π j ≫ (D.obj j).obj.fromPerfectionStage p (D.obj j).natCast_eq_zero n := by
  simpa [stageLift, stageCone] using hc.fac (stageCone π hπ n) j

private theorem stageLift_succ_frobenius (n : ℕ) :
    stageLift hc π hπ (n + 1) ≫ c.pt.obj.frobenius p c.pt.natCast_eq_zero =
      stageLift hc π hπ n := by
  refine hc.hom_ext fun j ↦ ?_
  rw [Functor.mapCone_π_app, ObjectProperty.ι_map, Category.assoc,
    Scheme.frobenius_naturality _ (D.obj j).natCast_eq_zero, stageLift_comp_assoc,
    stageLift_comp, Scheme.fromPerfectionStage_succ_comp_frobenius]

include hc hπ in
/-- A compatible family of morphisms from a scheme `T` to the perfections of the members of `D`
is induced by a unique morphism from `T` to the perfection of the limit of `D`. -/
private theorem existsUnique_comp_perfection :
    ∃! m : T ⟶ c.pt.obj.perfection p c.pt.natCast_eq_zero, ∀ j,
      m ≫ (c.π.app j).hom.perfection p c.pt.natCast_eq_zero (D.obj j).natCast_eq_zero =
        π j := by
  refine ⟨Scheme.perfectionLift (stageLift hc π hπ) (stageLift_succ_frobenius hc π hπ),
    fun j ↦ ?_, fun m hm ↦ ?_⟩ <;>
    refine Scheme.perfection_hom_ext_of_fromPerfectionStage fun n ↦ ?_
  · rw [Category.assoc, Scheme.Hom.perfection_fromPerfectionStage p (X := c.pt.obj),
      Scheme.perfectionLift_fromPerfectionStage_assoc, stageLift_comp]
  · rw [Scheme.perfectionLift_fromPerfectionStage]
    refine hc.hom_ext fun j ↦ ?_
    rw [Functor.mapCone_π_app, ObjectProperty.ι_map, stageLift_comp, ← hm j, Category.assoc,
      Category.assoc, Scheme.Hom.perfection_fromPerfectionStage p (X := c.pt.obj)]

end Family

/-- **The perfection of a limit is the limit of the perfections.** The perfection functor from
the category `C_p` of quasi-compact quasi-separated schemes over `𝔽_p` to schemes preserves the
limit of a diagram of `C_p`, of any shape, as soon as the inclusion of `C_p` in schemes
preserves it. -/
theorem preservesLimit_perfection_of_preservesLimit_ι {J : Type w} [Category.{w'} J]
    (D : J ⥤ QCQSCharPScheme.{u} p) [PreservesLimit D (Scheme.isQCQSCharP p).ι] :
    PreservesLimit D (perfection p) where
  -- A cone `s` over `D ⋙ perfection p` is, by definition of the functor `perfection p`, a
  -- compatible family of morphisms from `s.pt` to the perfections of the members of `D`.
  preserves hc := ⟨IsLimit.ofExistsUnique fun s ↦
    existsUnique_comp_perfection (isLimitOfPreserves _ hc) (fun j ↦ s.π.app j) fun f ↦ s.w f⟩

/-- **The perfection commutes with cofiltered limits with affine transition maps.** The
perfection functor from the category `C_p` of quasi-compact quasi-separated schemes over `𝔽_p`
to schemes preserves the limit of every cofiltered diagram with affine transition maps. -/
instance preservesLimit_perfection {J : Type u} [Category.{u} J] [IsCofiltered J]
    (D : J ⥤ QCQSCharPScheme.{u} p) [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f).hom] :
    PreservesLimit D (perfection p) :=
  preservesLimit_perfection_of_preservesLimit_ι D

end QCQSCharPScheme

end AlgebraicGeometry
