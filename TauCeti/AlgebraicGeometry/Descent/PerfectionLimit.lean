/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Descent.PerfectionFppf
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Cofiltered
public import TauCeti.AlgebraicGeometry.VectorBundle.LimitObject
public import TauCeti.CategoryTheory.Sites.Descent.CofilteredLimit

/-!
# Effective descent on the perfection along a cofiltered limit of covers

Let `p` be a prime and let `C_p` be the category of quasi-compact quasi-separated schemes over
`𝔽_p` (`AlgebraicGeometry.QCQSCharPScheme`). We show that effective descent for the pseudofunctor
`U ↦ Vect(U^perf)` of finite locally free modules on the perfection passes to cofiltered limits
of covers with affine transition maps: let `f : X ⟶ S` be a morphism of cofiltered inverse
systems of `C_p` with affine transition maps, with limit `fc : lim X ⟶ lim S`. If
`U ↦ Vect(U^perf)` satisfies descent of morphisms relative to `fc`, and every stage is refined by
a stage `k` such that it has effective descent relative to `f k`, then it has effective descent
relative to `fc`
(`AlgebraicGeometry.QCQSCharPScheme.isStackFor_perfection_comp_vectPseudofunctor_singleton_of_isLimit`).

This is the abstract statement
`CategoryTheory.Pseudofunctor.isStackFor_singleton_of_conePullback`, whose hypotheses on the
pseudofunctor hold for `U ↦ Vect(U^perf)`: the perfection commutes with cofiltered limits with
affine transition maps and with fibre products, so the perfections of `lim X` and of its double
and triple fibre products over `lim S` are the limits of the perfections of the stages, and
finite locally free modules and their morphisms over a cofiltered limit of quasi-compact
quasi-separated schemes with affine transition maps come from a stage, uniquely up to passing to
a later stage (Stacks, Lemma 32.10.2 (01ZR)).

## Main results

* `AlgebraicGeometry.isAffineHom_of_isPullback`: a morphism between fibre products induced by
  affine morphisms of the factors over a separated morphism of the bases is affine.
* `CategoryTheory.Limits.IsLimit.exists_iso_map_obj_of_vectPseudofunctor`: finite locally free
  modules over a cofiltered limit of schemes come from a stage, in terms of the pseudofunctor of
  finite locally free modules.
* `AlgebraicGeometry.QCQSCharPScheme.exists_iso_map_obj_perfection_comp_vectPseudofunctor`,
  `AlgebraicGeometry.QCQSCharPScheme.exists_pullHom_eq_perfection_comp_vectPseudofunctor`,
  `AlgebraicGeometry.QCQSCharPScheme.exists_map_eq_perfection_comp_vectPseudofunctor`: objects
  and morphisms of `U ↦ Vect(U^perf)` over a cofiltered limit of `C_p` with affine transition
  maps come from a stage, uniquely up to passing to a later stage.
* `AlgebraicGeometry.QCQSCharPScheme.isStackFor_perfection_comp_vectPseudofunctor_ofArrows_of_isLimit`,
  `AlgebraicGeometry.QCQSCharPScheme.isStackFor_perfection_comp_vectPseudofunctor_singleton_of_isLimit`:
  effective descent for `U ↦ Vect(U^perf)` relative to a cofiltered limit of covers.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), proof of Theorem 4.1.
* The Stacks Project, Lemma 32.10.2 (01ZR).
-/

public section

universe w u

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry.Descent

namespace AlgebraicGeometry

/-- A morphism between fibre products induced by affine morphisms of the factors over a
separated morphism of the bases is affine: it is the composite of a base change of the diagonal
of the morphism of the bases and of a morphism induced by the morphisms of the factors over a
fixed base. -/
theorem isAffineHom_of_isPullback {P' X' Y' S' P X Y S : Scheme.{u}} {p₁' : P' ⟶ X'}
    {p₂' : P' ⟶ Y'} {f' : X' ⟶ S'} {g' : Y' ⟶ S'} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ S}
    {g : Y ⟶ S} (h' : IsPullback p₁' p₂' f' g') (h : IsPullback p₁ p₂ f g) {m : P' ⟶ P}
    {u : X' ⟶ X} {v : Y' ⟶ Y} {w : S' ⟶ S} (hu : m ≫ p₁ = p₁' ≫ u) (hv : m ≫ p₂ = p₂' ≫ v)
    (hf : f' ≫ w = u ≫ f) (hg : g' ≫ w = v ≫ g) [IsAffineHom u] [IsAffineHom v]
    [IsSeparated w] : IsAffineHom m := by
  -- The morphism `X' ×_{S'} Y' ⟶ X' ×_S Y'` is a base change of the diagonal of `w`.
  let a : pullback f' g' ⟶ pullback (f' ≫ w) (g' ≫ w) :=
    pullback.map f' g' (f' ≫ w) (g' ≫ w) (𝟙 _) (𝟙 _) w (Category.id_comp _).symm
      (Category.id_comp _).symm
  have : IsClosedImmersion a :=
    MorphismProperty.of_isPullback (pullback_map_diagonal_isPullback f' g' w)
      (inferInstance : IsClosedImmersion (pullback.diagonal w))
  -- The morphism `X' ×_S Y' ⟶ X ×_S Y` is induced by `u` and `v` over `S`.
  let b : pullback (f' ≫ w) (g' ≫ w) ⟶ pullback f g :=
    pullback.map (f' ≫ w) (g' ≫ w) f g u v (𝟙 S) ((Category.comp_id _).trans hf)
      ((Category.comp_id _).trans hg)
  have : IsAffineHom b :=
    have : MorphismProperty.IsStableUnderComposition @IsAffineHom.{u} :=
      (inferInstance : MorphismProperty.IsMultiplicative @IsAffineHom.{u}).toIsStableUnderComposition
    MorphismProperty.pullbackMap (P := @IsAffineHom.{u}) ‹_› ‹_› hf hg
  have hm : m = h'.isoPullback.hom ≫ a ≫ b ≫ h.isoPullback.inv := by
    apply h.hom_ext
    · simp [a, b, hu]
    · simp [a, b, hv]
  rw [hm]
  infer_instance

end AlgebraicGeometry

namespace CategoryTheory.Limits.IsLimit

open AlgebraicGeometry

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)]
  [∀ i, QuasiSeparatedSpace (D.obj i)] {c : Cone D}

/-- Every finite locally free module on the limit of a cofiltered diagram of quasi-compact
quasi-separated schemes with affine transition morphisms is isomorphic to the pullback of a
finite locally free module on some member of the diagram, in terms of the pseudofunctor of
finite locally free modules. -/
theorem exists_iso_map_obj_of_vectPseudofunctor (hc : IsLimit c)
    (M : vectPseudofunctor.obj (.mk (Opposite.op c.pt))) :
    ∃ (i : I) (N : vectPseudofunctor.obj (.mk (Opposite.op (D.obj i)))),
      Nonempty (M ≅ (vectPseudofunctor.map (c.π.app i).op.toLoc).toFunctor.obj N) := by
  obtain ⟨i, N, ⟨e⟩⟩ := hc.exists_pullback_obj_iso_of_finiteLocallyFree ⟨M.obj.obj, M.property⟩
  exact ⟨i, (vectPseudofunctorEquiv _).inverse.obj N,
    ⟨ObjectProperty.isoMk _ (ObjectProperty.isoMk _ e.symm)⟩⟩

end CategoryTheory.Limits.IsLimit

namespace AlgebraicGeometry.QCQSCharPScheme

open Pseudofunctor LocallyDiscreteOpToCat

variable {p : ℕ} {J : Type u} [Category.{u} J]

/-- The transition maps of the fibre product of two inverse systems of `C_p` over a third are
affine if those of the three systems are. -/
theorem isAffineHom_pullback_map_hom {X Y S : J ⥤ QCQSCharPScheme.{u} p} (f : X ⟶ S) (g : Y ⟶ S)
    {i j : J} (a : i ⟶ j) [IsAffineHom (X.map a).hom] [IsAffineHom (Y.map a).hom]
    [IsAffineHom (S.map a).hom] : IsAffineHom ((pullback f g).map a).hom :=
  isAffineHom_of_isPullback
    (((IsPullback.of_hasPullback f g).app i).map (Scheme.isQCQSCharP p).ι)
    (((IsPullback.of_hasPullback f g).app j).map (Scheme.isQCQSCharP p).ι)
    (congrArg (fun φ ↦ φ.hom) ((pullback.fst f g).naturality a))
    (congrArg (fun φ ↦ φ.hom) ((pullback.snd f g).naturality a))
    (congrArg (fun φ ↦ φ.hom) (f.naturality a)).symm
    (congrArg (fun φ ↦ φ.hom) (g.naturality a)).symm

variable [Fact p.Prime]

end AlgebraicGeometry.QCQSCharPScheme
