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
of covers with affine transition maps. Let `f a : X a ⟶ S` be a finite family of morphisms of
cofiltered inverse systems of `C_p`, the transition maps of the `X a` being affine and those of
`S` separated, and let `fc a : lim (X a) ⟶ lim S` be the family of the limits. If
`U ↦ Vect(U^perf)` satisfies descent of morphisms relative to the family `fc`, and every stage is
refined by a stage `k` such that descent data relative to the family `(f a).app k` are effective,
then it has effective descent relative to the family `fc`
(`AlgebraicGeometry.QCQSCharPScheme.isStackFor_perfection_comp_vectPseudofunctor_ofArrows_of_isLimit`,
and
`AlgebraicGeometry.QCQSCharPScheme.isStackFor_perfection_comp_vectPseudofunctor_singleton_of_isLimit`
for a single morphism of inverse systems).

This is the abstract statement
`CategoryTheory.Pseudofunctor.isStackFor_ofArrows_of_conePullback`, whose hypotheses on the
pseudofunctor hold for `U ↦ Vect(U^perf)`: the double and triple fibre products of the limits
are the limits of the fibre products of the stages, whose transition maps are again affine; the
perfection commutes with cofiltered limits with affine transition maps, so the perfections of
these limits are the limits of the perfections of the stages; and finite locally free modules and
their morphisms over a cofiltered limit of quasi-compact quasi-separated schemes with affine
transition maps come from a stage, uniquely up to passing to a later stage (Stacks,
Lemma 32.10.2 (01ZR)).

## Main results

* `AlgebraicGeometry.isAffineHom_of_isPullback`: a morphism between fibre products induced by
  affine morphisms of the factors over a separated morphism of the bases is affine.
* `CategoryTheory.Limits.IsLimit.exists_iso_map_obj_of_vectPseudofunctor`: finite locally free
  modules over a cofiltered limit of schemes come from a stage, in terms of the pseudofunctor of
  finite locally free modules.
* `CategoryTheory.Limits.IsLimit.exists_iso_map_obj_of_perfection_comp_vectPseudofunctor`,
  `CategoryTheory.Limits.IsLimit.exists_pullHom_eq_of_perfection_comp_vectPseudofunctor`,
  `CategoryTheory.Limits.IsLimit.exists_map_eq_of_perfection_comp_vectPseudofunctor`: objects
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

universe w' w u

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry.Descent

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

variable {p : ℕ} {J : Type w} [Category.{w'} J]

/-- The transition maps of the fibre product of two inverse systems of `C_p` over a third are
affine if those of the two systems are affine and those of the third are separated. -/
instance isAffineHom_pullback_map_hom {X Y S : J ⥤ QCQSCharPScheme.{u} p} (f : X ⟶ S) (g : Y ⟶ S)
    {i j : J} (a : i ⟶ j) [IsAffineHom (X.map a).hom] [IsAffineHom (Y.map a).hom]
    [IsSeparated (S.map a).hom] : IsAffineHom ((pullback f g).map a).hom :=
  isAffineHom_of_isPullback
    (((IsPullback.of_hasPullback f g).app i).map (Scheme.isQCQSCharP p).ι)
    (((IsPullback.of_hasPullback f g).app j).map (Scheme.isQCQSCharP p).ι)
    (congrArg (fun φ ↦ φ.hom) ((pullback.fst f g).naturality a))
    (congrArg (fun φ ↦ φ.hom) ((pullback.snd f g).naturality a))
    (congrArg (fun φ ↦ φ.hom) (f.naturality a)).symm
    (congrArg (fun φ ↦ φ.hom) (g.naturality a)).symm

variable [Fact p.Prime] (D : J ⥤ QCQSCharPScheme.{u} p)

/-- The perfection functor of `C_p` preserves affine morphisms. -/
instance isAffineHom_perfection_map {X Y : QCQSCharPScheme.{u} p} (f : X ⟶ Y)
    [IsAffineHom f.hom] : IsAffineHom ((perfection p).map f) :=
  inferInstanceAs (IsAffineHom (f.hom.perfection p X.natCast_eq_zero Y.natCast_eq_zero))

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

end AlgebraicGeometry.QCQSCharPScheme

namespace CategoryTheory.Limits.IsLimit

/-! ### Objects and morphisms over a limit come from a stage

Throughout this section `c` is a cone over a cofiltered diagram `D` of `C_p` with affine
transition maps, assumed to be a limit cone in each statement. Its image under the perfection
functor is then a limit cone of schemes, to which the statements for finite locally free modules
apply. -/

open AlgebraicGeometry QCQSCharPScheme Pseudofunctor LocallyDiscreteOpToCat

variable {p : ℕ} [Fact p.Prime] {J : Type u} [Category.{u} J] [IsCofiltered J]
  {D : J ⥤ QCQSCharPScheme.{u} p} [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f).hom] {c : Cone D}

/-- Every object of `U ↦ Vect(U^perf)` over the limit of a cofiltered diagram of `C_p` with
affine transition maps is isomorphic to the pullback of an object over a member of the
diagram. -/
theorem exists_iso_map_obj_of_perfection_comp_vectPseudofunctor (hc : IsLimit c)
    (M : ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).obj
      (.mk (Opposite.op c.pt))) :
    ∃ (j : J) (N : ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).obj
        (.mk (Opposite.op (D.obj j)))),
      Nonempty (M ≅ (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).map
        (c.π.app j).op.toLoc).toFunctor.obj N) :=
  (isLimitOfPreserves (perfection p) hc).exists_iso_map_obj_of_vectPseudofunctor M

/-- Two morphisms of `U ↦ Vect(U^perf)` over a member of a cofiltered diagram of `C_p` with
affine transition maps whose pullbacks to the limit agree have equal pullbacks to a later
member. -/
theorem exists_map_eq_of_perfection_comp_vectPseudofunctor (hc : IsLimit c) {j : J}
    {M N : ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).obj
      (.mk (Opposite.op (D.obj j)))} {φ ψ : M ⟶ N}
    (h : (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).map
        (c.π.app j).op.toLoc).toFunctor.map φ =
      (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).map
        (c.π.app j).op.toLoc).toFunctor.map ψ) :
    ∃ (j' : J) (g : j' ⟶ j),
      (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).map
        (D.map g).op.toLoc).toFunctor.map φ =
      (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).map
        (D.map g).op.toLoc).toFunctor.map ψ :=
  (isLimitOfPreserves (perfection p) hc).exists_map_eq_of_vectPseudofunctor h

/-- Every morphism of `U ↦ Vect(U^perf)` between the pullbacks to the limit of a cofiltered
diagram of `C_p` with affine transition maps of objects over a member of the diagram is the
pullback of a morphism over a later member. -/
theorem exists_pullHom_eq_of_perfection_comp_vectPseudofunctor (hc : IsLimit c) {j : J}
    (M N : ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).obj
      (.mk (Opposite.op (D.obj j))))
    (α : (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).map
        (c.π.app j).op.toLoc).toFunctor.obj M ⟶
      (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).map
        (c.π.app j).op.toLoc).toFunctor.obj N) :
    ∃ (j' : J) (g : j' ⟶ j)
      (β : (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).map
          (D.map g).op.toLoc).toFunctor.obj M ⟶
        (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).map
          (D.map g).op.toLoc).toFunctor.obj N),
      pullHom β (c.π.app j') (c.π.app j) (c.π.app j) (c.w g) (c.w g) = α := by
  obtain ⟨j', g, β, hβ⟩ :=
    (isLimitOfPreserves (perfection p) hc).exists_pullHom_eq_of_vectPseudofunctor M N α
  exact ⟨j', g, β, (pullHom_toPseudofunctor_comp (F := vectPseudofunctor) (perfection p) β
    (c.π.app j') (c.π.app j) (c.π.app j) (c.w g) (c.w g)).trans hβ⟩

end CategoryTheory.Limits.IsLimit

namespace AlgebraicGeometry.QCQSCharPScheme

/-! ### Effective descent along a limit of covers -/

open Pseudofunctor

variable {p : ℕ} [Fact p.Prime] {J : Type u} [Category.{u} J] [IsCofiltered J]
  {S : J ⥤ QCQSCharPScheme.{u} p} [∀ {i j} (a : i ⟶ j), IsSeparated (S.map a).hom] {cS : Cone S}

/-- **Effective descent on the perfection along a cofiltered limit of covers.** Let
`f a : X a ⟶ S` be a finite family of morphisms of cofiltered inverse systems of `C_p`, the
transition maps of the `X a` being affine and those of `S` separated, and let `fc a` be the
induced morphisms between the limits. If `U ↦ Vect(U^perf)` satisfies descent of morphisms
relative to the family `fc`, and every stage is refined by a stage `k` such that descent data
relative to the family `(f a).app k` are effective, then it has effective descent relative to the
family `fc`. -/
theorem isStackFor_perfection_comp_vectPseudofunctor_ofArrows_of_isLimit {ι : Type w} [Finite ι]
    {X : ι → J ⥤ QCQSCharPScheme.{u} p} [∀ b {i j} (a : i ⟶ j), IsAffineHom ((X b).map a).hom]
    {cX : ∀ a, Cone (X a)} (hS : IsLimit cS) (hX : ∀ a, IsLimit (cX a)) (f : ∀ a, X a ⟶ S)
    (fc : ∀ a, (cX a).pt ⟶ cS.pt)
    (hf : ∀ a j, (cX a).π.app j ≫ (f a).app j = fc a ≫ cS.π.app j)
    (hpre : ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).IsPrestackFor
      (Presieve.ofArrows _ fc))
    (heff : ∀ j : J, ∃ (k : J) (_ : k ⟶ j),
      (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).toDescentData
        fun a ↦ (f a).app k).EssSurj) :
    ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).IsStackFor
      (Presieve.ofArrows _ fc) := by
  -- The double and triple fibre products of the limits are the limits of those of the stages.
  have hP (a b : ι) : IsLimit (conePullback (hf a) (hf b)) :=
    isLimitConePullback (hf a) (hf b) (hX a) (hX b) hS
  exact isStackFor_ofArrows_of_conePullback f fc hf hpre
    (fun a ↦ (hX a).exists_iso_map_obj_of_perfection_comp_vectPseudofunctor)
    (fun a b _ ↦ (hP a b).exists_pullHom_eq_of_perfection_comp_vectPseudofunctor)
    (fun a _ _ _ _ _ ↦ (hX a).exists_map_eq_of_perfection_comp_vectPseudofunctor)
    (fun a b c _ _ _ _ _ ↦ (isLimitConePullback _ _ (hP a b) (hP b c)
      (hX b)).exists_map_eq_of_perfection_comp_vectPseudofunctor) heff

/-- **Effective descent on the perfection along a cofiltered limit of covers**, for a single
morphism `f : X ⟶ S` of cofiltered inverse systems of `C_p`, the transition maps of `X` being
affine and those of `S` separated, with limit `fc`: if `U ↦ Vect(U^perf)` satisfies descent of
morphisms relative to `fc`, and every stage is refined by a stage `k` such that it has effective
descent relative to `f.app k`, then it has effective descent relative to `fc`. -/
theorem isStackFor_perfection_comp_vectPseudofunctor_singleton_of_isLimit
    {X : J ⥤ QCQSCharPScheme.{u} p} [∀ {i j} (a : i ⟶ j), IsAffineHom (X.map a).hom]
    {cX : Cone X} (hS : IsLimit cS) (hX : IsLimit cX) (f : X ⟶ S) (fc : cX.pt ⟶ cS.pt)
    (hf : ∀ j, cX.π.app j ≫ f.app j = fc ≫ cS.π.app j)
    (hpre : ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).IsPrestackFor
      (Presieve.singleton fc))
    (heff : ∀ j : J, ∃ (k : J) (_ : k ⟶ j),
      ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).IsStackFor
        (Presieve.singleton (f.app k))) :
    ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).IsStackFor
      (Presieve.singleton fc) := by
  rw [← Presieve.ofArrows_pUnit.{0}] at hpre ⊢
  refine isStackFor_perfection_comp_vectPseudofunctor_ofArrows_of_isLimit hS (fun _ ↦ hX)
    (fun _ : PUnit.{1} ↦ f) (fun _ ↦ fc) (fun _ ↦ hf) hpre fun j ↦ ?_
  obtain ⟨k, g, hk⟩ := heff j
  rw [← Presieve.ofArrows_pUnit.{0}, isStackFor_ofArrows_iff] at hk
  exact ⟨k, g, inferInstance⟩

end AlgebraicGeometry.QCQSCharPScheme
