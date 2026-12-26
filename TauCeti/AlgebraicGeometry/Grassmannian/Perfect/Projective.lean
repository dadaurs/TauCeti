/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.RingTheory.Perfect.PointModule.UniversalQuotient

import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.ExteriorPower
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Gluing
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Pullback
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.VectorBundle
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.LineBundle
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Points
import TauCeti.AlgebraicGeometry.Grassmannian.Perfect.Functor
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Ample
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Smooth
import TauCeti.AlgebraicGeometry.LineBundle.Perfection.Picard
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import TauCeti.AlgebraicGeometry.VectorBundle.Perfection
import TauCeti.RingTheory.Perfect.PointModule.PullbackExteriorPower

/-!
# Quotients of a vector bundle on the perfection of a projective scheme

Let `F` be a functor on perfect rings which is represented by the perfection `X^perf` of a
projective scheme `X`, and `M` a vector bundle on `F` (`TauCeti.PointModule.IsVectorBundle`). Then
the functor `F'` of quotients of `M` of rank `r` is again represented by the perfection of a
projective scheme `X'`, which can be taken smooth if `X` is smooth. If `P` is the line bundle on
`X'^perf` which corresponds to the determinant of the universal quotient, `g : X'^perf ⟶ X^perf` the
projection and `a` an ample class on `X^perf`, then the class of `P` becomes ample after
multiplication by a positive power of `g^* a`.

Iterating this, one obtains smooth projective models of the Demazure resolutions of the Schubert
varieties in the Witt vector affine Grassmannian: their points are chains of lattices
`Λ₀ ⊇ Λ₁ ⊇ ⋯ ⊇ Λ_h`, and `Λ_{i + 1}` is given by a quotient of the vector bundle `Λ_i / p`.

For the proof, the vector bundle `M` comes from a vector bundle `V` on `X` through one of the
projections `X^perf ⟶ X` to the stages of the Frobenius tower. As `X^perf` and `X` have the same
points on perfect rings, `F'` is the functor of points of the relative Grassmannian of `V` over `X`,
which is projective and smooth over `X`, and the determinant of its universal quotient is relatively
ample. The bundle `M` itself need not come from `X` through the projection `X^perf ⟶ X` to the
zeroth stage: `V` is a model of a Frobenius twist of `M`. So the projection `X'^perf ⟶ X^perf` need
not be the perfection of the structure map `X' ⟶ X`, but smoothness of `X'` only involves the
latter.

## Main declarations

* `TauCeti.PointModule.IsUniversalQuotient.exists_isProjectiveOver_iso_perfectPoints`: the statement
  above.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Proposition 8.6 and the proof of Lemma 8.9 (i).
-/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme TauCeti.AlgebraicGeometry

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

/-- Let `f : X' ⟶ X` be a morphism of schemes over `𝔽_p` and `g : X'^perf ⟶ X^perf` a morphism which
lies over `f` through the projection `X^perf ⟶ X` to the `m`-th stage of the Frobenius tower. Let
`a` be an ample class on `X^perf` and `b` a relatively ample class on `X'`. Then the pullback of `b`
to `X'^perf` becomes ample after multiplication by a positive power of `g^* a`. -/
private theorem exists_isAmple_pullback_pow_mul {X X' : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] {hX : (p : Γ(X, ⊤)) = 0} {hX' : (p : Γ(X', ⊤)) = 0} {f : X' ⟶ X}
    {g : X'.perfection p hX' ⟶ X.perfection p hX} {m : ℕ}
    (h : g ≫ X.fromPerfectionStage p hX m = X'.fromPerfection p hX' ≫ f)
    {a : LineBundleClass (X.perfection p hX)} (ha : a.IsAmple) {b : LineBundleClass X'}
    (hb : b.IsRelativelyAmple f) :
    ∃ j : ℕ, 0 < j ∧ (LineBundleClass.pullback g a ^ j *
      LineBundleClass.pullback (X'.fromPerfection p hX') b).IsAmple := by
  obtain ⟨l, a₁, rfl⟩ := Scheme.exists_lineBundleClass_pullback_fromPerfectionStage_eq a
  have ha₁ : a₁.IsAmple := LineBundleClass.isAmple_pullback_fromPerfectionStage_iff.mp ha
  obtain ⟨n, hn, hn₀⟩ := ((hb.eventually_isAmple_mul_pullback_pow
    (ha₁.pow (pow_pos (Fact.out : p.Prime).pos m))).and (Filter.eventually_gt_atTop 0)).exists
  refine ⟨p ^ l * n, mul_pos (pow_pos (Fact.out : p.Prime).pos l) hn₀, ?_⟩
  convert hn.pullback (X'.fromPerfection p hX') using 1
  -- On the perfection the `p ^ l`-th power of `a` is the pullback of the `p ^ m`-th power of `a₁`
  -- along the projection to the `m`-th stage.
  have h₁ : LineBundleClass.pullback (X.fromPerfectionStage p hX l) a₁ ^ p ^ l =
      LineBundleClass.pullback (X.fromPerfectionStage p hX m) (a₁ ^ p ^ m) := by
    rw [LineBundleClass.pullback_fromPerfectionStage_pow, LineBundleClass.pullback_pow,
      LineBundleClass.pullback_fromPerfectionStage_pow]
  rw [pow_mul, ← LineBundleClass.pullback_pow, h₁, LineBundleClass.pullback_comp, h, mul_comm,
    ← LineBundleClass.pullback_comp, LineBundleClass.pullback_mul]
  simp only [LineBundleClass.pullback_pow]

/-- A vector bundle on the functor of points of `X^perf` comes from a vector bundle on `X`, through
one of the projections `X^perf ⟶ X` to the stages of the Frobenius tower. -/
private theorem exists_pullback_pointModuleFunctor_iso {F : PerfAlg.{u} p ⥤ Type u} {X : Scheme.{u}}
    [CompactSpace X] [QuasiSeparatedSpace X] {hX : (p : Γ(X, ⊤)) = 0}
    (e : F ≅ perfectPoints p (X.perfection p hX)) {M : PointModule F} {r : ℕ}
    (hM : M.IsVectorBundle r) :
    ∃ (m : ℕ) (V : FiniteLocallyFreeSheaf X), Nonempty ((PointModule.pullback
      (e ≪≫ asIso (perfectPointsMap p (X.fromPerfectionStage p hX m))).hom).obj
        ((pointModuleFunctor p X).obj V.obj) ≅ M) := by
  obtain ⟨E, -, ⟨α⟩⟩ := exists_pointModuleFunctor_iso _ (hM.pullback e.inv)
  obtain ⟨m, V, ⟨β⟩⟩ := exists_pullback_fromPerfectionStage_iso_of_finiteLocallyFree E
  let q := X.fromPerfectionStage p hX m
  -- The last isomorphism identifies `M` with its pullback along the identity, which has the same
  -- values and transition maps.
  refine ⟨m, V, ⟨(PointModule.pullbackComp e.hom (perfectPointsMap p q)).app _ ≪≫
    (PointModule.pullback e.hom).mapIso ((pointModuleFunctorPullbackIso p q).app V.obj ≪≫
      (pointModuleFunctor p _).mapIso β ≪≫ α) ≪≫
        ((PointModule.pullbackComp e.hom e.inv).app M).symm ≪≫
          eqToIso (congrArg (fun η ↦ (PointModule.pullback η).obj M) e.hom_inv_id) ≪≫
            Iso.refl _⟩⟩

omit [Fact p.Prime] in
/-- If the module of points of a vector bundle `E` of rank `r` corresponds to `N`, then that of the
determinant of `E`, pulled back along `c : X' ⟶ X`, corresponds to `⋀ʳ N`. -/
private theorem nonempty_pullback_det_iso {X X' : Scheme.{u}} (c : X' ⟶ X)
    {F : PerfAlg.{u} p ⥤ Type u} (η : F ⟶ perfectPoints p X') {E : FiniteLocallyFreeSheaf X}
    {r : ℕ} (hE : ∀ x, E.rank x = r) {N : PointModule F}
    (ν : (PointModule.pullback (η ≫ perfectPointsMap p c)).obj
      ((pointModuleFunctor p X).obj E.obj) ≅ N) :
    Nonempty ((PointModule.pullback η).obj ((pointModuleFunctor p X').obj
      ((InvertibleSheaf.pullback c).obj E.det).obj) ≅
        (PresheafOfModulesOfCommRing.exteriorPower r).obj N) := by
  let d : E.det.obj ≅ (Modules.exteriorPower r).obj E.obj :=
    eqToIso (FiniteLocallyFreeSheaf.det_obj E) ≪≫ (locallyConstantExteriorPowerIso E.rank hE).app _
  let i : (pointModuleFunctor p X').obj ((InvertibleSheaf.pullback c).obj E.det).obj ≅
      (PointModule.pullback (perfectPointsMap p c)).obj ((pointModuleFunctor p X).obj E.det.obj) :=
    (pointModuleFunctor p X').mapIso (eqToIso (InvertibleSheaf.pullback_obj_obj c E.det)) ≪≫
      ((pointModuleFunctorPullbackIso p c).app E.det.obj).symm
  let θ := η ≫ perfectPointsMap p c
  let i₁ : (PointModule.pullback θ).obj ((pointModuleFunctor p X).obj E.det.obj) ≅
      (PointModule.pullback η).obj ((PointModule.pullback (perfectPointsMap p c)).obj
        ((pointModuleFunctor p X).obj E.det.obj)) :=
    (PointModule.pullbackComp η (perfectPointsMap p c)).app _
  let i₂ : (PointModule.pullback θ).obj ((pointModuleFunctor p X).obj E.det.obj) ≅
      (PointModule.pullback θ).obj ((PresheafOfModulesOfCommRing.exteriorPower r).obj
        ((pointModuleFunctor p X).obj E.obj)) :=
    (PointModule.pullback θ).mapIso
      ((pointModuleFunctor p X).mapIso d ≪≫ pointModuleExteriorPowerIso p E.obj r)
  exact ⟨(PointModule.pullback η).mapIso i ≪≫ i₁.symm ≪≫ i₂ ≪≫
    PointModule.pullbackExteriorPowerIso θ _ r ≪≫
      (PresheafOfModulesOfCommRing.exteriorPower r).mapIso ν⟩

/-- Let `f : X' ⟶ X` be a morphism of schemes over `𝔽_p` and `F'` a functor whose points are those
of `X'`, with a map `τ` to the functor of points of `X^perf` which corresponds to `f` through the
projection `X^perf ⟶ X` to the `m`-th stage of the Frobenius tower. Then `F'` is represented by
`X'^perf`. If the determinant of a vector bundle `E` on `X'` is relatively ample for `f`, then its
pullback to `X'^perf` becomes ample after a twist by an ample class on `X^perf`. -/
private theorem exists_model_of_iso_perfectPoints {X X' : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] {hX : (p : Γ(X, ⊤)) = 0} (hX' : (p : Γ(X', ⊤)) = 0) {f : X' ⟶ X}
    {F' : PerfAlg.{u} p ⥤ Type u} (τ : F' ⟶ perfectPoints p (X.perfection p hX))
    (ε : F' ≅ perfectPoints p X') {m : ℕ}
    (hε : ε.hom ≫ perfectPointsMap p f = τ ≫ perfectPointsMap p (X.fromPerfectionStage p hX m))
    {E : FiniteLocallyFreeSheaf X'} {r : ℕ} (hE : ∀ x, E.rank x = r)
    (hf : (LineBundleClass.mk E.det).IsRelativelyAmple f) {N : PointModule F'}
    (ν : (PointModule.pullback ε.hom).obj ((pointModuleFunctor p X').obj E.obj) ≅ N) :
    ∃ (e' : F' ≅ perfectPoints p (X'.perfection p hX'))
      (g : X'.perfection p hX' ⟶ X.perfection p hX) (P : InvertibleSheaf (X'.perfection p hX')),
      τ = e'.hom ≫ perfectPointsMap p g ∧
        Nonempty ((PointModule.pullback e'.hom).obj ((pointModuleFunctor p _).obj P.obj) ≅
          (PresheafOfModulesOfCommRing.exteriorPower r).obj N) ∧
        ∀ a : LineBundleClass (X.perfection p hX), a.IsAmple →
          ∃ j : ℕ, 0 < j ∧ (LineBundleClass.pullback g a ^ j * LineBundleClass.mk P).IsAmple := by
  let c := X'.fromPerfection p hX'
  let e' : F' ≅ perfectPoints p (X'.perfection p hX') := ε ≪≫ (asIso (perfectPointsMap p c)).symm
  have hε' : e'.hom ≫ perfectPointsMap p c = ε.hom := by
    rw [Iso.trans_hom, Category.assoc]
    exact (congrArg _ (asIso (perfectPointsMap p c)).inv_hom_id).trans (Category.comp_id _)
  obtain ⟨g, hg⟩ := bijective_perfectPointsMap.surjective (e'.inv ≫ τ)
  have hgf : g ≫ X.fromPerfectionStage p hX m = c ≫ f := by
    refine (bijective_perfectPointsMap (p := p)).injective ?_
    rw [perfectPointsMap_comp, perfectPointsMap_comp, hg, Category.assoc, ← hε, Iso.inv_comp_eq,
      reassoc_of% hε']
  refine ⟨e', g, (InvertibleSheaf.pullback c).obj E.det, by rw [hg, Iso.hom_inv_id_assoc],
    nonempty_pullback_det_iso c e'.hom hE (eqToIso (by rw [hε']) ≪≫ ν), fun a ha ↦ ?_⟩
  rw [← LineBundleClass.pullback_mk]
  exact exists_isAmple_pullback_pow_mul hgf ha hf

/-- **Quotients of a vector bundle on the perfection of a projective scheme.** Let the functor `F`
be represented by the perfection of a projective scheme `X` over `R` in which `p = 0`, let `M` be a
vector bundle on `F`, and let `q : π^* M ⟶ N` be the universal quotient of `M` of rank `r`, on
`π : F' ⟶ F`. Then `F'` is represented by the perfection of a projective scheme `X'` over `R`, and
`X'` is smooth over `R` if `X` is. Let `g : X'^perf ⟶ X^perf` be the morphism given by `π`. There is
a line bundle `P` on `X'^perf` which corresponds to the determinant `⋀ʳ N` of the universal
quotient, and for every ample class `a` on `X^perf` the class of `P` becomes ample after
multiplication by a positive power of `g^* a`. -/
theorem PointModule.IsUniversalQuotient.exists_isProjectiveOver_iso_perfectPoints (R : Type u)
    [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
    {hX : (p : Γ(X, ⊤)) = 0} {F F' : PerfAlg.{u} p ⥤ Type u} {M : PointModule F} {π : F' ⟶ F}
    {N : PointModule F'} {q : (PointModule.pullback π).obj M ⟶ N} {r' r : ℕ}
    (hq : PointModule.IsUniversalQuotient q r) (hM : M.IsVectorBundle r')
    (e : F ≅ perfectPoints p (X.perfection p hX)) :
    ∃ (X' : Scheme.{u}) (_ : X'.Over (Spec (.of R))) (_ : X'.IsProjectiveOver R)
      (hX' : (p : Γ(X', ⊤)) = 0) (e' : F' ≅ perfectPoints p (X'.perfection p hX'))
      (g : X'.perfection p hX' ⟶ X.perfection p hX) (P : InvertibleSheaf (X'.perfection p hX')),
        (Smooth (X ↘ Spec (.of R)) → Smooth (X' ↘ Spec (.of R))) ∧
        π ≫ e.hom = e'.hom ≫ perfectPointsMap p g ∧
        Nonempty ((PointModule.pullback e'.hom).obj ((pointModuleFunctor p _).obj P.obj) ≅
          (PresheafOfModulesOfCommRing.exteriorPower r).obj N) ∧
        ∀ a : LineBundleClass (X.perfection p hX), a.IsAmple →
          ∃ j : ℕ, 0 < j ∧ (LineBundleClass.pullback g a ^ j * LineBundleClass.mk P).IsAmple := by
  obtain ⟨L, hL⟩ := IsProjectiveOver.exists_isAmple R X
  have := hL.compactSpace
  have := hL.quasiSeparatedSpace
  obtain ⟨m, V, hV⟩ := exists_pullback_pointModuleFunctor_iso e hM
  let f := Modules.grassmannianToBase V.obj r
  have hX' : (p : Γ(Modules.grassmannian V.obj r, ⊤)) = 0 := natCast_eq_zero_of_hom f hX
  have hf := Modules.isRelativelyAmple_det_grassmannianUniversalQuotient V.obj r
  obtain ⟨ε, hε, ⟨ν⟩⟩ := hq.exists_iso
    (isUniversalQuotient_pointModuleGrassmannianQuotientπ p V.obj r)
    (isCartesian_pointModuleFunctor V.obj) _ hV
  let : (Modules.grassmannian V.obj r).Over (Spec (.of R)) := ⟨f ≫ X ↘ _⟩
  have : f.IsOver (Spec (.of R)) := ⟨rfl⟩
  obtain ⟨e', g, P, h⟩ := exists_model_of_iso_perfectPoints hX' (π ≫ e.hom) ε
    (hε.trans (Category.assoc _ _ _).symm) (Modules.rank_grassmannianUniversalQuotient V.obj r) hf ν
  exact ⟨_, inferInstance, .of_isRelativelyAmple _ f hf, hX', e', g, P,
    fun _ ↦ inferInstanceAs (Smooth (f ≫ X ↘ _)), h⟩

end TauCeti
