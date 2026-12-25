/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic

import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.FullyFaithful
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Pullback
import TauCeti.RingTheory.Perfect.PointModule.Hom

/-!
# Morphisms between pullbacks on a perfect scheme and their values at points

Let `T` be a perfect scheme, let `u : T ⟶ X` and `v : T ⟶ X'` be morphisms of schemes, and let `E`
and `E'` be sheaves of modules on `X` and `X'`. The morphisms `u^* E ⟶ v^* E'` are the same as the
morphisms between the pullbacks to the functor of points of `T` of the modules
`x ↦ Γ(Spec A, x^* E)` and `x' ↦ Γ(Spec A, x'^* E')` (`TauCeti.pullbackHomEquivPointModule`), that
is, as natural families of linear maps `Γ(Spec A, (z ≫ u)^* E) → Γ(Spec A, (z ≫ v)^* E')`, for
`z : Spec A ⟶ T`. The map at `z` is the restriction of the morphism along `z`
(`TauCeti.appAt_pullbackHomEquivPointModule`). In this way the gluing morphisms of a descent datum
of sheaves of modules are given by linear maps.

## Main declarations

* `TauCeti.pullbackHomEquivPointModule p u v E E'`: the bijection.
* `TauCeti.appAt_pullbackHomEquivPointModule`: its value at a point `z` is given by the restriction
  `TauCeti.AlgebraicGeometry.Descent.modulesPullHom` along `z`.
* `TauCeti.hom_ext_of_modulesPullHom_app`: morphisms `u^* E ⟶ v^* E'` are determined by the global
  sections of their restrictions to the points of `T`.
* `TauCeti.existsUnique_modulesPullHom_app_eq`: a natural family of linear maps between the values
  at the points `z ≫ u` and `z ≫ v` comes from a unique morphism `u^* E ⟶ v^* E'`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (vector bundles on perfect schemes).
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent

universe u

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] {T X X' : Scheme.{u}} [T.IsPerfect p]

/-- For a perfect scheme `T` and morphisms `u : T ⟶ X` and `v : T ⟶ X'`, the morphisms
`u^* E ⟶ v^* E'` of sheaves of modules are the morphisms between the pullbacks to the functor of
points of `T` of the modules of points of `E` and `E'`. -/
noncomputable def pullbackHomEquivPointModule (u : T ⟶ X) (v : T ⟶ X') (E : X.Modules)
    (E' : X'.Modules) :
    ((Scheme.Modules.pullback u).obj E ⟶ (Scheme.Modules.pullback v).obj E') ≃
      ((PointModule.pullback (perfectPointsMap p u)).obj ((pointModuleFunctor p X).obj E) ⟶
        (PointModule.pullback (perfectPointsMap p v)).obj ((pointModuleFunctor p X').obj E')) :=
  (pointModuleFunctorFullyFaithful p T).homEquiv.trans
    (((pointModuleFunctorPullbackIso p u).app E).symm.homCongr
      ((pointModuleFunctorPullbackIso p v).app E').symm)

variable {p} {u : T ⟶ X} {v : T ⟶ X'} {E : X.Modules} {E' : X'.Modules}

/-- The morphism of modules of points given by `φ : u^* E ⟶ v^* E'` acts at `z : Spec A ⟶ T` through
the restriction `(z ≫ u)^* E ⟶ (z ≫ v)^* E'` of `φ` along `z`. -/
theorem appAt_pullbackHomEquivPointModule
    (φ : (Scheme.Modules.pullback u).obj E ⟶ (Scheme.Modules.pullback v).obj E')
    {A : PerfAlg.{u} p} (z : Spec A.obj ⟶ T)
    (s : Γ((Scheme.Modules.pullback (z ≫ u)).obj E, ⊤)) :
    PointModule.appAt (pullbackHomEquivPointModule p u v E E' φ) z
        (E.pointModuleValue (p := p) (A := A) (z ≫ u) s) =
      E'.pointModuleValue (p := p) (A := A) (z ≫ v)
        ((modulesPullHom φ z (z ≫ u) (z ≫ v) rfl rfl).app ⊤ s) := by
  apply (PointModule.bijective_appAt_hom ((pointModuleFunctorPullbackIso p v).app E') z).injective
  have h : pullbackHomEquivPointModule p u v E E' φ ≫
      (pointModuleFunctorPullbackIso p v).hom.app E' =
        (pointModuleFunctorPullbackIso p u).hom.app E ≫ (pointModuleFunctor p T).map φ := by
    simp [pullbackHomEquivPointModule, Functor.FullyFaithful.homEquiv]
  refine congr(PointModule.appAt $h z (E.pointModuleValue (z ≫ u) s)).trans ?_
  refine (congrArg _ (u.appAt_pointModuleFunctorPullbackIso_hom E z s)).trans ?_
  refine (φ.appAt_pointModuleFunctor_map z _).trans ?_
  refine Eq.trans (congrArg _ ?_) (v.appAt_pointModuleFunctorPullbackIso_hom E' z _).symm
  -- The restriction is `z^* φ`, read through the isomorphisms `z^* u^* ≅ (z ≫ u)^*` and
  -- `z^* v^* ≅ (z ≫ v)^*`.
  rw [modulesPullHom_eq_pullHom, modulesPseudofunctor_pullHom]
  have key : ((Scheme.Modules.pullbackCongr rfl).inv.app E ≫
      (Scheme.Modules.pullbackComp z u).inv.app E ≫ (Scheme.Modules.pullback z).map φ ≫
        (Scheme.Modules.pullbackComp z v).hom.app E' ≫
          (Scheme.Modules.pullbackCongr rfl).hom.app E') ≫
            (Scheme.Modules.pullbackComp z v).inv.app E' =
      (Scheme.Modules.pullbackComp z u).inv.app E ≫ (Scheme.Modules.pullback z).map φ := by
    simp [Scheme.Modules.pullbackCongr]
  exact congr(($key).app ⊤ s).symm

/-- Two morphisms `u^* E ⟶ v^* E'` on a perfect scheme `T` are equal, if their restrictions along
all points `Spec A ⟶ T`, for perfect rings `A`, agree on global sections. -/
theorem hom_ext_of_modulesPullHom_app
    {φ ψ : (Scheme.Modules.pullback u).obj E ⟶ (Scheme.Modules.pullback v).obj E'}
    (h : ∀ (A : PerfAlg.{u} p) (z : Spec A.obj ⟶ T)
      (s : Γ((Scheme.Modules.pullback (z ≫ u)).obj E, ⊤)),
      (modulesPullHom φ z (z ≫ u) (z ≫ v) rfl rfl).app ⊤ s =
        (modulesPullHom ψ z (z ≫ u) (z ≫ v) rfl rfl).app ⊤ s) : φ = ψ := by
  refine (pullbackHomEquivPointModule p u v E E').injective
    (PointModule.hom_ext fun A z m ↦ ?_)
  obtain ⟨s, rfl⟩ := (E.pointModuleValue (p := p) (A := A) (z ≫ u)).surjective m
  exact (appAt_pullbackHomEquivPointModule φ z s).trans
    ((congrArg _ (h A z s)).trans (appAt_pullbackHomEquivPointModule ψ z s).symm)

/-- A morphism between the pullbacks of two modules `M` and `N` along maps of functors `η` and `θ`,
given by linear maps between the values of `M` and `N` at the image points. -/
private noncomputable def pullbackHomMk {F G H : PerfAlg.{u} p ⥤ Type u} {η : F ⟶ G} {θ : F ⟶ H}
    {M : PointModule G} {N : PointModule H}
    (l : ∀ (A : PerfAlg.{u} p) (x : F.obj A), M.value (η.app A x) →ₗ[A.obj] N.value (θ.app A x))
    (h : ∀ (A B : PerfAlg.{u} p) (f : A ⟶ B) (x : F.obj A) (y : F.obj B) (_ : F.map f x = y)
      (h₁ : G.map f (η.app A x) = η.app B y) (h₂ : H.map f (θ.app A x) = θ.app B y)
      (m : M.value (η.app A x)), l B y (M.restrict f h₁ m) = N.restrict f h₂ (l A x m)) :
    (PointModule.pullback η).obj M ⟶ (PointModule.pullback θ).obj N :=
  PointModule.homMk l fun A B f x y e m ↦
    (congrArg (l B y) (PointModule.restrict_pullback η M f e m)).trans
      ((h A B f x y e _ _ m).trans (PointModule.restrict_pullback θ N f e _).symm)

omit [Fact p.Prime] in
/-- The components of `pullbackHomMk`. -/
private theorem appAt_pullbackHomMk {F G H : PerfAlg.{u} p ⥤ Type u} {η : F ⟶ G} {θ : F ⟶ H}
    {M : PointModule G} {N : PointModule H}
    (l : ∀ (A : PerfAlg.{u} p) (x : F.obj A), M.value (η.app A x) →ₗ[A.obj] N.value (θ.app A x))
    (h : ∀ (A B : PerfAlg.{u} p) (f : A ⟶ B) (x : F.obj A) (y : F.obj B) (_ : F.map f x = y)
      (h₁ : G.map f (η.app A x) = η.app B y) (h₂ : H.map f (θ.app A x) = θ.app B y)
      (m : M.value (η.app A x)), l B y (M.restrict f h₁ m) = N.restrict f h₂ (l A x m))
    {A : PerfAlg.{u} p} (x : F.obj A) (m : M.value (η.app A x)) :
    PointModule.appAt (pullbackHomMk l h) x m = l A x m := by
  rw [pullbackHomMk]
  exact PointModule.appAt_homMk (M := (PointModule.pullback η).obj M)
    (N := (PointModule.pullback θ).obj N) _ _ x m

/-- **Morphisms `u^* E ⟶ v^* E'` on a perfect scheme `T` are natural families of linear maps.** Let
`l z`, for perfect rings `A` and `z : Spec A ⟶ T`, be linear maps from the value at `z ≫ u` of the
module of points of `E` to the value at `z ≫ v` of the module of points of `E'`, which commute with
the transition maps. Then there is a unique morphism `u^* E ⟶ v^* E'` whose restriction along `z` is
given by `l z` on global sections, for all `z`. -/
theorem existsUnique_modulesPullHom_app_eq
    (l : ∀ (A : PerfAlg.{u} p) (z : Spec A.obj ⟶ T),
      ((pointModuleFunctor p X).obj E).value (z ≫ u) →ₗ[A.obj]
        ((pointModuleFunctor p X').obj E').value (z ≫ v))
    (hl : ∀ (A B : PerfAlg.{u} p) (c : A ⟶ B) (z : Spec A.obj ⟶ T) (z' : Spec B.obj ⟶ T)
      (h₁ : Spec.map c.hom ≫ z ≫ u = z' ≫ u) (h₂ : Spec.map c.hom ≫ z ≫ v = z' ≫ v)
      (_ : Spec.map c.hom ≫ z = z') (m),
      l B z' (((pointModuleFunctor p X).obj E).restrict c h₁ m) =
        ((pointModuleFunctor p X').obj E').restrict c h₂ (l A z m)) :
    ∃! φ : (Scheme.Modules.pullback u).obj E ⟶ (Scheme.Modules.pullback v).obj E',
      ∀ (A : PerfAlg.{u} p) (z : Spec A.obj ⟶ T)
        (s : Γ((Scheme.Modules.pullback (z ≫ u)).obj E, ⊤)),
        E'.pointModuleValue (z ≫ v) ((modulesPullHom φ z (z ≫ u) (z ≫ v) rfl rfl).app ⊤ s) =
          l A z (E.pointModuleValue (z ≫ u) s) := by
  let ψ := pullbackHomMk (η := perfectPointsMap p u) (θ := perfectPointsMap p v) l
    fun A B c z z' h h₁ h₂ m ↦ hl A B c z z' h₁ h₂ h m
  refine existsUnique_of_exists_of_unique
    ⟨(pullbackHomEquivPointModule p u v E E').symm ψ, fun A z s ↦ ?_⟩ fun φ φ' h h' ↦
      hom_ext_of_modulesPullHom_app (p := p) fun A z s ↦
        (E'.pointModuleValue (p := p) (A := A) (z ≫ v)).injective ((h A z s).trans (h' A z s).symm)
  rw [← appAt_pullbackHomEquivPointModule, Equiv.apply_symm_apply]
  exact appAt_pullbackHomMk (η := perfectPointsMap p u) (θ := perfectPointsMap p v) _ _ z _

end TauCeti
