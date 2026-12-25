/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Pseudofunctor.Presheaf
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Pseudofunctor
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.OfNatIso

/-!
# Finite projective modules and finite locally free sheaves on affine schemes

For a commutative ring `A` the functor `M ↦ M~` is an equivalence from finite projective `A`-modules
to finite locally free sheaves on `Spec A`. These equivalences are compatible with extension of
scalars and pullback of sheaves, coherently. So for a presheaf of commutative rings `R` on a
category `C` they form a strong transformation from the pseudofunctor of finite projective modules
over `R` to the restriction of the pseudofunctor of finite locally free sheaves along
`X ↦ Spec R(X)`, and its components are equivalences.

In particular descent of finite projective modules over `R` along a family of morphisms of `C` is
equivalent to descent of finite locally free sheaves along the family of the morphisms
`Spec R(X i) ⟶ Spec R(S)`, if `Spec R` preserves pullbacks.

## Main definitions

* `TauCeti.finiteProjectivePseudofunctor.tildeFunctor`: the functor `M ↦ M~` from finite projective
  `A`-modules to the value of `vectPseudofunctor` at `Spec A`. It is an equivalence.
* `TauCeti.finiteProjectiveOver.tildeTransformation`: the strong transformation for a presheaf of
  rings.

## Implementation notes

Morphisms between the sheaves `M~` and their pullbacks are compared by their values on the global
sections defined by elements of `M`. The comparison `(B ⊗[A] M)~ ≅ (Spec f)^* M~` is stated for a
morphism `a` with a proof that `a` is `Spec f`. In the application `a` is a value of the
pseudofunctor defined by `X ↦ Spec R(X)`, and rewriting it in terms of `Spec f` inside the
composition isomorphisms is slow to check.

## References

* [Stacks Project, Tag 01I6](https://stacks.math.columbia.edu/tag/01I6) for the functor `M ↦ M~` and
  pullbacks of quasi-coherent sheaves on affine schemes.
-/

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Descent ModuleCat
open scoped ChangeOfRings Pseudofunctor.StrongTrans

universe u v w

namespace TauCeti

namespace finiteProjectivePseudofunctor

/-! ### Associated sheaves of modules -/

section Modules

variable {A B : CommRingCat.{u}} (φ : A ⟶ B)

private theorem inv_app_hom_app {X : Scheme.{u}} {P Q : X.Modules} (e : P ≅ Q) (U : X.Opens)
    (s : Γ(P, U)) : e.inv.app U (e.hom.app U s) = s := by
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.hom_inv_id]
  simp

private theorem tildePullback_app_tildeToTop (M : ModuleCat.{u} A) (m : M) :
    ((tildeFunctorCompPullbackIso φ).inv.app M).app ⊤
        (tildeToTop ((extendScalars φ.hom).obj M) ((1 : B) ⊗ₜ[A, φ.hom] m)) =
      (Spec.map φ).pullbackSections (tilde M) ⊤ (tildeToTop M m) := by
  let e := (tildeFunctorCompPullbackIso φ).app M
  have h : e.hom.app ⊤ ((Spec.map φ).pullbackSections (tilde M) ⊤ (tildeToTop M m)) =
      tildeToTop _ ((1 : B) ⊗ₜ[A, φ.hom] m) :=
    (congrArg (e.hom.app ⊤) (Scheme.Hom.pullbackSections_apply _ _ _ _)).trans
      (tildeFunctorCompPullbackIso_hom_app_unit_toOpen φ M m)
  exact (congrArg (e.inv.app ⊤) h).symm.trans (inv_app_hom_app e ⊤ _)

private theorem tilde_extendScalars_hom_ext {M : ModuleCat.{u} A} {G : (Spec B).Modules}
    {f g : tilde ((extendScalars φ.hom).obj M) ⟶ G}
    (h : ∀ m : M, f.app ⊤ (tildeToTop _ ((1 : B) ⊗ₜ[A, φ.hom] m)) =
      g.app ⊤ (tildeToTop _ ((1 : B) ⊗ₜ[A, φ.hom] m))) : f = g := by
  let N := (extendScalars φ.hom).obj M
  let F (k : (tilde.functor B).obj N ⟶ G) : N ⟶ moduleSpecΓFunctor.obj G :=
    (tilde.adjunction (R := B)).unit.app N ≫ moduleSpecΓFunctor.map k
  have hF : F f = F g := ExtendScalars.hom_ext h
  refine ((tilde.adjunction (R := B)).homEquiv N G).injective ?_
  exact (Adjunction.homEquiv_unit _ _ _ _).trans
    (hF.trans (Adjunction.homEquiv_unit _ _ _ _).symm)

end Modules

/-! ### Global sections of finite locally free sheaves -/

section Sections

variable {T T' T'' : Scheme.{u}}

/-- The global sections of a finite locally free sheaf. -/
private noncomputable def globalSections (E : vectPseudofunctor.obj (.mk (op T))) :
    AddCommGrpCat.{u} :=
  .of Γ(E.obj.obj, ⊤)

/-- The map on global sections of a morphism of finite locally free sheaves. -/
private noncomputable def mapSections {E E' : vectPseudofunctor.obj (.mk (op T))} (φ : E ⟶ E') :
    globalSections E → globalSections E' :=
  φ.hom.hom.app ⊤

private theorem mapSections_comp {E E' E'' : vectPseudofunctor.obj (.mk (op T))} (φ : E ⟶ E')
    (φ' : E' ⟶ E'') (s : globalSections E) :
    mapSections (φ ≫ φ') s = mapSections φ' (mapSections φ s) := (rfl)

/-- The pullback of global sections of a finite locally free sheaf. -/
private noncomputable def pullbackSection (g : LocallyDiscrete.mk (op T) ⟶ .mk (op T'))
    (E : vectPseudofunctor.obj (.mk (op T))) :
    globalSections E → globalSections ((vectPseudofunctor.map g).toFunctor.obj E) :=
  g.as.unop.pullbackSections E.obj.obj ⊤

private theorem mapSections_map_pullbackSection (g : LocallyDiscrete.mk (op T) ⟶ .mk (op T'))
    {E E' : vectPseudofunctor.obj (.mk (op T))} (φ : E ⟶ E') (s : globalSections E) :
    mapSections ((vectPseudofunctor.map g).toFunctor.map φ) (pullbackSection g E s) =
      pullbackSection g E' (mapSections φ s) :=
  g.as.unop.pullbackSections_naturality _ ⊤ φ.hom.hom s

private theorem mapSections_mapId'_pullbackSection
    (g : LocallyDiscrete.mk (op T) ⟶ LocallyDiscrete.mk (op T)) (hg : g = 𝟙 _)
    (E : vectPseudofunctor.obj (.mk (op T))) (s : globalSections E) :
    mapSections (E' := E) ((vectPseudofunctor.mapId' g hg).hom.toNatTrans.app E)
      (pullbackSection g E s) = s := by
  subst hg
  rw [Pseudofunctor.mapId'_eq_mapId]
  have h : ((vectPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app E).hom.hom =
      (Scheme.Modules.pullbackId T).hom.app E.obj.obj :=
    (congrArg InducedCategory.Hom.hom
      (vectPseudofunctor_mapId_hom_toNatTrans_app_hom (.mk (op T)) E)).trans
      (qcohPseudofunctor_mapId_hom_toNatTrans_app_hom (.mk (op T)) E.obj)
  exact (congrArg (fun k : (Scheme.Modules.pullback (𝟙 T)).obj E.obj.obj ⟶ E.obj.obj ↦
    k.app ⊤ ((𝟙 T :).pullbackSections E.obj.obj ⊤ s)) h).trans
      (Scheme.Hom.pullbackSections_id E.obj.obj ⊤ s)

private theorem mapSections_mapComp'_pullbackSection
    (a : LocallyDiscrete.mk (op T) ⟶ LocallyDiscrete.mk (op T'))
    (b : LocallyDiscrete.mk (op T') ⟶ LocallyDiscrete.mk (op T''))
    (c : LocallyDiscrete.mk (op T) ⟶ LocallyDiscrete.mk (op T'')) (h : a ≫ b = c)
    (E : vectPseudofunctor.obj (.mk (op T))) (s : globalSections E) :
    mapSections (E' := (vectPseudofunctor.map b).toFunctor.obj
        ((vectPseudofunctor.map a).toFunctor.obj E))
      ((vectPseudofunctor.mapComp' a b c h).hom.toNatTrans.app E) (pullbackSection c E s) =
        pullbackSection b _ (pullbackSection a E s) := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  have h : ((vectPseudofunctor.mapComp a b).hom.toNatTrans.app E).hom.hom =
      (Scheme.Modules.pullbackComp b.as.unop a.as.unop).inv.app E.obj.obj :=
    (congrArg InducedCategory.Hom.hom
      (vectPseudofunctor_mapComp_hom_toNatTrans_app_hom a b E)).trans
      (qcohPseudofunctor_mapComp_hom_toNatTrans_app_hom a b E.obj)
  exact (congrArg (fun k : (Scheme.Modules.pullback (b.as.unop ≫ a.as.unop)).obj E.obj.obj ⟶
      (Scheme.Modules.pullback b.as.unop).obj ((Scheme.Modules.pullback a.as.unop).obj E.obj.obj) ↦
    k.app ⊤ ((b.as.unop ≫ a.as.unop).pullbackSections E.obj.obj ⊤ s)) h).trans
      (Scheme.Hom.pullbackSections_comp a.as.unop E.obj.obj ⊤ b.as.unop s)

end Sections

/-! ### The functor to finite locally free sheaves -/

/-- The functor `M ↦ M~` from finite projective `A`-modules to finite locally free sheaves on
`Spec A`. -/
noncomputable def tildeFunctor (A : LocallyDiscrete CommRingCat.{u}) :
    finiteProjectivePseudofunctor.obj A ⥤ vectPseudofunctor.obj (.mk (op (Spec A.as))) :=
  ((FiniteLocallyFreeSheaf.finiteProjectiveEquiv A.as).trans
    (vectPseudofunctorEquiv (Spec A.as)).symm).functor

instance (A : LocallyDiscrete CommRingCat.{u}) : (tildeFunctor A).IsEquivalence :=
  Equivalence.isEquivalence_functor
    ((FiniteLocallyFreeSheaf.finiteProjectiveEquiv A.as).trans
      (vectPseudofunctorEquiv (Spec A.as)).symm)

variable {A B C : LocallyDiscrete CommRingCat.{u}}

/-- The global section of `M~` defined by an element of `M`. -/
private noncomputable def tildeSection (M : finiteProjectivePseudofunctor.obj A) (m : carrier M) :
    globalSections ((tildeFunctor A).obj M) :=
  tildeToTop (carrier M) m

private theorem mapSections_tildeFunctor_map {M N : finiteProjectivePseudofunctor.obj A}
    (f : M ⟶ N) (m : carrier M) :
    mapSections ((tildeFunctor A).map f) (tildeSection M m) = tildeSection N (linearMap f m) :=
  tilde_map_val_app_toOpen f.hom ⊤ m

private theorem tildeFunctor_hom_ext {f : A ⟶ B} {M : finiteProjectivePseudofunctor.obj A}
    {G : vectPseudofunctor.obj (.mk (op (Spec B.as)))}
    {a b : (tildeFunctor B).obj ((finiteProjectivePseudofunctor.map f).toFunctor.obj M) ⟶ G}
    (h : ∀ m : carrier M, mapSections a (tildeSection _ (oneTmul f M m)) =
      mapSections b (tildeSection _ (oneTmul f M m))) : a = b :=
  ObjectProperty.hom_ext _ <| ObjectProperty.hom_ext _ <|
    tilde_extendScalars_hom_ext f.as fun m ↦ by
      have := h m
      rw [oneTmul_apply] at this
      exact this

/-- The comparison `(B ⊗[A] M)~ ≅ a^* M~` for the morphism `a = Spec f`. -/
private noncomputable def tildePullbackIso (f : A ⟶ B)
    {a : LocallyDiscrete.mk (op (Spec A.as)) ⟶ .mk (op (Spec B.as))}
    (ha : a = (Spec.map f.as).op.toLoc) (M : finiteProjectivePseudofunctor.obj A) :
    (tildeFunctor B).obj ((finiteProjectivePseudofunctor.map f).toFunctor.obj M) ≅
      (vectPseudofunctor.map a).toFunctor.obj ((tildeFunctor A).obj M) := by
  subst ha
  exact ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    ((tildeFunctorCompPullbackIso f.as).symm.app M.obj))

private theorem mapSections_tildePullbackIso (f : A ⟶ B)
    {a : LocallyDiscrete.mk (op (Spec A.as)) ⟶ .mk (op (Spec B.as))}
    (ha : a = (Spec.map f.as).op.toLoc) (M : finiteProjectivePseudofunctor.obj A)
    (m : carrier M) :
    mapSections (tildePullbackIso f ha M).hom (tildeSection _ (oneTmul f M m)) =
      pullbackSection a ((tildeFunctor A).obj M) (tildeSection M m) := by
  subst ha
  rw [oneTmul_apply]
  exact tildePullback_app_tildeToTop f.as (carrier M) m

private theorem tildePullbackIso_naturality (f : A ⟶ B)
    {a : LocallyDiscrete.mk (op (Spec A.as)) ⟶ .mk (op (Spec B.as))}
    (ha : a = (Spec.map f.as).op.toLoc) {M N : finiteProjectivePseudofunctor.obj A} (g : M ⟶ N) :
    (tildeFunctor B).map ((finiteProjectivePseudofunctor.map f).toFunctor.map g) ≫
        (tildePullbackIso f ha N).hom =
      (tildePullbackIso f ha M).hom ≫
        (vectPseudofunctor.map a).toFunctor.map ((tildeFunctor A).map g) :=
  tildeFunctor_hom_ext fun m ↦ by
    rw [mapSections_comp, mapSections_comp, mapSections_tildeFunctor_map, linearMap_map_oneTmul,
      mapSections_tildePullbackIso, mapSections_tildePullbackIso, mapSections_map_pullbackSection,
      mapSections_tildeFunctor_map]

private theorem tildePullbackIso_mapId' (f : A ⟶ A) (hf : f = 𝟙 A)
    {a : LocallyDiscrete.mk (op (Spec A.as)) ⟶ .mk (op (Spec A.as))}
    (ha : a = (Spec.map f.as).op.toLoc) (h : a = 𝟙 (LocallyDiscrete.mk (op (Spec A.as))))
    {t : (vectPseudofunctor.map a).toFunctor ⟶
      Cat.Hom.toFunctor (𝟙 (vectPseudofunctor.obj (.mk (op (Spec A.as)))))}
    (ht : t = (vectPseudofunctor.mapId' a h).hom.toNatTrans)
    {s : (finiteProjectivePseudofunctor.map f).toFunctor ⟶
      Cat.Hom.toFunctor (𝟙 (finiteProjectivePseudofunctor.obj A))}
    (hs : s = (finiteProjectivePseudofunctor.mapId' f hf).hom.toNatTrans)
    (M : finiteProjectivePseudofunctor.obj A) :
    (tildePullbackIso f ha M).hom ≫ t.app ((tildeFunctor A).obj M) =
      (tildeFunctor A).map (s.app M) := by
  subst ht hs
  refine tildeFunctor_hom_ext fun m ↦ (mapSections_comp _ _ _).trans ?_
  rw [mapSections_tildePullbackIso]
  refine (mapSections_mapId'_pullbackSection a h _ _).trans ?_
  exact ((mapSections_tildeFunctor_map _ _).trans
    (congrArg _ (linearMap_mapId'_hom_oneTmul f hf M m))).symm

private theorem tildePullbackIso_mapComp' (f : A ⟶ B) (g : B ⟶ C) (fg : A ⟶ C) (hfg : f ≫ g = fg)
    {a : LocallyDiscrete.mk (op (Spec A.as)) ⟶ .mk (op (Spec B.as))}
    {b : LocallyDiscrete.mk (op (Spec B.as)) ⟶ .mk (op (Spec C.as))}
    {c : LocallyDiscrete.mk (op (Spec A.as)) ⟶ .mk (op (Spec C.as))}
    (ha : a = (Spec.map f.as).op.toLoc) (hb : b = (Spec.map g.as).op.toLoc)
    (hc : c = (Spec.map fg.as).op.toLoc) (h : a ≫ b = c)
    {t : (vectPseudofunctor.map c).toFunctor ⟶
      (vectPseudofunctor.map a ≫ vectPseudofunctor.map b).toFunctor}
    (ht : t = (vectPseudofunctor.mapComp' a b c h).hom.toNatTrans)
    {s : (finiteProjectivePseudofunctor.map fg).toFunctor ⟶
      (finiteProjectivePseudofunctor.map f ≫ finiteProjectivePseudofunctor.map g).toFunctor}
    (hs : s = (finiteProjectivePseudofunctor.mapComp' f g fg hfg).hom.toNatTrans)
    (M : finiteProjectivePseudofunctor.obj A) :
    (tildePullbackIso fg hc M).hom ≫ t.app ((tildeFunctor A).obj M) =
      (tildeFunctor C).map (s.app M) ≫ (tildePullbackIso g hb _).hom ≫
        (vectPseudofunctor.map b).toFunctor.map (tildePullbackIso f ha M).hom := by
  subst ht hs
  refine tildeFunctor_hom_ext fun m ↦ (mapSections_comp _ _ _).trans ?_
  rw [mapSections_tildePullbackIso]
  refine (mapSections_mapComp'_pullbackSection a b c h _ _).trans (Eq.symm ?_)
  refine (mapSections_comp _ _ _).trans <| (congrArg _ ((mapSections_tildeFunctor_map _ _).trans
    (congrArg _ (linearMap_mapComp'_hom_oneTmul f g fg hfg M m)))).trans ?_
  refine (mapSections_comp _ _ _).trans <|
    (congrArg _ (mapSections_tildePullbackIso g hb _ (oneTmul f M m))).trans ?_
  rw [mapSections_map_pullbackSection, mapSections_tildePullbackIso]

end finiteProjectivePseudofunctor

namespace finiteProjectiveOver

open finiteProjectivePseudofunctor

variable {D : Type w} [Category.{v} D] (R : Dᵒᵖ ⥤ CommRingCat.{u})

/-- For a presheaf of commutative rings `R` on `D`, the functors `M ↦ M~` from finite projective
`R(X)`-modules to finite locally free sheaves on `Spec R(X)`, as a strong transformation. -/
noncomputable def tildeTransformation : finiteProjectiveOver R ⟶
    (R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.comp vectPseudofunctor :=
  .ofNatIso (finiteProjectiveOver R) (R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor vectPseudofunctor
    (fun X ↦ tildeFunctor (R.toPseudofunctor.obj X))
    (fun u ↦ NatIso.ofComponents
      (fun M ↦ tildePullbackIso (R.toPseudofunctor.map u)
        (a := (R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map u) rfl M)
      fun g ↦ tildePullbackIso_naturality (R.toPseudofunctor.map u) rfl g)
    (fun X _ hs _ ht M ↦ by
      rw [Pseudofunctor.comp_mapId_eq_mapId'] at hs
      exact tildePullbackIso_mapId' (R.toPseudofunctor.map (𝟙 X))
        (LocallyDiscrete.eq_of_hom (R.toPseudofunctor.mapId X).hom) rfl _ ht hs M)
    fun f g _ hs _ ht M ↦ by
      rw [Pseudofunctor.comp_mapComp_eq_mapComp'] at hs
      exact tildePullbackIso_mapComp' (R.toPseudofunctor.map f) (R.toPseudofunctor.map g)
        (R.toPseudofunctor.map (f ≫ g)) _ rfl rfl rfl _ ht hs M

@[simp]
theorem tildeTransformation_app (X : LocallyDiscrete Dᵒᵖ) :
    (tildeTransformation R).app X = (tildeFunctor (R.toPseudofunctor.obj X)).toCatHom := (rfl)

instance (X : LocallyDiscrete Dᵒᵖ) :
    ((tildeTransformation R).app X).toFunctor.IsEquivalence :=
  inferInstanceAs (tildeFunctor (R.toPseudofunctor.obj X)).IsEquivalence

end finiteProjectiveOver

end TauCeti
