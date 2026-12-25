module

public import PB
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Pseudofunctor
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Descent ModuleCat
open scoped ChangeOfRings Pseudofunctor.StrongTrans

universe u v w

namespace TauCeti

section Tilde

variable {A B C : CommRingCat.{u}} (φ : A ⟶ B) (ψ : B ⟶ C)

private theorem inv_app_hom_app {X : Scheme.{u}} {P Q : X.Modules} (e : P ≅ Q) (U : X.Opens)
    (s : Γ(P, U)) : e.inv.app U (e.hom.app U s) = s := by
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.hom_inv_id]
  simp

/-- comparison `(B ⊗ M)~ ⟶ (Spec φ)^* M~`. -/
noncomputable def tildePull (M : ModuleCat.{u} A) :
    tilde ((extendScalars φ.hom).obj M) ⟶ (Scheme.Modules.pullback (Spec.map φ)).obj (tilde M) :=
  (tildeFunctorCompPullbackIso φ).inv.app M

theorem tildePull_toOpen (M : ModuleCat.{u} A) (m : M) :
    (tildePull φ M).app ⊤ (tildeToTop _ ((1 : B) ⊗ₜ[A, φ.hom] m)) =
      (Spec.map φ).pullbackSections (tilde M) ⊤ (tildeToTop M m) := by
  let e := (tildeFunctorCompPullbackIso φ).app M
  have h : e.hom.app ⊤ ((Spec.map φ).pullbackSections (tilde M) ⊤ (tildeToTop M m)) =
      tildeToTop _ ((1 : B) ⊗ₜ[A, φ.hom] m) :=
    (congrArg (e.hom.app ⊤) (Scheme.Hom.pullbackSections_apply _ _ _ _)).trans
      (tildeFunctorCompPullbackIso_hom_app_unit_toOpen φ M m)
  exact (congrArg ((tildePull φ M).app ⊤) h).symm.trans (inv_app_hom_app e ⊤ _)

theorem tilde_extendScalars_hom_ext {M : ModuleCat.{u} A} {G : (Spec B).Modules}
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

theorem tilde_map_app_tildeToTop {M N : ModuleCat.{u} A} (f : M ⟶ N) (m : M) :
    (tilde.map f).app ⊤ (tildeToTop M m) = tildeToTop N (f m) :=
  tilde_map_val_app_toOpen f ⊤ m

/-- Global sections of a finite locally free sheaf. -/
noncomputable def vsec {T : Scheme.{u}} (E : vectPseudofunctor.obj (.mk (op T))) : AddCommGrpCat.{u} :=
  .of Γ(E.obj.obj, ⊤)

/-- action on sections -/
noncomputable def vapp {T : Scheme.{u}} {E E' : vectPseudofunctor.obj (.mk (op T))} (φ : E ⟶ E') :
    vsec E → vsec E' :=
  φ.hom.hom.app ⊤

theorem vapp_comp {T : Scheme.{u}} {E E' E'' : vectPseudofunctor.obj (.mk (op T))} (φ : E ⟶ E')
    (φ' : E' ⟶ E'') (s : vsec E) : vapp (φ ≫ φ') s = vapp φ' (vapp φ s) := (rfl)

/-- pullback of sections -/
noncomputable def vpull {T T' : Scheme.{u}} (g : LocallyDiscrete.mk (op T) ⟶ .mk (op T'))
    (E : vectPseudofunctor.obj (.mk (op T))) :
    vsec E → vsec ((vectPseudofunctor.map g).toFunctor.obj E) :=
  g.as.unop.pullbackSections E.obj.obj ⊤

theorem vapp_map_vpull {T T' : Scheme.{u}} (g : LocallyDiscrete.mk (op T) ⟶ .mk (op T'))
    {E E' : vectPseudofunctor.obj (.mk (op T))} (φ : E ⟶ E') (s : vsec E) :
    vapp ((vectPseudofunctor.map g).toFunctor.map φ) (vpull g E s) = vpull g E' (vapp φ s) :=
  g.as.unop.pullbackSections_naturality _ ⊤ φ.hom.hom s

theorem vapp_mapId'_vpull {T : Scheme.{u}}
    (g : LocallyDiscrete.mk (op T) ⟶ LocallyDiscrete.mk (op T)) (hg : g = 𝟙 _)
    (E : vectPseudofunctor.obj (.mk (op T))) (s : vsec E) :
    vapp (E' := E) ((vectPseudofunctor.mapId' g hg).hom.toNatTrans.app E) (vpull g E s) = s := by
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

theorem vapp_mapComp'_vpull {X Y Z : Scheme.{u}}
    (a : LocallyDiscrete.mk (op X) ⟶ LocallyDiscrete.mk (op Y))
    (b : LocallyDiscrete.mk (op Y) ⟶ LocallyDiscrete.mk (op Z))
    (c : LocallyDiscrete.mk (op X) ⟶ LocallyDiscrete.mk (op Z)) (h : a ≫ b = c)
    (E : vectPseudofunctor.obj (.mk (op X))) (s : vsec E) :
    vapp (E' := (vectPseudofunctor.map b).toFunctor.obj ((vectPseudofunctor.map a).toFunctor.obj E))
      ((vectPseudofunctor.mapComp' a b c h).hom.toNatTrans.app E) (vpull c E s) =
        vpull b _ (vpull a E s) := by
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

end Tilde

/-- component -/
noncomputable def tildeVect (A : LocallyDiscrete CommRingCat.{u}) :
    finiteProjectivePseudofunctor.obj A ⥤ vectPseudofunctor.obj (.mk (op (Spec A.as))) :=
  ((FiniteLocallyFreeSheaf.finiteProjectiveEquiv A.as).trans
    (vectPseudofunctorEquiv (Spec A.as)).symm).functor

instance (A : LocallyDiscrete CommRingCat.{u}) : (tildeVect A).IsEquivalence := by
  exact Equivalence.isEquivalence_functor _

variable {A B C : LocallyDiscrete CommRingCat.{u}}

open finiteProjectivePseudofunctor

/-- global section -/
noncomputable def topSec (M : finiteProjectivePseudofunctor.obj A) (m : module M) :
    vsec ((tildeVect A).obj M) :=
  tildeToTop (module M) m

theorem vapp_tildeVect_map {M N : finiteProjectivePseudofunctor.obj A} (f : M ⟶ N)
    (m : module M) : vapp ((tildeVect A).map f) (topSec M m) = topSec N (linearMap f m) :=
  tilde_map_app_tildeToTop f.hom m

theorem tildeVect_hom_ext {f : A ⟶ B} {M : finiteProjectivePseudofunctor.obj A}
    {G : vectPseudofunctor.obj (.mk (op (Spec B.as)))}
    {a b : (tildeVect B).obj ((finiteProjectivePseudofunctor.map f).toFunctor.obj M) ⟶ G}
    (h : ∀ m : module M, vapp a (topSec _ (pull f M m)) = vapp b (topSec _ (pull f M m))) :
    a = b :=
  ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (tilde_extendScalars_hom_ext f.as h))

/-- naturality iso -/
noncomputable def tildeVectPull (f : A ⟶ B) (M : finiteProjectivePseudofunctor.obj A) :
    (tildeVect B).obj ((finiteProjectivePseudofunctor.map f).toFunctor.obj M) ≅
      (vectPseudofunctor.map (Spec.map f.as).op.toLoc).toFunctor.obj ((tildeVect A).obj M) :=
  ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    ((tildeFunctorCompPullbackIso f.as).symm.app M.obj))

theorem vapp_tildeVectPull (f : A ⟶ B) (M : finiteProjectivePseudofunctor.obj A)
    (m : module M) : vapp (tildeVectPull f M).hom (topSec _ (pull f M m)) =
      vpull (Spec.map f.as).op.toLoc ((tildeVect A).obj M) (topSec M m) :=
  tildePull_toOpen f.as (module M) m

end TauCeti
