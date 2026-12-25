/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic

import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Pullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.OpenImmersion
import TauCeti.RingTheory.Perfect.PointModule.Hom

/-!
# Sheaves of modules on a perfect scheme are modules on its functor of points

Let `Y` be a perfect scheme. The functor `TauCeti.pointModuleFunctor p Y`, which sends an
`𝒪_Y`-module `E` to the module `x ↦ Γ(Spec A, x^* E)` on the functor of points of `Y` on perfect
rings, is fully faithful (`TauCeti.pointModuleFunctorFullyFaithful`). So quasi-coherent sheaves, and
in particular vector bundles, on a perfect scheme can be compared through their values at the points
`Spec A ⟶ Y`. As for the big site (`AlgebraicGeometry.Scheme.bigPresheafFunctorFullyFaithful`),
no quasi-coherence is needed.

The morphism `E ⟶ E'` given by a morphism `ψ` of modules of points acts on a section `s` over an
open `U` as the section over `U` whose pullbacks to the points `x` landing in `U` are the images of
`x^* s` under `ψ`. It induces `ψ`, because a morphism of modules of points is determined by its
effect on the pullbacks of local sections of `E`: this holds for morphisms out of the sheaf `x^* E`
on `Spec A`, which is again perfect.

## Main declarations

* `TauCeti.pointModuleFunctorFullyFaithful`: the functor from `𝒪_Y`-modules to modules on the
  functor of points is fully faithful if `Y` is perfect.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (vector bundles on perfect schemes) and Section 8.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {Y : Scheme.{u}} {E E' : Y.Modules}

section Preimage

variable [Y.IsPerfect p] (ψ : (pointModuleFunctor p Y).obj E ⟶ (pointModuleFunctor p Y).obj E')

/-- A morphism `ψ` of modules of points acts on sections over opens. -/
private theorem existsUnique_preimage (U : Y.Opens) (s : Γ(E, U)) :
    ∃! t : Γ(E', U), ∀ (A : PerfAlg.{u} p) (x : Spec A.obj ⟶ Y) (hx : ⊤ ≤ x ⁻¹ᵁ U),
      E'.pointModuleValue x (x.pullbackSectionsLE E' U ⊤ hx t) =
        PointModule.appAt ψ x (E.pointModuleValue x (x.pullbackSectionsLE E U ⊤ hx s)) :=
  existsUnique_pointModuleValue_pullbackSectionsLE_eq
    (a := fun _ x hx ↦
      PointModule.appAt ψ x (E.pointModuleValue x (x.pullbackSectionsLE E U ⊤ hx s)))
    fun _ _ f _ _ hx hy h ↦ (PointModule.appAt_restrict ψ f h _).symm.trans
      (congrArg _ (E.restrict_pointModuleValue_pullbackSectionsLE f h hx hy s))

/-- The action of `ψ` on sections over an open. -/
private noncomputable def preimageApp (U : Y.Opens) (s : Γ(E, U)) : Γ(E', U) :=
  (existsUnique_preimage ψ U s).choose

private theorem pointModuleValue_pullbackSectionsLE_preimageApp {U : Y.Opens} (s : Γ(E, U))
    {A : PerfAlg.{u} p} (x : Spec A.obj ⟶ Y) (hx : ⊤ ≤ x ⁻¹ᵁ U) :
    E'.pointModuleValue x (x.pullbackSectionsLE E' U ⊤ hx (preimageApp ψ U s)) =
      PointModule.appAt ψ x (E.pointModuleValue x (x.pullbackSectionsLE E U ⊤ hx s)) :=
  (existsUnique_preimage ψ U s).choose_spec.1 A x hx

private theorem preimageApp_add {U : Y.Opens} (s t : Γ(E, U)) :
    preimageApp ψ U (s + t) = preimageApp ψ U s + preimageApp ψ U t :=
  eq_of_forall_pointModuleValue_pullbackSectionsLE_eq (p := p) fun A x hx ↦ by
    simp [pointModuleValue_pullbackSectionsLE_preimageApp]

private theorem preimageApp_smul {U : Y.Opens} (r : Γ(Y, U)) (s : Γ(E, U)) :
    preimageApp ψ U (r • s) = r • preimageApp ψ U s :=
  eq_of_forall_pointModuleValue_pullbackSectionsLE_eq (p := p) fun A x hx ↦ by
    simp [pointModuleValue_pullbackSectionsLE_preimageApp]

private theorem preimageApp_map {U V : Y.Opens} (h : V ≤ U) (s : Γ(E, U)) :
    preimageApp ψ V (E.presheaf.map (homOfLE h).op s) =
      E'.presheaf.map (homOfLE h).op (preimageApp ψ U s) :=
  eq_of_forall_pointModuleValue_pullbackSectionsLE_eq (p := p) fun A x hx ↦ by
    have hxU := hx.trans (x.preimage_mono h)
    rw [pointModuleValue_pullbackSectionsLE_preimageApp,
      Scheme.Hom.pullbackSectionsLE_map _ _ _ _ hxU, Scheme.Hom.pullbackSectionsLE_map _ _ _ _ hxU,
      pointModuleValue_pullbackSectionsLE_preimageApp]

/-- The morphism of `𝒪_Y`-modules given by a morphism of modules of points. -/
private noncomputable def preimage : E ⟶ E' :=
  ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom (AddMonoidHom.mk' (preimageApp ψ U.unop) (preimageApp_add ψ))
      naturality _ _ i := by
        ext s
        exact preimageApp_map ψ i.unop.le s }
    fun U r s ↦ preimageApp_smul ψ (U := U.unop) r s⟩

private theorem pointModuleValue_pullbackSectionsLE_preimage_app {U : Y.Opens} (s : Γ(E, U))
    {A : PerfAlg.{u} p} (x : Spec A.obj ⟶ Y) (hx : ⊤ ≤ x ⁻¹ᵁ U) :
    E'.pointModuleValue x (x.pullbackSectionsLE E' U ⊤ hx ((preimage ψ).app U s)) =
      PointModule.appAt ψ x (E.pointModuleValue x (x.pullbackSectionsLE E U ⊤ hx s)) :=
  pointModuleValue_pullbackSectionsLE_preimageApp ψ s x hx

end Preimage

section Ext

variable (ψ : (pointModuleFunctor p Y).obj E ⟶ (pointModuleFunctor p Y).obj E') {A : PerfAlg.{u} p}
  (x : Spec A.obj ⟶ Y)

/-- The morphism between the modules of points of `x^* E` and `x^* E'` on `Spec A` induced by a
morphism `ψ` between those of `E` and `E'`. -/
private noncomputable def pullbackHom :
    (pointModuleFunctor p _).obj ((Scheme.Modules.pullback x).obj E) ⟶
      (pointModuleFunctor p _).obj ((Scheme.Modules.pullback x).obj E') :=
  (pointModuleFunctorPullbackIso p x).inv.app E ≫
    (PointModule.pullback (perfectPointsMap p x)).map ψ ≫
      (pointModuleFunctorPullbackIso p x).hom.app E'

omit [Fact p.Prime] in
private theorem appAt_pullbackHom {B : PerfAlg.{u} p} (w : Spec B.obj ⟶ Spec A.obj)
    (m : ((pointModuleFunctor p Y).obj E).value (w ≫ x)) :
    PointModule.appAt (pullbackHom ψ x) w
        (PointModule.appAt ((pointModuleFunctorPullbackIso p x).hom.app E) w m) =
      PointModule.appAt ((pointModuleFunctorPullbackIso p x).hom.app E') w
        (PointModule.appAt ψ (w ≫ x) m) := by
  have h : (pointModuleFunctorPullbackIso p x).hom.app E ≫ pullbackHom ψ x =
      (PointModule.pullback (perfectPointsMap p x)).map ψ ≫
        (pointModuleFunctorPullbackIso p x).hom.app E' := by
    rw [pullbackHom, Iso.hom_inv_id_app_assoc]
  exact congr(PointModule.appAt $h w m)

/-- A morphism of modules of points is determined by its effect on the pullbacks of local sections
of `E`. -/
private theorem hom_ext_of_pullbackSectionsLE
    {ψ ψ' : (pointModuleFunctor p Y).obj E ⟶ (pointModuleFunctor p Y).obj E'}
    (h : ∀ (A : PerfAlg.{u} p) (x : Spec A.obj ⟶ Y) (U : Y.Opens) (hx : ⊤ ≤ x ⁻¹ᵁ U) (s : Γ(E, U)),
      PointModule.appAt ψ x (E.pointModuleValue x (x.pullbackSectionsLE E U ⊤ hx s)) =
        PointModule.appAt ψ' x (E.pointModuleValue x (x.pullbackSectionsLE E U ⊤ hx s))) :
    ψ = ψ' := by
  -- At `x : Spec A ⟶ Y`, both morphisms are compared through morphisms `x^* E ⟶ x^* E'` of sheaves
  -- on `Spec A`, and their values at `x` are read off at the point `𝟙` of `Spec A`.
  suffices H : ∀ (A : PerfAlg.{u} p) (x y : Spec A.obj ⟶ Y), y = 𝟙 _ ≫ x →
      ∀ a : ((pointModuleFunctor p Y).obj E).value y,
        PointModule.appAt ψ y a = PointModule.appAt ψ' y a from
    PointModule.hom_ext fun A x a ↦ H A x x (Category.id_comp x).symm a
  rintro A x _ rfl a
  have hpre : preimage (pullbackHom ψ x) = preimage (pullbackHom ψ' x) := by
    refine Scheme.Modules.pullback_hom_ext fun U s ↦
      eq_of_forall_pointModuleValue_pullbackSectionsLE_eq (p := p) fun B w hw ↦ ?_
    rw [pointModuleValue_pullbackSectionsLE_preimage_app,
      pointModuleValue_pullbackSectionsLE_preimage_app, ← Scheme.Hom.pullbackSectionsLE_self,
      ← x.appAt_pointModuleFunctorPullbackIso_hom_pullbackSectionsLE E w le_rfl hw hw,
      appAt_pullbackHom, appAt_pullbackHom]
    exact congrArg _ (h B (w ≫ x) U hw s)
  apply (PointModule.bijective_appAt_hom ((pointModuleFunctorPullbackIso p x).app E') _).injective
  refine (appAt_pullbackHom ψ x _ a).symm.trans (Eq.trans ?_ (appAt_pullbackHom ψ' x _ a))
  -- Every element of the value of `x^* E` at `𝟙` is the pullback along `𝟙` of a global section.
  obtain ⟨b, hb⟩ := (((Scheme.Modules.pullback x).obj E).pointModuleValue (𝟙 _)).surjective
    (PointModule.appAt ((pointModuleFunctorPullbackIso p x).hom.app E) (𝟙 (Spec A.obj)) a)
  have hT : ⊤ ≤ 𝟙 (Spec A.obj) ⁻¹ᵁ ⊤ := le_top
  obtain ⟨c, rfl⟩ := (Scheme.Hom.bijective_pullbackSectionsLE_of_opensRange_eq (𝟙 (Spec A.obj))
    ((Scheme.Modules.pullback x).obj E) (Scheme.Hom.opensRange_of_isIso _) hT).surjective b
  rw [← hb, ← pointModuleValue_pullbackSectionsLE_preimage_app,
    ← pointModuleValue_pullbackSectionsLE_preimage_app, hpre]

end Ext

/-- **`E ↦ (x ↦ Γ(Spec A, x^* E))` is fully faithful for a perfect scheme `Y`**: morphisms of
`𝒪_Y`-modules are the morphisms of the modules which they give on the functor of points of `Y` on
perfect rings. -/
noncomputable def pointModuleFunctorFullyFaithful (p : ℕ) [Fact p.Prime] (Y : Scheme.{u})
    [Y.IsPerfect p] : (pointModuleFunctor p Y).FullyFaithful where
  preimage := preimage
  map_preimage ψ := hom_ext_of_pullbackSectionsLE fun A x U hx s ↦ by
    rw [Scheme.Modules.Hom.appAt_pointModuleFunctor_map,
      ← pointModuleValue_pullbackSectionsLE_preimage_app, Scheme.Hom.pullbackSectionsLE_naturality]
  preimage_map φ := Scheme.Modules.hom_ext _ _ fun U ↦ by
    ext s
    refine eq_of_forall_pointModuleValue_pullbackSectionsLE_eq (p := p) fun A x hx ↦ ?_
    rw [pointModuleValue_pullbackSectionsLE_preimage_app,
      Scheme.Modules.Hom.appAt_pointModuleFunctor_map, Scheme.Hom.pullbackSectionsLE_naturality]

/-- The functor sending an `𝒪_Y`-module to its module of points is full if `Y` is perfect. -/
instance full_pointModuleFunctor [Y.IsPerfect p] : (pointModuleFunctor p Y).Full :=
  (pointModuleFunctorFullyFaithful p Y).full

/-- The functor sending an `𝒪_Y`-module to its module of points is faithful if `Y` is perfect. -/
instance faithful_pointModuleFunctor [Y.IsPerfect p] : (pointModuleFunctor p Y).Faithful :=
  (pointModuleFunctorFullyFaithful p Y).faithful

end TauCeti
