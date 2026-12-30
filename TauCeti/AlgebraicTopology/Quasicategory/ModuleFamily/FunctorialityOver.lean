/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Invariance
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Functoriality
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.SelfAlgebra
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.ColimitEdges
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RealizationBaseChange
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.SelfSection

/-!
# Functors between quasicategories of modules over commutative algebras

A symmetric monoidal functor `T : C ⟶ D` which preserves geometric realizations induces a symmetric
monoidal functor `Mod_A(C) ⟶ Mod_{T A}(D)` for every commutative algebra `A` of `C`. It is
compatible with the forgetful functors and sends the unit `A` to the unit `T A`.

## Main definitions

* `SSet.CoCartesianFunctor.mapAlgebras`: the functor `CAlg(C) ⟶ CAlg(D)`.
* `SSet.CoCartesianFunctor.mapModules`: the map of families of modules over it.
* `SSet.CoCartesianFunctor.mapModulesOver`: the functor `Mod_A(C)^⊗ ⟶ Mod_{T A}(D)^⊗`.

## Main results

* `SSet.CoCartesianFunctor.mapModulesOver_forgetTensor`
* `SSet.CoCartesianFunctor.self_mapModulesOver`
* `SSet.CoCartesianFunctor.preservesFiberwiseRealizations_mapModulesOver`

## References

* J. Lurie, *Higher Algebra*, Theorem 4.5.3.1.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet.CoCartesianFunctor

open moduleFamily

variable {X X' : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} {q' : X' ⟶ nerve FinPointed.{u}}
  (T : CoCartesianFunctor q q')

/-- The functor of commutative algebras induced by a symmetric monoidal functor. -/
noncomputable abbrev mapAlgebras : (commAlgebras q : SSet) ⟶ commAlgebras q' :=
  functors.map (𝟙 _) T.toHom

/-- The universal commutative algebra is natural. -/
@[reassoc]
lemma whiskerLeft_mapAlgebras_univAlgebra :
    nerve FinPointed.{u} ◁ T.mapAlgebras ≫ univAlgebra q' = univAlgebra q ≫ T.hom := by
  have h := functors.homEquiv_comp_map_ι_coe (p := 𝟙 _) (𝟙 (commAlgebras q : SSet)) T.toHom
  rw [Category.id_comp, Category.id_comp, toHom_hom] at h
  exact (ihomOver.homEquiv_comp_coe _ _).symm.trans h

@[reassoc]
lemma algebraFamilyOf_mapModuleFamily {S : Type u} [Category.{u} S]
    (J : S ⥤ MarkedFinPointed.{u}) :
    algebraFamilyOf q J ≫ T.mapModuleFamily J =
      T.mapAlgebras ▷ nerve FinPointed.{u} ≫ algebraFamilyOf q' J := by
  rw [← cancel_mono (markedFamily.ι q' _ _), Category.assoc, Category.assoc, mapMarkedFamily_ι]
  refine ihomFamily.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, ihomFamily.postcomp_π, Category.assoc]
    refine (algebraFamilyOf_π q J).trans (.trans ?_
      (congrArg (T.mapAlgebras ▷ _ ≫ ·) (algebraFamilyOf_π q' J)).symm)
    rw [whiskerRight_snd]
  · rw [← Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      ihomFamily.whiskerLeft_postcomp_ev, ← Category.assoc, algebraFamilyOf_ev,
      MonoidalCategory.whiskerLeft_comp_assoc,
      algebraFamilyOf_ev, Category.assoc, ← whiskerLeft_mapAlgebras_univAlgebra]
    simp only [← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp [comp_lift_assoc]
    · simp

/-- The map of families of modules induced by a symmetric monoidal functor. -/
noncomputable def mapModules : modules q ⟶ modules q' :=
  (modules.isPullback q').lift (modules.toFamily q ≫ T.mapModuleFamily (𝟭 _))
    (modules.π q ≫ T.mapAlgebras ▷ nerve FinPointed.{u}) (by
      rw [Category.assoc, Category.assoc, ← algebraFamilyOf_mapModuleFamily,
        ← (modules.isPullback q).w_assoc]
      exact congrArg (modules.toFamily q ≫ ·) (T.mapMarkedFamily_restr
        (nerveMap (nullShape ⋙ linear.{u})) (moduleShape_comp (nullShape ⋙ linear) (𝟭 _))
          fun _ h ↦ h))

@[reassoc]
lemma mapModules_toFamily : T.mapModules ≫ modules.toFamily q' =
    modules.toFamily q ≫ T.mapModuleFamily (𝟭 _) := (modules.isPullback q').lift_fst _ _ _

@[reassoc]
lemma mapModules_π : T.mapModules ≫ modules.π q' =
    modules.π q ≫ T.mapAlgebras ▷ nerve FinPointed.{u} := (modules.isPullback q').lift_snd _ _ _

variable {T}

/-- The functor on modules commutes with base change and with relative tensor products. -/
theorem isCoCartesian_mapModules [SymmetricMonoidal q] [SymmetricMonoidal q']
    (hT : T.PreservesFiberwiseRealizations) (hq : HasFiberwiseRealizations q)
    (hq' : HasFiberwiseRealizations q') {M N : (modules q) _⦋0⦌} (e : Edge M N)
    (he : e.IsCoCartesian (modules.π q)) : (e.map T.mapModules).IsCoCartesian (modules.π q') := by
  have := coCartesianFibration_toAlgebra hq
  have := coCartesianFibration_toAlgebra hq'
  have hc : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have hc' : CoCartesianFibration q' := SymmetricMonoidal.toCoCartesianFibration
  have := quasicategory_of_innerFibration (moduleFamily.π q (nullShape ⋙ linear.{u}))
  have := quasicategory_of_innerFibration (moduleFamily.π q' (nullShape ⋙ linear.{u}))
  refine (Edge.isCoCartesian_iff_map_of_isPullback (modules.isPullback q') _).2 ?_
  refine (isCoCartesian_mapModuleFamily hT hq hq' _
    ((Edge.isCoCartesian_iff_map_of_isPullback (modules.isPullback q) _).1 he)).of_edge_eq ?_
  exact (congrArg (fun f ↦ f.app (op ⦋1⦌) e.edge) T.mapModules_toFamily).symm

variable (T) (A : (commAlgebras q : SSet) _⦋0⦌)

private lemma mapModulesOver_aux : (modulesOver.ι A ≫ T.mapModules) ≫ modules.π q' =
    modulesOver.π A ≫ CartesianMonoidalCategory.lift (const (T.mapAlgebras.app _ A))
      (𝟙 (nerve FinPointed.{u})) := by
  rw [Category.assoc, mapModules_π, (modulesOver.isPullback_ι A).w_assoc, lift_whiskerRight,
    const_comp]

/-- The map `Mod_A(C)^⊗ ⟶ Mod_{T A}(D)^⊗`. -/
noncomputable def mapModulesOverHom : modulesOver A ⟶ modulesOver (T.mapAlgebras.app _ A) :=
  (modulesOver.isPullback_ι _).lift (modulesOver.ι A ≫ T.mapModules) (modulesOver.π A)
    (T.mapModulesOver_aux A)

@[reassoc (attr := simp)]
lemma mapModulesOverHom_π : T.mapModulesOverHom A ≫ modulesOver.π _ = modulesOver.π A :=
  (modulesOver.isPullback_ι _).lift_snd _ _ _

@[reassoc]
lemma mapModulesOverHom_ι : T.mapModulesOverHom A ≫ modulesOver.ι _ =
    modulesOver.ι A ≫ T.mapModules := (modulesOver.isPullback_ι _).lift_fst _ _ _

@[reassoc]
lemma mapModulesOverHom_toModuleFamily :
    T.mapModulesOverHom A ≫ modulesOver.toModuleFamily _ =
      modulesOver.toModuleFamily A ≫ T.mapModuleFamily (𝟭 _) := by
  rw [modulesOver.toModuleFamily, mapModulesOverHom_ι_assoc, mapModules_toFamily,
    modulesOver.toModuleFamily, Category.assoc]

/-- The functor on modules is compatible with the forgetful functors. -/
@[reassoc]
lemma mapModulesOverHom_forgetTensor :
    T.mapModulesOverHom A ≫ modulesOver.forgetTensor _ = modulesOver.forgetTensor A ≫ T.hom := by
  rw [modulesOver.forgetTensor_eq_evalAt, modulesOver.forgetTensor_eq_evalAt,
    ← Category.assoc, mapModulesOverHom_toModuleFamily, Category.assoc, mapMarkedFamily_evalAt]
  simp only [modulesOver.toModuleFamily, Category.assoc]

/-- The functor on modules sends the unit `A` to the unit `T A`. -/
@[reassoc]
lemma self_mapModulesOverHom :
    modulesOver.self A ≫ T.mapModulesOverHom A = modulesOver.self _ := by
  refine (modulesOver.isPullback _).hom_ext ?_ ?_
  · rw [Category.assoc]
    refine (congrArg (modulesOver.self A ≫ ·) (T.mapModulesOverHom_toModuleFamily A)).trans ?_
    rw [modulesOver.toModuleFamily, ← Category.assoc, modulesOver.self_toModuleFamily,
      Category.assoc, algebraFamilyOf_mapModuleFamily, lift_whiskerRight_assoc, const_comp,
      modulesOver.self_toModuleFamily]
  · rw [Category.assoc, mapModulesOverHom_π, modulesOver.self_π, modulesOver.self_π]

variable {T}

/-- **The symmetric monoidal functor `Mod_A(C) ⟶ Mod_{T A}(D)`** induced by a symmetric monoidal
functor `T` which preserves realizations. -/
@[expose, simps]
noncomputable def mapModulesOver [SymmetricMonoidal q] [SymmetricMonoidal q']
    (hT : T.PreservesFiberwiseRealizations) (hq : HasFiberwiseRealizations q)
    (hq' : HasFiberwiseRealizations q') :
    CoCartesianFunctor (modulesOver.π A) (modulesOver.π (T.mapAlgebras.app _ A)) where
  hom := T.mapModulesOverHom A
  hom_comp := T.mapModulesOverHom_π A
  isCoCartesian_map e he := by
    have := modules.coCartesianFibration_π hq
    have := modules.coCartesianFibration_π hq'
    have hc := (SymmetricMonoidal.toCoCartesianFibration : CoCartesianFibration q).toInnerFibration
    have hc' :=
      (SymmetricMonoidal.toCoCartesianFibration : CoCartesianFibration q').toInnerFibration
    have : (commAlgebras q : SSet).Quasicategory := inferInstance
    have : (commAlgebras q' : SSet).Quasicategory := inferInstance
    refine (Edge.isCoCartesian_iff_map_of_isPullback (modulesOver.isPullback_ι _) _).2 ?_
    refine (isCoCartesian_mapModules hT hq hq' _
      ((Edge.isCoCartesian_iff_map_of_isPullback (modulesOver.isPullback_ι A) _).1 he)).of_edge_eq
        ?_
    exact (congrArg (fun f ↦ f.app (op ⦋1⦌) e.edge) (T.mapModulesOverHom_ι A)).symm

/-- The functor `Mod_A(C) ⟶ Mod_{T A}(D)` preserves realizations. -/
theorem preservesFiberwiseRealizations_mapModulesOver [SymmetricMonoidal q] [SymmetricMonoidal q']
    (hT : T.PreservesFiberwiseRealizations) (hq : HasFiberwiseRealizations q)
    (hq' : HasFiberwiseRealizations q') :
    (T.mapModulesOver A hT hq hq').PreservesFiberwiseRealizations := by
  refine preservesFiberwiseRealizations_iff.2 fun n φ hn hφ ↦ ?_
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have : CoCartesianFibration q' := SymmetricMonoidal.toCoCartesianFibration
  have := moduleFamily.coCartesianFibration_toAlgebra hq
  have := moduleFamily.coCartesianFibration_toAlgebra hq'
  have hr : HasFiberwiseRealizations (toAlgebra q) :=
    markedFamily.hasFiberwiseColimits_restr hq _ _ _
  have h₁ := hr.isColimitCocone_comp_of_isPullback (modulesOver.isPullback A) hn hφ
  have hz : (φ ≫ modulesOver.ι A ≫ modules.toFamily q) ≫
      markedFamily.ι q _ _ ≫ ihomFamily.π q _ = const n := by
    refine (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) ?_).trans hn)
    refine (Category.assoc _ _ _).trans
      ((congrArg (modulesOver.ι A ≫ ·) modules.toFamily_π).trans ?_)
    rw [(modulesOver.isPullback_ι A).w_assoc, lift_snd, Category.comp_id]
  have h₂ := isColimitCocone_comp_mapMarkedFamily hT hq hz h₁
  have hP : (T.mapModulesOver A hT hq hq').hom ≫ modulesOver.π _ = modulesOver.π A :=
    (T.mapModulesOver A hT hq hq').hom_comp
  refine .of_isPullback (modulesOver.isPullback _) ?_ ?_ ?_
  · refine (congrArg IsColimitCocone ?_).mp h₂
    rw [Category.assoc, Category.assoc]
    exact congrArg (φ ≫ ·) (T.mapModulesOverHom_toModuleFamily A).symm
  · rw [Category.assoc, hP, hn]
    exact simplicialShape.isColimitCocone_const _
  · rw [(modulesOver.isPullback _).w, Category.assoc, reassoc_of% hP, reassoc_of% hn, const_comp]
    exact simplicialShape.isColimitCocone_const _

end SSet.CoCartesianFunctor
