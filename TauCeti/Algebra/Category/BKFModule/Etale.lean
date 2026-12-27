/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Basic
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Comp

/-!
# Frobenius modules attached to Breuil–Kisin–Fargues modules

Let `M` have a Frobenius linearization after extending scalars from `A` to `L`.
A map `g : L →+* B` intertwining Frobenius on `A` with that on `B` turns
`B ⊗[A] M` into a finite linearized Frobenius module. This works before
inverting `p`, including for torsion Breuil–Kisin–Fargues modules.
-/

public section

noncomputable section

open CategoryTheory
open scoped ChangeOfRings

universe u

namespace TauCeti.BKFModule

variable {A L B : Type u} [CommRing A] [CommRing L] [Algebra A L] [CommRing B]
  {φ : A →+* A} {ψ : B →+* B} {ϖ : A} (g : L →+* B)
  (hg : (g.comp (algebraMap A L)).comp φ = ψ.comp (g.comp (algebraMap A L)))

/-- Extend the localized linearization to the target over which Frobenius acts. -/
@[expose] def etaleModuleObj (M : BKFModule φ L ϖ) : FrobeniusModuleCat ψ where
  carrier := (ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M.carrier
  linearization :=
    ((ModuleCat.extendScalarsComp' (g.comp (algebraMap A L)) ψ
      (g.comp ((algebraMap A L).comp φ)) hg).app M.carrier).symm ≪≫
      (ModuleCat.extendScalarsComp ((algebraMap A L).comp φ) g).app M.carrier ≪≫
      (ModuleCat.extendScalars g).mapIso M.linearization ≪≫
      ((ModuleCat.extendScalarsComp (algebraMap A L) g).app M.carrier).symm

/-- Extension to a finite Frobenius module over the target ring. -/
@[expose] def etaleModule : BKFModule φ L ϖ ⥤ FrobeniusModuleCat ψ where
  obj := etaleModuleObj g hg
  map {M N} f := FrobeniusModuleCat.homMk
    ((ModuleCat.extendScalars (g.comp (algebraMap A L))).map f.hom.hom) (by
      have h₁ := (ModuleCat.extendScalarsComp' (g.comp (algebraMap A L)) ψ
        (g.comp ((algebraMap A L).comp φ)) hg).inv.naturality f.hom.hom
      have h₂ := (ModuleCat.extendScalarsComp ((algebraMap A L).comp φ) g).hom.naturality f.hom.hom
      have h₃ := (ModuleCat.extendScalarsComp (algebraMap A L) g).inv.naturality f.hom.hom
      have h₄ := congrArg (ModuleCat.extendScalars g).map (comm f)
      simp only [Functor.map_comp] at h₄
      simp only [Functor.comp_map] at h₁ h₂ h₃
      simp only [etaleModuleObj, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom,
        Functor.mapIso_hom, Category.assoc]
      rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₄, h₃])
  map_id M := FrobeniusModuleCat.hom_ext <| (FrobeniusModuleCat.homMk_hom_f _ _).trans
    ((ModuleCat.extendScalars (g.comp (algebraMap A L))).map_id M.carrier)
  map_comp f h := by
    apply FrobeniusModuleCat.hom_ext
    erw [FrobeniusModuleCat.comp_hom_f, FrobeniusModuleCat.homMk_hom_f,
      FrobeniusModuleCat.homMk_hom_f, FrobeniusModuleCat.homMk_hom_f]
    exact (ModuleCat.extendScalars (g.comp (algebraMap A L))).map_comp f.hom.hom h.hom.hom

instance (M : BKFModule φ L ϖ) : Module.Finite B ((etaleModule g hg).obj M).carrier :=
  ModuleCat.finite_extendScalars_obj _ M.carrier

instance (M : BKFModule φ L ϖ) [Module.Free A M.carrier] :
    Module.Free B ((etaleModule g hg).obj M).carrier :=
  ModuleCat.free_extendScalars_obj _ M.carrier

@[simp]
theorem etaleModule_map_hom_f {M N : BKFModule φ L ϖ} (f : M ⟶ N) :
    ((etaleModule g hg).map f).hom.f =
      (ModuleCat.extendScalars (g.comp (algebraMap A L))).map f.hom.hom :=
  FrobeniusModuleCat.homMk_hom_f _ _

/-- The Frobenius sends `1 ⊗ m` to the image of the localized Frobenius of `m`. -/
theorem etaleModule_frobenius_one_tmul (M : BKFModule φ L ϖ) (m : M.carrier) :
    ((etaleModule g hg).obj M).frobenius ((1 : B) ⊗ₜ[A,g.comp (algebraMap A L)] m) =
      (ModuleCat.extendScalarsComp (algebraMap A L) g).inv.app M.carrier
        ((1 : B) ⊗ₜ[L,g] M.frobenius m) := by
  let c := g.comp (algebraMap A L)
  have h₁ := ModuleCat.extendScalarsComp'_inv_app_one_tmul c ψ (c.comp φ) hg M.carrier m
  have h₂ := ModuleCat.extendScalarsComp_hom_app_one_tmul ((algebraMap A L).comp φ) g M.carrier m
  refine (FrobeniusModuleCat.frobenius_apply (etaleModuleObj g hg M) _).trans ?_
  refine congrArg ((ModuleCat.extendScalarsComp (algebraMap A L) g).inv.app M.carrier) ?_
  refine Eq.trans (congrArg ((ModuleCat.extendScalars g).map M.linearization.hom)
    ((congrArg ((ModuleCat.extendScalarsComp ((algebraMap A L).comp φ) g).hom.app M.carrier)
      h₁).trans h₂)) ?_
  exact (ModuleCat.ExtendScalars.map_tmul g M.linearization.hom 1 _).trans
    (congrArg _ (M.frobenius_apply m).symm)

end TauCeti.BKFModule
