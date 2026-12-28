/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.Etale
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.MatrixDescent

/-!
# Descending maps of specialized Frobenius modules

For an injective specialization and a free target, Frobenius compatibility of
a module map can be checked after specialization. Thus the only obstruction to
descending a morphism between specializations of free BKF modules is integrality
of its matrix entries in the original bases.
-/

public section

open CategoryTheory ModuleCat Module
open scoped ChangeOfRings

universe u

namespace TauCeti.BKFModule

variable {A L B : Type u} [CommRing A] [CommRing L] [Algebra A L] [CommRing B]
  {φ : A →+* A} {ψ : B →+* B} {ϖ : A} (g : L →+* B)
  (hg : (g.comp (algebraMap A L)).comp φ = ψ.comp (g.comp (algebraMap A L)))
  {M N : BKFModule φ L ϖ} [Module.Free A N.carrier]

/-- A map of specialized Frobenius modules descends as soon as the underlying
module map does. -/
theorem exists_etaleModule_map_iff (hinj : Function.Injective g)
    (u : (etaleModule g hg).obj M ⟶ (etaleModule g hg).obj N) :
    (∃ f : M ⟶ N, (etaleModule g hg).map f = u) ↔
      ∃ f : M.carrier ⟶ N.carrier, (extendScalars (g.comp (algebraMap A L))).map f = u.hom.f := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f.hom.hom, (etaleModule_map_hom_f g hg f).symm⟩
  rintro ⟨f, hf⟩
  suffices h : (extendScalars ((algebraMap A L).comp φ)).map f ≫ N.linearization.hom =
      M.linearization.hom ≫ (extendScalars (algebraMap A L)).map f by
    refine ⟨homMk f h, FrobeniusModuleCat.hom_ext ?_⟩
    rw [etaleModule_map_hom_f, homMk_hom_hom, hf]
  let := g.toAlgebra
  have : FaithfulSMul L B := (faithfulSMul_iff_algebraMap_injective L B).2 hinj
  have hinjective {P Q : ModuleCat.{u} L} [Module.Free L Q] :
      Function.Injective (fun a : P ⟶ Q ↦ (extendScalars g).map a) := by
    intro a b e
    exact ModuleCat.hom_ext <| (LinearMap.baseChange_inj (S := B) (f := a.hom)
      (g := b.hom)).mp <| congrArg ModuleCat.Hom.hom e
  apply hinjective
  have h := u.hom.h
  rw [← hf] at h
  let T (X : BKFModule φ L ϖ) :=
    (extendScalarsComp' (g.comp (algebraMap A L)) ψ
      (g.comp ((algebraMap A L).comp φ)) hg).inv.app X.carrier ≫
    (extendScalarsComp ((algebraMap A L).comp φ) g).hom.app X.carrier ≫
    (extendScalars g).map X.linearization.hom ≫
    (extendScalarsComp (algebraMap A L) g).inv.app X.carrier
  have e : (extendScalars ψ).map ((extendScalars (g.comp (algebraMap A L))).map f) ≫ T N =
      T M ≫ (extendScalars (g.comp (algebraMap A L))).map f := h
  have h₁ := (extendScalarsComp' (g.comp (algebraMap A L)) ψ
    (g.comp ((algebraMap A L).comp φ)) hg).inv.naturality f
  have h₂ := (extendScalarsComp ((algebraMap A L).comp φ) g).hom.naturality f
  have h₃ := (extendScalarsComp (algebraMap A L) g).inv.naturality f
  simp only [Functor.comp_map] at h₁ h₂ h₃
  simp only [T, Category.assoc] at e
  rw [reassoc_of% h₁, reassoc_of% h₂, ← h₃] at e
  rw [cancel_epi, cancel_epi, ← Category.assoc, ← Category.assoc, cancel_mono] at e
  simpa only [Functor.map_comp] using e

/-- Matrix criterion for descending a morphism of specialized Frobenius modules. -/
theorem exists_etaleModule_map_iff_repr {ι κ : Type*} [Finite κ] (hinj : Function.Injective g)
    (b : Basis ι A M.carrier) (d : Basis κ A N.carrier)
    (u : (etaleModule g hg).obj M ⟶ (etaleModule g hg).obj N) :
    let c := g.comp (algebraMap A L)
    (∃ f : M ⟶ N, (etaleModule g hg).map f = u) ↔
      ∀ i j, (ExtendScalars.basis c d).repr (u.hom.f.hom (ExtendScalars.basis c b i)) j ∈
        Set.range c := by
  intro c
  rw [exists_etaleModule_map_iff g hg hinj]
  exact ExtendScalars.exists_map_eq_iff_repr_mem_range c b d u.hom.f

end TauCeti.BKFModule
