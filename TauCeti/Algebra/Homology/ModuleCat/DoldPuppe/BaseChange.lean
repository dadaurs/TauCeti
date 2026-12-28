/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import TauCeti.Algebra.Category.ModuleCat.DividedPower.BaseChange
public import TauCeti.Algebra.Category.ModuleCat.ExteriorPower.BaseChange
public import TauCeti.Algebra.Category.ModuleCat.SymmetricPower.BaseChange
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
public import TauCeti.AlgebraicTopology.DoldKan.DoldPuppe.BaseChange
import TauCeti.Algebra.Homology.Functor.Extend
import TauCeti.Algebra.Homology.ModuleCat.Extend
import TauCeti.AlgebraicTopology.DoldKan.Projective.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.Projective

/-!
# Derived base change for Dold–Puppe powers

Let `K` be a nonnegative chain complex of projective modules over a commutative ring `R`.
After denormalization, applying a power functor levelwise and taking alternating faces,
we place homological degree `i` in cohomological degree `-i`. The resulting complex is
K-flat since each of the three power functors preserves projective modules. Thus its derived
extension to any `R`-algebra `S` is computed by degreewise extension, and the Dold–Puppe
base change square identifies the result with the power of the extended chain model.
-/

public noncomputable section

universe u w w'

open CategoryTheory ComplexShape AlgebraicTopology.DoldKan
open scoped Simplicial

namespace TauCeti.DerivedDeRham

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} S)]

section General

variable {P : ModuleCat.{u} R ⥤ ModuleCat.{u} R} {T : ModuleCat.{u} S ⥤ ModuleCat.{u} S}
  (e : P ⋙ ModuleCat.extendScalars f ≅ ModuleCat.extendScalars f ⋙ T)

/-- The natural base change map obtained by applying the derived counit to the Dold–Puppe
model, then using the levelwise comparison after denormalization. -/
def doldPuppeBaseChangeHom :
    P.doldPuppeFunctor ⋙ embeddingDownNat.extendFunctor _ ⋙ DerivedCategory.Q ⋙
        derivedExtendScalars.{u, w, w'} f ⟶
      (ModuleCat.extendScalars f).mapHomologicalComplex _ ⋙ T.doldPuppeFunctor ⋙
        embeddingDownNat.extendFunctor _ ⋙ DerivedCategory.Q :=
  Functor.whiskerLeft P.doldPuppeFunctor
    (Functor.whiskerLeft (embeddingDownNat.extendFunctor _) (derivedExtendScalarsCounit f)) ≫
  Functor.whiskerLeft P.doldPuppeFunctor
    (Functor.whiskerRight
      ((ModuleCat.extendScalars f).mapHomologicalComplexExtendIso embeddingDownNat).hom
      DerivedCategory.Q) ≫
  Functor.whiskerRight (Functor.doldPuppeBaseChangeIso e).hom
    (embeddingDownNat.extendFunctor _ ⋙ DerivedCategory.Q)

/-- If the terms of the Dold–Puppe model are flat, the derived counit and hence the
comparison map are isomorphisms. -/
lemma isIso_doldPuppeBaseChangeHom_app (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (h : ∀ i, Module.Flat R ((P.doldPuppeFunctor.obj K).X i)) :
    IsIso ((doldPuppeBaseChangeHom.{u, w, w'} f e).app K) := by
  let L := P.doldPuppeFunctor.obj K
  have hL : CochainComplex.IsKFlat (L.extend embeddingDownNat) :=
    CochainComplex.isKFlat_of_boundedAbove_flat_moduleCat _ 0
      (L.flat_extend_X embeddingDownNat)
  change IsIso ((derivedExtendScalarsCounit f).app (L.extend embeddingDownNat) ≫
    DerivedCategory.Q.map
      (((ModuleCat.extendScalars f).mapHomologicalComplexExtendIso embeddingDownNat).hom.app L) ≫
    (embeddingDownNat.extendFunctor _ ⋙ DerivedCategory.Q).map
      ((Functor.doldPuppeBaseChangeIso e).hom.app K))
  infer_instance

/-- A base change square on modules gives an isomorphism in the derived category on
every chain model for which the levelwise values are flat. -/
def doldPuppeBaseChangeIso (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (h : ∀ i, Module.Flat R ((P.doldPuppeFunctor.obj K).X i)) :
    (derivedExtendScalars.{u, w, w'} f).obj
      (DerivedCategory.Q.obj ((P.doldPuppeFunctor.obj K).extend embeddingDownNat)) ≅
    DerivedCategory.Q.obj ((T.doldPuppeFunctor.obj
      (((ModuleCat.extendScalars f).mapHomologicalComplex _).obj K)).extend embeddingDownNat) := by
  have := isIso_doldPuppeBaseChangeHom_app f e K h
  exact asIso ((doldPuppeBaseChangeHom f e).app K)

end General

variable (n : ℕ) (K : ChainComplex (ModuleCat.{u} R) ℕ) [∀ i, Projective (K.X i)]

/-- Derived exterior powers on projective chain models commute with arbitrary base change. -/
def exteriorPowerBaseChangeIso :
    (derivedExtendScalars.{u, w, w'} f).obj (DerivedCategory.Q.obj
      (((ModuleCat.exteriorPower.functor.{u} R n).doldPuppeFunctor.obj K).extend embeddingDownNat)) ≅
    DerivedCategory.Q.obj (((ModuleCat.exteriorPower.functor.{u} S n).doldPuppeFunctor.obj
      (((ModuleCat.extendScalars f).mapHomologicalComplex _).obj K)).extend embeddingDownNat) :=
  doldPuppeBaseChangeIso f (extendScalarsExteriorPowerNatIso.{u, u, u} f n) K fun i ↦ by
    change Module.Flat R (⋀[R]^n ((Γ₀.obj K) _⦋i⦌))
    infer_instance

/-- Derived divided powers on projective chain models commute with arbitrary base change. -/
def dividedPowerBaseChangeIso :
    (derivedExtendScalars.{u, w, w'} f).obj (DerivedCategory.Q.obj
      (((ModuleCat.dividedPower.functor.{u} R n).doldPuppeFunctor.obj K).extend embeddingDownNat)) ≅
    DerivedCategory.Q.obj (((ModuleCat.dividedPower.functor.{u} S n).doldPuppeFunctor.obj
      (((ModuleCat.extendScalars f).mapHomologicalComplex _).obj K)).extend embeddingDownNat) :=
  doldPuppeBaseChangeIso f (RingHom.extendScalarsDividedPowerNatIso.{u, u, u} f n) K fun i ↦ by
    change Module.Flat R (((Γ₀.obj K) _⦋i⦌).dividedPower n)
    infer_instance

/-- Derived symmetric powers on projective chain models commute with arbitrary base change. -/
def symmetricPowerBaseChangeIso :
    (derivedExtendScalars.{u, w, w'} f).obj (DerivedCategory.Q.obj
      (((ModuleCat.symmetricPower.functor.{u} R n).doldPuppeFunctor.obj K).extend embeddingDownNat)) ≅
    DerivedCategory.Q.obj (((ModuleCat.symmetricPower.functor.{u} S n).doldPuppeFunctor.obj
      (((ModuleCat.extendScalars f).mapHomologicalComplex _).obj K)).extend embeddingDownNat) :=
  doldPuppeBaseChangeIso f (RingHom.extendScalarsSymmetricPowerNatIso.{u, u, u} f n) K fun i ↦ by
    let M := (Γ₀.obj K) _⦋i⦌
    have : Module.Projective R (SymmetricAlgebra.homogeneousSubmodule R M n) :=
      .of_split _ _ (homogeneousProj_comp_subtype (SymmetricAlgebra.homogeneousSubmodule R M) n)
    exact Module.Flat.of_projective (R := R) (M := ↥(SymmetricAlgebra.homogeneousSubmodule R M n))

/-- The exterior power comparison is the component of the natural base change map. -/
@[simp]
lemma exteriorPowerBaseChangeIso_hom :
    (exteriorPowerBaseChangeIso.{u, w, w'} f n K).hom =
      (doldPuppeBaseChangeHom f (extendScalarsExteriorPowerNatIso.{u, u, u} f n)).app K :=
  (rfl)

/-- The divided power comparison is the component of the natural base change map. -/
@[simp]
lemma dividedPowerBaseChangeIso_hom :
    (dividedPowerBaseChangeIso.{u, w, w'} f n K).hom =
      (doldPuppeBaseChangeHom f (RingHom.extendScalarsDividedPowerNatIso.{u, u, u} f n)).app K :=
  (rfl)

/-- The symmetric power comparison is the component of the natural base change map. -/
@[simp]
lemma symmetricPowerBaseChangeIso_hom :
    (symmetricPowerBaseChangeIso.{u, w, w'} f n K).hom =
      (doldPuppeBaseChangeHom f (RingHom.extendScalarsSymmetricPowerNatIso.{u, u, u} f n)).app K :=
  (rfl)

end TauCeti.DerivedDeRham
