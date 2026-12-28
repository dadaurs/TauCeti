/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.DerivabilityStructure
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Basic
public import TauCeti.AlgebraicTopology.DoldKan.DoldPuppe.ExteriorFiltrationTriangle
import TauCeti.Algebra.Homology.ModuleCat.KFlat.Basic
import TauCeti.Algebra.Homology.Monoidal.ExteriorFiltrationTensor
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Derived tensor products in the Dold–Puppe exterior filtration

For a short exact sequence of nonnegative complexes with degreewise projective quotient,
the successive cofibres of the exterior filtration are derived tensor products. Indeed,
the Dold–Puppe exterior powers of the quotient are themselves degreewise projective and
their extensions to cochains are K-flat. The comparison uses extension by zero, the
Alexander–Whitney equivalence, and the derived tensor counit.

This gives the derived tensor comparison for short exact models in DerivedModuleAlgebra §0.17.
-/

public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Pretriangulated MonoidalCategory ComplexShape
open DerivedCategory ModuleCat.exteriorPower

variable {R : Type u} [CommRing R]

/-- The Dold–Puppe exterior powers of a complex of projectives have projective terms.
This uses projectivity of both the denormalization and its ordinary exterior powers. -/
theorem ModuleCat.exteriorPower.projective_doldPuppeFunctor_X
    (L : ChainComplex (ModuleCat.{u} R) ℕ) [∀ n, Projective (L.X n)] (i n : ℕ) :
    Projective (((functor.{u} R i).doldPuppeFunctor.obj L).X n) := by
  rw [Functor.doldPuppeFunctor_obj_X]
  refine @ModuleCat.projective_of_categoryTheory_projective _ _ _ ?_
  exact _root_.exteriorPower.instProjective (R := R)
    (M := (Idempotents.DoldKan.Γ.obj L).obj (Opposite.op (SimplexCategory.mk n))) i

variable [HasDerivedCategory (ModuleCat.{u} R)]

/-- Compute the derived tensor product on nonnegative chain models when the second model
has projective terms. -/
def DerivedCategory.ofChainsTensorIso (K L : ChainComplex (ModuleCat.{u} R) ℕ)
    [∀ n, Projective (L.X n)] :
    (ofChains (ModuleCat R)).obj (K ⊗ L) ≅
      ((TauCeti.derivedTensor (ModuleCat R)).obj ((ofChains _).obj K)).obj ((ofChains _).obj L) := by
  have := CochainComplex.isKFlat_of_boundedAbove_flat_moduleCat
    (L.extend embeddingDownNat) 0 (fun _ ↦ inferInstance)
  exact Q.mapIso (K.extendTensorIso L) ≪≫
    (CochainComplex.derivedTensorKFlatRightIso (K.extend embeddingDownNat)
      (L.extend embeddingDownNat)).symm

namespace CategoryTheory.ShortComplex.ShortExact

variable {S : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ)}
  (hS : S.ShortExact) [∀ n, Projective (S.X₃.X n)]

/-- **The derived graded piece of the exterior filtration.** It is the derived tensor of
the two Dold–Puppe exterior powers of the end terms. -/
def exteriorFiltrationDerivedGradedIso (i j : ℕ) :
    (ofChains (ModuleCat R)).obj (cokernel (doldPuppeFiltrationInclusion S.f
      (i + j) (Nat.le_succ i))) ≅
    ((TauCeti.derivedTensor (ModuleCat R)).obj
      ((ofChains _).obj ((functor.{u} R i).doldPuppeFunctor.obj S.X₁))).obj
        ((ofChains _).obj ((functor.{u} R j).doldPuppeFunctor.obj S.X₃)) := by
  have := projective_doldPuppeFunctor_X S.X₃ j
  exact hS.doldPuppeExteriorFiltrationGradedIso i j ≪≫ ofChainsTensorIso _ _

/-- Filtration triangle with the derived tensor comparison on the third vertex. -/
@[expose, simps! obj₁ obj₂ obj₃ mor₁ mor₂ mor₃]
def exteriorFiltrationDerivedTriangle (i j : ℕ) : Triangle (DerivedCategory (ModuleCat.{u} R)) :=
  let f := doldPuppeFiltrationInclusion S.f (i + j) (Nat.le_succ i)
  let e := hS.exteriorFiltrationDerivedGradedIso i j
  Triangle.mk ((ofChains _).map f) ((ofChains _).map (cokernel.π f) ≫ e.hom)
    (e.inv ≫ triangleOfSESδ ((TauCeti.cokernelSequence_shortExact f).extend embeddingDownNat))

/-- The triangles with third vertex the derived tensor product are distinguished, with
the boundary induced from the short exact sequence of filtration steps. -/
theorem exteriorFiltrationDerivedTriangle_distinguished (i j : ℕ) :
    hS.exteriorFiltrationDerivedTriangle i j ∈ distTriang (DerivedCategory (ModuleCat.{u} R)) := by
  let f := doldPuppeFiltrationInclusion S.f (i + j) (Nat.le_succ i)
  have h := (TauCeti.cokernelSequence_shortExact f).extend embeddingDownNat
  let e := hS.exteriorFiltrationDerivedGradedIso i j
  refine isomorphic_distinguished _ (triangleOfSES_distinguished h) _ (Iso.symm ?_)
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e ?_ ?_ ?_
  · exact (Category.comp_id (triangleOfSES h).mor₁).trans
      (Category.id_comp (triangleOfSES h).mor₁).symm
  · exact (Category.id_comp ((triangleOfSES h).mor₂ ≫ e.hom)).symm
  · change triangleOfSESδ h ≫ (𝟙 _)⟦(1 : ℤ)⟧' = e.hom ≫ e.inv ≫ triangleOfSESδ h
    rw [Functor.map_id, Category.comp_id]
    exact (e.hom_inv_id_assoc (triangleOfSESδ h)).symm

end CategoryTheory.ShortComplex.ShortExact
