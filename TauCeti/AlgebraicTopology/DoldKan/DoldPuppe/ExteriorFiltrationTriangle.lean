/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DoldKan.DoldPuppe.Connective
public import TauCeti.AlgebraicTopology.DoldKan.DoldPuppe.ExteriorFiltration
public import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Sequence
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-!
# Distinguished triangles of the Dold–Puppe exterior filtration

For the exterior filtration of DerivedModuleAlgebra §0.17, the inclusions between consecutive
steps extend to distinguished triangles. We transport the short exact sequence triangle along
the Alexander–Whitney equivalence. The connecting arrow is the signed boundary of
`DerivedCategory.triangleOfSES` after the inverse comparison, with cohomological shift `[1]`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Pretriangulated MonoidalCategory ComplexShape
open DerivedCategory ModuleCat.exteriorPower

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]
  {S : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ)}
  (hS : S.ShortExact) [∀ n, Projective (S.X₃.X n)]

/-- The Alexander–Whitney identification of the exterior graded piece in the derived category.
The tensor product is formed on the nonnegative Dold–Puppe complexes. -/
def doldPuppeExteriorFiltrationGradedIso (i j : ℕ) :
    (ofChains (ModuleCat R)).obj (cokernel (doldPuppeFiltrationInclusion S.f
      (i + j) (Nat.le_succ i))) ≅
    (ofChains (ModuleCat R)).obj
      ((functor R i).doldPuppeFunctor.obj S.X₁ ⊗ (functor R j).doldPuppeFunctor.obj S.X₃) :=
  asIso (Q.map (HomologicalComplex.extendMap
    (hS.doldPuppeExteriorFiltrationGradedEquiv i j).hom embeddingDownNat))

/-- The triangle with first arrow the filtration inclusion and second arrow the quotient map
followed by Alexander–Whitney. -/
@[simps! obj₁ obj₂ obj₃ mor₁ mor₂ mor₃]
def doldPuppeExteriorFiltrationTriangle (i j : ℕ) : Triangle (DerivedCategory (ModuleCat.{u} R)) :=
  let f := doldPuppeFiltrationInclusion S.f (i + j) (Nat.le_succ i)
  let e := hS.doldPuppeExteriorFiltrationGradedIso i j
  Triangle.mk ((ofChains _).map f) ((ofChains _).map (cokernel.π f) ≫ e.hom)
    (e.inv ≫ triangleOfSESδ ((TauCeti.cokernelSequence_shortExact f).extend embeddingDownNat))

/-- **The exterior filtration triangles.** For each `i + j = n` the inclusion from step `i + 1`
to step `i` has as its cone the tensor product of the Dold–Puppe complexes for the two end
terms in weights `i` and `j`. -/
theorem doldPuppeExteriorFiltrationTriangle_distinguished (i j : ℕ) :
    hS.doldPuppeExteriorFiltrationTriangle i j ∈ distTriang (DerivedCategory (ModuleCat.{u} R)) := by
  let f := doldPuppeFiltrationInclusion S.f (i + j) (Nat.le_succ i)
  have h := (TauCeti.cokernelSequence_shortExact f).extend embeddingDownNat
  let e := hS.doldPuppeExteriorFiltrationGradedIso i j
  refine isomorphic_distinguished _ (triangleOfSES_distinguished h) _ (Iso.symm ?_)
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e ?_ ?_ ?_
  · exact (Category.comp_id (triangleOfSES h).mor₁).trans
      (Category.id_comp (triangleOfSES h).mor₁).symm
  · exact (Category.id_comp ((triangleOfSES h).mor₂ ≫ e.hom)).symm
  · change triangleOfSESδ h ≫ (𝟙 _)⟦(1 : ℤ)⟧' = e.hom ≫ e.inv ≫ triangleOfSESδ h
    rw [Functor.map_id, Category.comp_id]
    exact (e.hom_inv_id_assoc (triangleOfSESδ h)).symm

end CategoryTheory.ShortComplex.ShortExact
