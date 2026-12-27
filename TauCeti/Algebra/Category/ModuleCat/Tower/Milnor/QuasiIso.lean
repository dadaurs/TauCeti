/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Milnor.Naturality
public import TauCeti.Algebra.Homology.HomologySequenceLemmas

/-!
# Quasi-isomorphisms on inverse limits of complexes

A pointwise quasi-isomorphism induces a quasi-isomorphism on products.
If both tower shifts are surjective degreewise, comparison of the two
product sequences gives the result on inverse limits, with no finiteness
or Mittag-Leffler condition on the homology towers.
-/

public section

namespace TauCeti.ComplexTower

open CategoryTheory Limits Opposite HomologicalComplex

universe v u w

variable {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
  {C D : ComplexTower.{v} R c} (f : C ⟶ D) (hf : ∀ n, QuasiIso (f.app n))

include hf in
theorem quasiIso_productComplexMap : QuasiIso (productComplexMap f) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  let g := Functor.whiskerRight f (homologyFunctor _ c i)
  have hg (n : ℕ) : Function.Bijective (g.app (op n)).hom := by
    have := hf (op n)
    exact (ConcreteCategory.isIso_iff_bijective (homologyMap (f.app (op n)) i)).mp inferInstance
  have hp : Function.Bijective (ModuleTower.productMap g) :=
    ⟨ModuleTower.productMap_injective fun n ↦ (hg n).injective,
      ModuleTower.productMap_surjective fun n ↦ (hg n).surjective⟩
  have h : Function.Bijective ((D.productHomologyEquiv i).toLinearMap ∘ₗ
      (homologyMap (productComplexMap f) i).hom) := by
    rw [productHomologyEquiv_naturality]
    exact hp.comp (C.productHomologyEquiv i).bijective
  refine ⟨fun x y he ↦ h.injective (congrArg (D.productHomologyEquiv i) he), fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := h.surjective (D.productHomologyEquiv i y)
  exact ⟨x, (D.productHomologyEquiv i).injective hx⟩

include hf in
theorem quasiIso_limComplexMap (hC : ∀ i, Function.Surjective (C.term i).shift)
    (hD : ∀ i, Function.Surjective (D.term i).shift) :
    QuasiIso (limComplexMap f) := by
  rw [← shortComplexMap_τ₁]
  apply HomologySequence.quasiIso_τ₁ (shortComplexMap f)
    (shortComplex_shortExact hC) (shortComplex_shortExact hD)
  · rw [shortComplexMap_τ₂]
    exact quasiIso_productComplexMap f hf
  · rw [shortComplexMap_τ₃]
    exact quasiIso_productComplexMap f hf

end TauCeti.ComplexTower
