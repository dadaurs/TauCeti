/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Basic
import Mathlib.CategoryTheory.LiftingProperties.Limits
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.PostcompositionComposition
import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.HomotopyInvariance

/-!
# The Segal condition does not depend on the lifts of the inert projections

Let `p : X ⟶ N(Fin_*)` be an inner fibration and let `y` be a vertex over `⟨n⟩`. Two families of
`p`-coCartesian lifts of the inert projections `ρ i` starting at `y` differ by equivalences between
their targets. Postcomposition with these equivalences identifies the two Segal maps up to
homotopy, so that one is a weak equivalence as soon as the other one is
(`SSet.InertProjectionLifts.weakEquivalence_segalMap_iff`). Hence the Segal condition in the
definition of an `∞`-operad may be checked on one family of lifts
(`SSet.InfinityOperad.of_exists_weakEquivalence_segalMap`).

## References

* J. Lurie, *Higher Algebra*, Definition 2.1.1.10.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite Simplicial TauCeti

namespace SSet

open modelCategoryQuillen

variable {X : SSet.{u}}

/-- A finite product of trivial fibrations is a weak equivalence. -/
private lemma weakEquivalence_piMap_of_rlp {n : ℕ} {A B : Fin n → SSet.{u}} {f : ∀ i, A i ⟶ B i}
    (hf : ∀ i, (monomorphisms SSet.{u}).rlp (f i)) : WeakEquivalence (Limits.Pi.map f) :=
  weakEquivalence_of_rlp_monomorphisms fun _ _ j hj ↦ by
    have (i : Fin n) : HasLiftingProperty j (f i) := hf i j hj
    infer_instance

namespace rightMappingSpaceOver

variable {C : Type u} [SmallCategory C] {p : X ⟶ nerve C} [Quasicategory X] {x y z w : X _⦋0⦌}

/-- Relative form of `SSet.rightMappingSpace.exists_sections_of_compStruct`. -/
theorem exists_sections_of_compStruct {f : Edge y z} {h : Edge z w} {g : Edge y w}
    (t : Edge.CompStruct f h g) (e : Edge (p.app _ x) (p.app _ y))
    {e₁ : Edge (p.app _ x) (p.app _ z)} {e₂ : Edge (p.app _ x) (p.app _ w)}
    (h₁ : nerve.homEquiv e ≫ nerve.homEquiv (f.map p) = nerve.homEquiv e₁)
    (h₂ : nerve.homEquiv e ≫ nerve.homEquiv (g.map p) = nerve.homEquiv e₂)
    (h₃ : nerve.homEquiv e₁ ≫ nerve.homEquiv (h.map p) = nerve.homEquiv e₂) :
    ∃ (a : (rightMappingSpaceOver p e : SSet.{u}) ⟶ (postcompSpace f e : SSet.{u}))
      (b : (rightMappingSpaceOver p e : SSet.{u}) ⟶ (postcompSpace g e : SSet.{u}))
      (c : (rightMappingSpaceOver p e : SSet.{u}) ⟶ (postcompSpace h e₁ : SSet.{u})),
      a ≫ postcompSpace.src f e = 𝟙 _ ∧ b ≫ postcompSpace.src g e = 𝟙 _ ∧
        c ≫ postcompSpace.src h e₁ = a ≫ postcompSpace.tgt f e h₁ ∧
          c ≫ postcompSpace.tgt h e₁ h₃ = b ≫ postcompSpace.tgt g e h₂ := by
  obtain ⟨a, b, c, ha, hb, hc, hd⟩ := rightMappingSpace.exists_sections_of_compStruct (x := x) t
  let a' := postcompSpace.lift f e (𝟙 _) ((rightMappingSpaceOver p e).ι ≫ a) (by simp [ha])
  let b' := postcompSpace.lift g e (𝟙 _) ((rightMappingSpaceOver p e).ι ≫ b) (by simp [hb])
  refine ⟨a', b', postcompSpace.lift h e₁ (a' ≫ postcompSpace.tgt f e h₁)
    ((rightMappingSpaceOver p e).ι ≫ c) (by simp [a', hc]), by simp [a'], by simp [b'],
    by simp, ?_⟩
  rw [← cancel_mono (rightMappingSpaceOver p e₂).ι]
  simp [b', hd]

end rightMappingSpaceOver

namespace InertProjectionLifts

variable {p : X ⟶ nerve FinPointed.{u}} [InnerFibration p] {n : FinPointed.{u}} {y : X _⦋0⦌}

/-- If the Segal map of one family of coCartesian lifts of the inert projections is a weak
equivalence, so is the one of any other family with the same source. -/
theorem weakEquivalence_segalMap_iff (L L' : InertProjectionLifts p n y) (x : X _⦋0⦌)
    (e : Edge (p.app _ x) (p.app _ y)) :
    WeakEquivalence (L.segalMap x e) ↔ WeakEquivalence (L'.segalMap x e) := by
  have := quasicategory_of_innerFibration p
  have hm {t : (nerve FinPointed.{u}) _⦋0⦌} {z : X _⦋0⦌} (hz : p.app _ z = t) :
      z ∈ (fiber p t).obj _ := by
    simp [mem_fiber_iff, hz, SimplexCategory.const_eq_id]
  -- Compare the two families by equivalences between their targets.
  have hg (i : Fin n.len) : ∃ g : Edge (L.color i) (L'.color i), g.IsEquivalence ∧
      Nonempty (Edge.CompStruct (L.edge i) g (L'.edge i)) := by
    obtain ⟨g, hg, c, -⟩ := Edge.IsCoCartesian.exists_isEquivalence
      (y := ⟨L.color i, hm (L.app_color i)⟩)
      (y' := ⟨L'.color i, hm (L'.app_color i)⟩)
      (L.isCoCartesian i) (L'.isCoCartesian i) ((L'.map_edge i).trans (L.map_edge i).symm)
    exact ⟨g.map (fiber p _).ι, hg.map _, ⟨c⟩⟩
  choose g hg t using hg
  have h₃ (i : Fin n.len) := (Equiv.apply_symm_apply nerve.homEquiv
      (nerve.homEquiv e ≫ nerve.homEquiv ((L.edge i).map p))).symm
  have h₂ (i : Fin n.len) := (Equiv.apply_symm_apply nerve.homEquiv
      (nerve.homEquiv e ≫ nerve.homEquiv ((L'.edge i).map p))).symm
  have h₁ (i : Fin n.len) : nerve.homEquiv (nerve.homEquiv.symm
      (nerve.homEquiv e ≫ nerve.homEquiv ((L.edge i).map p))) ≫ nerve.homEquiv ((g i).map p) =
      nerve.homEquiv (nerve.homEquiv.symm
        (nerve.homEquiv e ≫ nerve.homEquiv ((L'.edge i).map p))) := by
    rw [← h₂, ← h₃, Category.assoc]
    exact congrArg (nerve.homEquiv e ≫ ·) (nerve.homEquiv_comp ((t i).some.map p))
  choose a b c ha hb hc hd using fun i ↦ rightMappingSpaceOver.exists_sections_of_compStruct
    (t i).some e (h₃ i) (h₂ i) (h₁ i)
  obtain ⟨H⟩ := L.exists_homotopy_segalMap x e a ha
  obtain ⟨H'⟩ := L'.exists_homotopy_segalMap x e b hb
  rw [← weakEquivalence_iff_of_homotopy H, ← weakEquivalence_iff_of_homotopy H']
  have hs : WeakEquivalence (Limits.Pi.map fun i ↦
      rightMappingSpaceOver.postcompSpace.src (g i) (nerve.homEquiv.symm
        (nerve.homEquiv e ≫ nerve.homEquiv ((L.edge i).map p)))) :=
    weakEquivalence_piMap_of_rlp fun i ↦ rightMappingSpaceOver.postcompSpace.rlp_src (g i) _
  have ht : WeakEquivalence (Limits.Pi.map fun i ↦
      rightMappingSpaceOver.postcompSpace.tgt (g i) _ (h₁ i)) :=
    weakEquivalence_piMap_of_rlp fun i ↦
      rightMappingSpaceOver.postcompSpace.rlp_tgt (g i) (hg i) _ (h₁ i)
  have hs' : Pi.lift c ≫ Limits.Pi.map (fun i ↦
      rightMappingSpaceOver.postcompSpace.src (g i) _) =
      Pi.lift fun i ↦ a i ≫ rightMappingSpaceOver.postcompSpace.tgt (L.edge i) e (h₃ i) :=
    Pi.hom_ext _ _ fun i ↦ by simp [hc]
  have ht' : Pi.lift c ≫ Limits.Pi.map (fun i ↦
      rightMappingSpaceOver.postcompSpace.tgt (g i) _ (h₁ i)) =
      Pi.lift fun i ↦ b i ≫ rightMappingSpaceOver.postcompSpace.tgt (L'.edge i) e (h₂ i) :=
    Pi.hom_ext _ _ fun i ↦ by simp [hd]
  rw [← hs', ← ht', weakEquivalence_postcomp_iff, weakEquivalence_postcomp_iff]

end InertProjectionLifts

/-- To check that an inner fibration with coCartesian lifts of inert maps is an `∞`-operad, it
suffices to exhibit, for every vertex over `⟨n⟩`, one family of lifts of the inert projections whose
Segal maps are weak equivalences. -/
theorem InfinityOperad.of_exists_weakEquivalence_segalMap (p : X ⟶ nerve FinPointed.{u})
    [InnerFibration p] [HasInertCoCartesianLifts p]
    (h₁ : ∀ (n : FinPointed.{u}) (c : Fin n.len → X _⦋0⦌),
      (∀ i, p.app _ (c i) = (FinPointed.mk 1).vertex) →
        ∃ (y : X _⦋0⦌) (L : InertProjectionLifts p n y), L.color = c)
    (h₂ : ∀ (n : FinPointed.{u}) (y : X _⦋0⦌), p.app _ y = n.vertex →
      ∃ L : InertProjectionLifts p n y, ∀ (x : X _⦋0⦌) (e : Edge (p.app _ x) (p.app _ y)),
        WeakEquivalence (L.segalMap x e)) :
    InfinityOperad p where
  exists_inertProjectionLifts := h₁
  weakEquivalence_segalMap {n y} L x e := by
    obtain ⟨L', h⟩ := h₂ n y L.app_eq
    exact (L'.weakEquivalence_segalMap_iff L x e).1 (h x e)

end SSet
