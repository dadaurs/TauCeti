/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberwiseEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.CylinderBoundary

/-!
# Cancelling fibrewise equivalences in homotopies

Let `J : V ⟶ W` be a functor of coCartesian fibrations over a quasicategory which is an equivalence
on the fibres. We show that an equivalence `f ≫ J ⟶ g ≫ J` over the base, for two maps `f` and `g`
to `V` over the base, can be lifted to an equivalence `f ⟶ g` over the base.

## Main results

* `SSet.CoCartesianFunctor.exists_homotopy_of_comp`

## References

* J. Lurie, *Higher Topos Theory*, §2.4.4 and §3.1.3.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MorphismProperty Opposite Simplicial

namespace SSet

variable {S V W K : SSet.{u}} {p : V ⟶ S} {p' : W ⟶ S}

/-- **Trivial fibrations lift homotopies** with prescribed ends and prescribed restriction to a
simplicial subset. -/
lemma exists_homotopy_h_comp_eq_of_rlp_monomorphisms {p : V ⟶ W}
    (hp : (monomorphisms SSet.{u}).rlp p) {f g : K ⟶ V} (H : Homotopy (f ≫ p) (g ≫ p))
    {K₀ : SSet.{u}} (i : K₀ ⟶ K) [Mono i] (s : Homotopy (i ≫ f) (i ≫ g))
    (hs : s.h ≫ p = i ▷ _ ≫ H.h) : ∃ H' : Homotopy f g, H'.h ≫ p = H.h ∧ i ▷ _ ≫ H'.h = s.h := by
  obtain ⟨φ, h₀, h₁, h⟩ := cylinderBoundary.exists_desc f g s.h s.h₀.symm s.h₁.symm
  have sq : CommSq φ (cylinderBoundary i).ι p H.h := ⟨cylinderBoundary.hom_ext
    (by rw [reassoc_of% h₀, cylinderBoundary.inl_ι_assoc, H.h₀])
    (by rw [reassoc_of% h₁, cylinderBoundary.inr_ι_assoc, H.h₁])
    (by rw [reassoc_of% h, cylinderBoundary.side_ι_assoc, hs])⟩
  have := hp _ (monomorphisms.infer_property (cylinderBoundary i).ι)
  exact ⟨.mk' sq.lift
    (by rw [← cylinderBoundary.inl_ι i, Category.assoc, sq.fac_left, h₀])
    (by rw [← cylinderBoundary.inr_ι i, Category.assoc, sq.fac_left, h₁]), sq.fac_right,
    by rw [Homotopy.mk'_h, ← cylinderBoundary.side_ι i, Category.assoc, sq.fac_left, h]⟩

/-- **Fibrewise equivalences can be cancelled in natural equivalences over the base.** If the given
equivalence is constant on a simplicial subset `K₀` on which `f` and `g` agree, then the lift can be
chosen constant on `K₀`. -/
theorem CoCartesianFunctor.exists_homotopy_of_comp [S.Quasicategory] [CoCartesianFibration p]
    [CoCartesianFibration p'] (J : CoCartesianFunctor p p') (hJ : J.IsFiberwiseEquivalence)
    {f g : K ⟶ V} {k : K ⟶ S} (hf : f ≫ p = k) (H : Homotopy (f ≫ J.hom) (g ≫ J.hom))
    (hH : H.h ≫ p' = fst _ _ ≫ k) (hH' : ∀ x, (H.component x).IsEquivalence)
    {K₀ : SSet.{u}} (i : K₀ ⟶ K) [Mono i] (hi : i ≫ f = i ≫ g)
    (hi' : i ▷ _ ≫ H.h = fst _ _ ≫ i ≫ f ≫ J.hom) :
    ∃ H' : Homotopy f g, H'.h ≫ p = fst _ _ ≫ k ∧ (∀ x, (H'.component x).IsEquivalence) ∧
      i ▷ _ ≫ H'.h = fst _ _ ≫ i ≫ f := by
  have := quasicategory_of_innerFibration p
  have := quasicategory_of_innerFibration p'
  obtain ⟨P, r, u, c, hr, hu, hcr, hcu, hur⟩ := J.exists_factorization hJ
  have hP : Quasicategory P :=
    have := (CategoricalFibration.of_rlp_monomorphisms hr).toInnerFibration
    quasicategory_of_innerFibration r
  subst hf
  have hf : (f ≫ c) ≫ u = f ≫ J.hom := by rw [Category.assoc, hcu]
  have hg : (g ≫ c) ≫ u = g ≫ J.hom := by rw [Category.assoc, hcu]
  obtain ⟨H₁, hH₁, hi₁⟩ := exists_homotopy_h_comp_eq_of_rlp_monomorphisms hu
    (f := f ≫ c) (g := g ≫ c) (.mk' H.h (H.h₀.trans hf.symm) (H.h₁.trans hg.symm)) i
    (.mk' (fst _ _ ≫ i ≫ f ≫ c) (by rw [← Category.assoc, ι₀_fst, Category.id_comp])
      (by rw [← Category.assoc, ι₁_fst, Category.id_comp, reassoc_of% hi]))
    (by rw [Homotopy.mk'_h, Homotopy.mk'_h, hi', Category.assoc, Category.assoc, hf])
  let H₂ := H₁.postcomp r
  refine ⟨.mk' H₂.h (H₂.h₀.trans (by rw [Category.assoc, hcr, Category.comp_id]))
    (H₂.h₁.trans (by rw [Category.assoc, hcr, Category.comp_id])), ?_, fun x ↦ ?_, ?_⟩
  · refine (congrArg (· ≫ p) (Homotopy.postcomp_h H₁ r)).trans ?_
    rw [Category.assoc, ← hur, ← Category.assoc, hH₁]
    exact hH
  · have h₁ : (H₁.component x).IsEquivalence := by
      refine ((QCat.IsCategoricalEquivalence.of_rlp_monomorphisms (X := ⟨P, inferInstance⟩)
        (Y := ⟨W, inferInstance⟩) (p := ObjectProperty.homMk u) hu).isEquivalence_map_iff _).1 ?_
      refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (hH' x)
      rw [Edge.map_edge, Homotopy.component_edge, Homotopy.component_edge, ← yonedaEquiv_comp,
        Category.assoc]
      exact congrArg (fun a ↦ yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ a)) hH₁.symm
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (h₁.map r)
    rw [Edge.map_edge, Homotopy.component_edge, Homotopy.component_edge, ← yonedaEquiv_comp,
      Category.assoc]
    exact congrArg (fun a ↦ yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ a))
      (Homotopy.postcomp_h H₁ r).symm
  · refine (congrArg (i ▷ Δ[1] ≫ ·) (Homotopy.postcomp_h H₁ r)).trans ?_
    rw [reassoc_of% hi₁, Homotopy.mk'_h, Category.assoc, Category.assoc, Category.assoc, hcr,
      Category.comp_id]

end SSet

end
