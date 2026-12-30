/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberwiseEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component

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

/-- **Trivial fibrations lift homotopies** with prescribed ends. -/
lemma exists_homotopy_h_comp_eq_of_rlp_monomorphisms {p : V ⟶ W}
    (hp : (monomorphisms SSet.{u}).rlp p) {f g : K ⟶ V} (H : Homotopy (f ≫ p) (g ≫ p)) :
    ∃ H' : Homotopy f g, H'.h ≫ p = H.h := by
  let A₀ := Subcomplex.range (ι₀ : K ⟶ K ⊗ Δ[1])
  let A₁ := Subcomplex.range (ι₁ : K ⟶ K ⊗ Δ[1])
  have hsq := (show Subcomplex.BicartSq ⊥ A₀ A₁ (A₀ ⊔ A₁) from
    ⟨rfl, range_ι₀_inf_range_ι₁⟩).isPushout
  let φ : ((A₀ ⊔ A₁ : (K ⊗ Δ[1]).Subcomplex) : SSet.{u}) ⟶ V :=
    hsq.desc (A₀.ι ≫ fst _ _ ≫ f) (A₁.ι ≫ fst _ _ ≫ g) (Subcomplex.isInitialBot.hom_ext _ _)
  have h₀ : ι₀ = Subcomplex.toRange ι₀ ≫ Subcomplex.homOfLE le_sup_left ≫ (A₀ ⊔ A₁).ι := by
    simp [A₀]
  have h₁ : ι₁ = Subcomplex.toRange ι₁ ≫ Subcomplex.homOfLE le_sup_right ≫ (A₀ ⊔ A₁).ι := by
    simp [A₁]
  have sq : CommSq φ (A₀ ⊔ A₁).ι p H.h := ⟨hsq.hom_ext
    (by
      rw [← cancel_epi (Subcomplex.toRange ι₀), hsq.inl_desc_assoc, ← Category.assoc,
        ← Category.assoc, ← Category.assoc]
      refine Eq.trans ?_ (H.h₀.symm.trans (congrArg (· ≫ H.h) h₀))
      simp [A₀])
    (by
      rw [← cancel_epi (Subcomplex.toRange ι₁), hsq.inr_desc_assoc]
      refine Eq.trans ?_ (H.h₁.symm.trans (congrArg (· ≫ H.h) h₁))
      simp [A₁])⟩
  have := hp _ (monomorphisms.infer_property (A₀ ⊔ A₁).ι)
  refine ⟨.mk' sq.lift ?_ ?_, sq.fac_right⟩
  · rw [h₀, Category.assoc, Category.assoc, sq.fac_left]
    simp [φ, A₀, hsq.inl_desc]
  · rw [h₁, Category.assoc, Category.assoc, sq.fac_left]
    simp [φ, A₁, hsq.inr_desc]

/-- **Fibrewise equivalences can be cancelled in natural equivalences over the base.** -/
theorem CoCartesianFunctor.exists_homotopy_of_comp [S.Quasicategory] [CoCartesianFibration p]
    [CoCartesianFibration p'] (J : CoCartesianFunctor p p') (hJ : J.IsFiberwiseEquivalence)
    {f g : K ⟶ V} {k : K ⟶ S} (hf : f ≫ p = k) (H : Homotopy (f ≫ J.hom) (g ≫ J.hom))
    (hH : H.h ≫ p' = fst _ _ ≫ k) (hH' : ∀ x, (H.component x).IsEquivalence) :
    ∃ H' : Homotopy f g, H'.h ≫ p = fst _ _ ≫ k ∧ ∀ x, (H'.component x).IsEquivalence := by
  have := quasicategory_of_innerFibration p
  have := quasicategory_of_innerFibration p'
  obtain ⟨P, r, u, c, hr, hu, hcr, hcu, hur⟩ := J.exists_factorization hJ
  have hP : Quasicategory P :=
    have := (CategoricalFibration.of_rlp_monomorphisms hr).toInnerFibration
    quasicategory_of_innerFibration r
  subst hf
  have hf : (f ≫ c) ≫ u = f ≫ J.hom := by rw [Category.assoc, hcu]
  have hg : (g ≫ c) ≫ u = g ≫ J.hom := by rw [Category.assoc, hcu]
  obtain ⟨H₁, hH₁⟩ := exists_homotopy_h_comp_eq_of_rlp_monomorphisms hu
    (f := f ≫ c) (g := g ≫ c) (.mk' H.h (H.h₀.trans hf.symm) (H.h₁.trans hg.symm))
  let H₂ := H₁.postcomp r
  refine ⟨.mk' H₂.h (H₂.h₀.trans (by rw [Category.assoc, hcr, Category.comp_id]))
    (H₂.h₁.trans (by rw [Category.assoc, hcr, Category.comp_id])), ?_, fun x ↦ ?_⟩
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

end SSet

end
