/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.SpanRestriction
import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.WideSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare

/-!
# Reassembling correspondences from invertible families of spans

Under projection to the interval diagram of the one-simplex, any coordinate
rectangle is constant in at least one direction. The two opposite sides
in that direction act by equivalences, giving the pullback condition.
For a moving right leg, the diagonal factors through the admissible leg
at the initial parameter followed by an equivalence.
-/

public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet.corr.spanAnima

variable {K C : SSet.{u}} {E : Set (C _⦋1⦌)} {x y : C _⦋0⦌}
  {s : shape.obj ⦋1⦌ ⊗ K ⟶ C} {n : SimplexCategory}

private lemma invertible_side (h : IsFamily E x y s) (z : (shape.obj ⦋1⦌) _⦋0⦌)
    (f : Δ[1] ⟶ K) :
    (Edge.mk' (yonedaEquiv (lift (const z) f ≫ s))).IsEquivalence :=
  h.invertible z (yonedaEquiv f)

private lemma mixed_leg (hE : IsGeometricSetup C E) (h : IsFamily E x y s) (f : Δ[1] ⟶ K) :
    yonedaEquiv (lift right f ≫ s) ∈ E := by
  let t := lift (fst Δ[1] Δ[1] ≫ right) (snd Δ[1] Δ[1] ≫ f) ≫ s
  have h₀ : (square.edgeFst t 0).edge ∈ E := by
    rw [square.edgeFst_edge]
    unfold t
    rw [comp_lift_assoc, lift_fst_assoc, Category.id_comp, lift_snd_assoc, const_comp]
    have he := h.objects (f.app _ (stdSimplex.const 1 0 (op ⦋0⦌)))
    rw [comp_lift_assoc, Category.comp_id, comp_const] at he
    exact he
  have h₁ : (square.edgeSnd t 1).IsEquivalence := by
    rw [← Edge.isEquivalence_mk'_edge_iff, square.edgeSnd_edge]
    unfold t
    rw [comp_lift_assoc, lift_fst_assoc, const_comp, lift_snd_assoc, Category.id_comp]
    exact invertible_side h _ _
  have hd : lift right f ≫ s = lift (𝟙 _) (𝟙 _) ≫ t := by
    unfold t
    rw [comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.id_comp, Category.id_comp]
  rw [hd, ← prodStdSimplex₁.δ_one_ι_zero_eq_lift, prodStdSimplex₁.δ_one_ι_zero,
    Category.assoc, stdSimplex.yonedaEquiv_δ_comp]
  apply hE.mem_of_δ_two_of_δ_zero
  · rwa [← square.edgeFst_zero_edge_eq_δ]
  · rw [← square.edgeSnd_one_edge_eq_δ]
    exact hE.mem_of_isEquivalence _ h₁

private lemma horizontal_mem (hE : IsGeometricSetup C E) (h : IsFamily E x y s)
    (a : ⦋1⦌ ⟶ ⦋1⦌) (j : Fin 2) (ha : a.toOrderHom 1 ≤ j) (f : Δ[1] ⟶ K) :
    yonedaEquiv (lift (horizontal a j ha) f ≫ s) ∈ E := by
  rcases SimplexCategory.eq_of_one_to_one a with ⟨i, rfl⟩ | rfl
  · exact hE.mem_of_isEquivalence _
      (invertible_side h (ComposableArrows.mk₀ (interval i j ha)) f)
  · obtain rfl : j = 1 := le_antisymm (Fin.le_last _) ha
    exact mixed_leg hE h f

variable [Quasicategory C]

private lemma mixed_rectangle (h : IsFamily E x y s)
    (a b : ⦋1⦌ ⟶ ⦋1⦌) (hab : a.toOrderHom 1 ≤ b.toOrderHom 0)
    (t : Δ[1] ⊗ Δ[1] ⟶ K) : IsPullbackSquare (lift (rect a b hab) t ≫ s) := by
  rcases SimplexCategory.eq_of_one_to_one a with ⟨i, rfl⟩ | rfl
  · have he (j : Fin 2) : (square.edgeFst
        (lift (rect (SimplexCategory.const _ _ i) b hab) t ≫ s) j).IsEquivalence := by
      rw [← Edge.isEquivalence_mk'_edge_iff, square.edgeFst_edge, comp_lift_assoc]
      exact invertible_side h (ComposableArrows.mk₀ (interval i (b.toOrderHom j.rev)
        (hab.trans (b.toOrderHom.monotone (Fin.zero_le _))))) _
    exact (square.isPullbackSquare_iff_isEquivalence_edgeFst (he 1)).2 (he 0)
  rcases SimplexCategory.eq_of_one_to_one b with ⟨j, rfl⟩ | rfl
  · have he (i : Fin 2) : (square.edgeSnd
        (lift (rect (𝟙 _) (SimplexCategory.const _ _ j) hab) t ≫ s) i).IsEquivalence := by
      rw [← Edge.isEquivalence_mk'_edge_iff, square.edgeSnd_edge, comp_lift_assoc]
      exact invertible_side h (ComposableArrows.mk₀ (interval i j ((Fin.le_last _).trans hab))) _
    exact (cartesian_flip (he 1)).2 (he 0)
  · exact False.elim (by revert hab; decide)

/-- Any invertible family of admissible spans gives correspondence diagrams. -/
theorem isSimplex_of_family (hE : IsGeometricSetup C E) (h : IsFamily E x y s)
    (f : n ⟶ ⦋1⦌) (u : shape.obj n ⟶ K) :
    IsSimplex E (lift (shape.map f) u ≫ s) := by
  constructor
  · intro a j ha
    rw [comp_lift_assoc]
    exact horizontal_mem hE h (a ≫ f) _ (f.toOrderHom.monotone ha) _
  · intro a b hab
    rw [comp_lift_assoc]
    exact mixed_rectangle h (a ≫ f) (b ≫ f) (f.toOrderHom.monotone hab) _

theorem admissible_raw (hE : IsGeometricSetup C E)
    {t : shape.obj ⦋1⦌ ⊗ twistedArrow.obj K ⟶ C} (h : IsFamily E x y t) :
    IsAdmissible E (raw t) := by
  rintro n ⟨u, k⟩
  obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective u
  rw [diagram_raw]
  exact isSimplex_of_family hE h _ _

end SSet.corr.spanAnima
