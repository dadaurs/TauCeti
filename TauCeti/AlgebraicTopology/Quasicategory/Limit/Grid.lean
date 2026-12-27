/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.Monotone
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Pasting

/-!
# Two squares meeting in a vertex extend to a grid

Let `σ` and `τ` be squares in a quasicategory `C` such that the last vertex of `σ` is the first
vertex of `τ`. Then there is a grid `Δ[2] ⊗ Δ[2] ⟶ C` whose lower left square is `σ` and whose upper
right square is `τ`.

## Main results

* `SSet.exists_two_simplex`: two composable maps out of `Δ[1]` extend to `Δ[2]`.
* `SSet.exists_grid`: two squares which meet in a vertex extend to a grid.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial Opposite

namespace SSet

variable {C : SSet.{u}} [Quasicategory C]

/-- Two composable maps out of the interval to a quasicategory extend to the `2`-simplex. -/
lemma exists_two_simplex {f g : Δ[1] ⟶ C} (h : stdSimplex.δ 0 ≫ f = stdSimplex.δ 1 ≫ g) :
    ∃ s : Δ[2] ⟶ C, stdSimplex.δ 2 ≫ s = f ∧ stdSimplex.δ 0 ≫ s = g := by
  obtain ⟨s, hs⟩ := Quasicategory.hornFilling (n := 2) (i := 1) (by decide) (by decide)
    (horn₂₁.isPushout.desc f g h)
  refine ⟨s, ?_, ?_⟩
  · rw [← horn₂₁.isPushout.inl_desc f g h, hs, horn.ι_ι_assoc]
  · rw [← horn₂₁.isPushout.inr_desc f g h, hs, horn.ι_ι_assoc]

/-- Two composable maps out of the interval are the left and the upper edge of a square. -/
private lemma exists_square {f g : Δ[1] ⟶ C} (h : stdSimplex.δ 0 ≫ f = stdSimplex.δ 1 ≫ g) :
    ∃ σ : Δ[1] ⊗ Δ[1] ⟶ C, lift (const (stdSimplex.const 1 0 _)) (𝟙 _) ≫ σ = f ∧
      lift (𝟙 _) (const (stdSimplex.const 1 1 _)) ≫ σ = g := by
  obtain ⟨s, rfl, rfl⟩ := exists_two_simplex h
  refine ⟨prodStdSimplex.ofMonotone ⟨fun x ↦ if x.2 = 0 then 0 else x.1.succ, by decide⟩ ≫ s,
    ?_, ?_⟩ <;> rw [← Category.assoc] <;> congr 1 <;>
    refine stdSimplex.hom_ext_vertices fun x i ↦ ?_
  · refine (prodStdSimplex.ofMonotone_app_apply _ _ _).trans ?_
    change (if x i = 0 then 0 else (0 : Fin 2).succ) = (2 : Fin 3).succAbove (x i)
    generalize x i = a
    revert a
    decide
  · refine (prodStdSimplex.ofMonotone_app_apply _ _ _).trans ?_
    change (if (1 : Fin 2) = 0 then 0 else (x i).succ) = (0 : Fin 3).succAbove (x i)
    generalize x i = a
    revert a
    decide

private lemma exists_rectangle {σ τ : Δ[1] ⊗ Δ[1] ⟶ C}
    (h : lift (const (stdSimplex.const 1 1 _)) (𝟙 _) ≫ σ =
      lift (const (stdSimplex.const 1 0 _)) (𝟙 _) ≫ τ) (t : Δ[2] ⟶ C)
    (h₂ : stdSimplex.δ 2 ≫ t = lift (𝟙 _) (const (stdSimplex.const 1 0 _)) ≫ σ)
    (h₀ : stdSimplex.δ 0 ≫ t = lift (𝟙 _) (const (stdSimplex.const 1 0 _)) ≫ τ) :
    ∃ p : Δ[2] ⊗ Δ[1] ⟶ C, rectangle.face 2 ≫ p = σ ∧ rectangle.face 0 ≫ p = τ ∧
      lift (𝟙 _) (const (stdSimplex.const 1 0 _)) ≫ p = t := by
  obtain ⟨x, y, z, f, g, k, s, hs⟩ := Edge.CompStruct.exists_of_simplex (yonedaEquiv t)
  obtain ⟨p, hp₂, hp₀, hp⟩ := rectangle.exists_of_squares_of_compStruct σ τ
    (by rw [square.edgeSnd_edge, square.edgeSnd_edge]; exact congrArg yonedaEquiv h)
    (by rw [square.edgeFst_edge, ← h₂, ← s.d₂, hs, stdSimplex.yonedaEquiv_δ_comp])
    (by rw [square.edgeFst_edge, ← h₀, ← s.d₀, hs, stdSimplex.yonedaEquiv_δ_comp]) s
  exact ⟨p, hp₂, hp₀, yonedaEquiv.injective (hp.trans hs)⟩

/-- **Two squares which meet in a vertex extend to a grid.** -/
theorem exists_grid {σ τ : Δ[1] ⊗ Δ[1] ⟶ C}
    (h : σ.app (op ⦋0⦌) (stdSimplex.const 1 1 _, stdSimplex.const 1 1 _) =
      τ.app (op ⦋0⦌) (stdSimplex.const 1 0 _, stdSimplex.const 1 0 _)) :
    ∃ G : Δ[2] ⊗ Δ[2] ⟶ C, (stdSimplex.δ 2 ⊗ₘ stdSimplex.δ 2) ≫ G = σ ∧
      (stdSimplex.δ 0 ⊗ₘ stdSimplex.δ 0) ≫ G = τ := by
  have hδ (f : Δ[1] ⟶ C) (a : Fin 2) :
      stdSimplex.δ a.rev ≫ f = const (f.app _ (stdSimplex.const 1 a _)) := by
    rw [← stdSimplex.const_const_eq_δ_rev, const_comp]
  have hv (ρ : Δ[1] ⊗ Δ[1] ⟶ C) (a b : Fin 2) :
      (lift (const (stdSimplex.const 1 a _)) (𝟙 _) ≫ ρ).app (op ⦋0⦌) (stdSimplex.const 1 b _) =
        (lift (𝟙 _) (const (stdSimplex.const 1 b _)) ≫ ρ).app (op ⦋0⦌) (stdSimplex.const 1 a _) := by
    change ρ.app _ _ = ρ.app _ _
    congr 1
  have h' : (lift (const (stdSimplex.const 1 1 _)) (𝟙 _) ≫ σ).app (op ⦋0⦌)
      (stdSimplex.const 1 1 _) =
        (lift (𝟙 _) (const (stdSimplex.const 1 0 _)) ≫ τ).app (op ⦋0⦌) (stdSimplex.const 1 0 _) := by
    refine Eq.trans ?_ (h.trans ?_)
    · change σ.app _ _ = σ.app _ _
      congr 1
    · change τ.app _ _ = τ.app _ _
      congr 1
  -- The lower row of the grid.
  obtain ⟨ρ, hρ₀, hρ₁⟩ := exists_square ((hδ _ 1).trans ((congrArg const h').trans (hδ _ 0).symm))
  obtain ⟨p, hp₂, hp₀⟩ := rectangle.exists_of_squares σ ρ
    ((square.δ_rev_tensorHom_id_comp_eq_iff σ ρ 1 0).2 (by
      rw [square.edgeSnd_edge, square.edgeSnd_edge, hρ₀]))
  -- The upper row, with a prescribed lower edge.
  obtain ⟨ρ', hρ'₀, hρ'₁⟩ := exists_square (f := lift (𝟙 _) (const (stdSimplex.const 1 1 _)) ≫ σ)
    (g := lift (const (stdSimplex.const 1 0 _)) (𝟙 _) ≫ τ)
    ((hδ _ 1).trans ((congrArg const ((hv σ 1 1).symm.trans (h'.trans (hv τ 0 0).symm))).trans
      (hδ _ 0).symm))
  have hr (i : Fin 3) : stdSimplex.δ i ≫ lift (𝟙 _) (const (stdSimplex.const 1 1 _)) ≫ p =
      lift (𝟙 _) (const (stdSimplex.const 1 1 _)) ≫ rectangle.face i ≫ p := by
    rw [rectangle.face_def, lift_map_assoc, ← Category.assoc, comp_lift]
    simp
  obtain ⟨q, _, hq₀, hq⟩ := exists_rectangle (σ := (β_ _ _).hom ≫ ρ') (τ := τ)
    (by rw [← Category.assoc, lift_braiding_hom, hρ'₁])
    (lift (𝟙 _) (const (stdSimplex.const 1 1 _)) ≫ p)
    (by rw [hr, hp₂, ← Category.assoc, lift_braiding_hom, hρ'₀])
    (by rw [hr, hp₀, hρ₁])
  -- Glue the two rows.
  have hc (R : Δ[2] ⊗ Δ[1] ⟶ C) (a : Fin 2) : stdSimplex.δ a.rev ≫ curry R =
      curry (fst _ _ ≫ lift (𝟙 _) (const (stdSimplex.const 1 a _)) ≫ R) := by
    rw [← curry_natural_left, ← Category.assoc]
    congr 2
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [whiskerLeft_snd, ← stdSimplex.const_const_eq_δ_rev, comp_const, Category.assoc, lift_snd,
        comp_const]
  obtain ⟨s, hs₂, hs₀⟩ := exists_two_simplex (f := curry p) (g := curry q)
    ((hc p 1).trans ((congrArg (fun k ↦ curry (fst _ _ ≫ k)) hq.symm).trans (hc q 0).symm))
  refine ⟨uncurry s, ?_, ?_⟩
  · rw [← hp₂, ← uncurry_curry p, ← hs₂, uncurry_natural_left, rectangle.face_def]
    simp [-tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc]
  · rw [← hq₀, ← uncurry_curry q, ← hs₀, uncurry_natural_left, rectangle.face_def]
    simp [-tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc]

end SSet
