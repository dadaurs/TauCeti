/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedMultinerve.DiagonalEdge
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Pasting

/-!
# Cartesian squares after merging two directions

A square involving the merged direction is the outer square of a coherent
rectangle. Its two constituent squares belong to the original grid, hence
are pullbacks. Pasting gives the pullback property of the outer square.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Theorem 5.4.
-/

noncomputable section

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory

universe u

namespace TauCeti.restrictedMultinerve

variable {I : Type} {D : Option I → SSet.{u}}
  {r : Δ[1] ⊗ Δ[1] ⟶ ∏ᶜ D} {i j : I}

/-- An auxiliary rectangle is unchanged by duplication. -/
public lemma IsRectangle.duplicate_some (hr : IsRectangle (some i) (some j) r) :
    IsRectangle (some (some i)) (some (some j)) (r ≫ duplicate D) := by
  constructor
  · rw [Category.assoc, duplicate_π]
    exact hr.fst
  · rw [Category.assoc, duplicate_π]
    exact hr.snd
  · intro k hi hj
    rw [Category.assoc, duplicate_π]
    cases k with
    | none => exact hr.other none (by simp) (by simp)
    | some k => exact hr.other k (fun h => hi (congrArg some h)) (fun h => hj (congrArg some h))

/-- Expose the two constituent squares of a rectangle on the merged axis. -/
public def splitRectangle (r : Δ[1] ⊗ Δ[1] ⟶ ∏ᶜ D) :
    Δ[2] ⊗ Δ[1] ⟶ ∏ᶜ (fun k : Option (Option I) => D k.join) :=
  Pi.lift fun k => (SSet.stdSimplex.σ (if k.isSome then 1 else 0) ⊗ₘ 𝟙 _) ≫ r ≫ Pi.π D k.join

private lemma face_splitRectangle_π (a : Fin 3) (k : Option (Option I)) :
    (SSet.rectangle.face a ≫ splitRectangle r) ≫
      Pi.π (fun k : Option (Option I) => D k.join) k =
      ((SSet.stdSimplex.δ a ≫ SSet.stdSimplex.σ (if k.isSome then 1 else 0)) ⊗ₘ 𝟙 _) ≫
        r ≫ Pi.π D k.join := by
  rw [Category.assoc, SSet.rectangle.face_def, splitRectangle, Pi.lift_comp_π,
    ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]

/-- The outer square is restriction along the partial diagonal. -/
@[reassoc]
public lemma face_one_splitRectangle (r : Δ[1] ⊗ Δ[1] ⟶ ∏ᶜ D) :
    SSet.rectangle.face 1 ≫ splitRectangle r = r ≫ duplicate D := by
  apply Pi.hom_ext
  intro k
  rw [face_splitRectangle_π, Category.assoc, duplicate_π]
  split
  · rw [SSet.stdSimplex.δ_comp_σ_self' (by rfl), id_tensorHom_id, Category.id_comp]
  · rw [SSet.stdSimplex.δ_comp_σ_succ' (by rfl), id_tensorHom_id, Category.id_comp]

private lemma IsRectangle.splitRectangle_snd (hr : IsRectangle none (some i) r) (a : Fin 3) :
    ∃ e, (SSet.rectangle.face a ≫ splitRectangle r) ≫
      Pi.π (fun k : Option (Option I) => D k.join) (some (some i)) = CartesianMonoidalCategory.snd _ _ ≫ e := by
  obtain ⟨e, he⟩ := hr.snd
  refine ⟨e, ?_⟩
  erw [face_splitRectangle_π, he, tensorHom_snd_assoc, Category.id_comp]

private lemma IsRectangle.splitRectangle_other (hr : IsRectangle none (some i) r)
    (a : Fin 3) (k : I) (hk : k ≠ i) :
    ∃ x, (SSet.rectangle.face a ≫ splitRectangle r) ≫
      Pi.π (fun k : Option (Option I) => D k.join) (some (some k)) = SSet.const x := by
  obtain ⟨x, hx⟩ := hr.other (some k) (by simp) (by simpa)
  refine ⟨x, ?_⟩
  erw [face_splitRectangle_π, hx, SSet.comp_const]

/-- The left square moves only in the second distinguished and auxiliary directions. -/
public lemma IsRectangle.face_two_splitRectangle (hr : IsRectangle none (some i) r) :
    IsRectangle (some none) (some (some i)) (SSet.rectangle.face 2 ≫ splitRectangle r) := by
  obtain ⟨e, he⟩ := hr.fst
  refine ⟨⟨e, ?_⟩, hr.splitRectangle_snd _, ?_⟩
  · erw [face_splitRectangle_π, he, tensorHom_fst_assoc]
    rw [SSet.stdSimplex.δ_comp_σ_succ' (by rfl), Category.id_comp]
  · rintro (_ | _ | k) h hi
    · have e' : SSet.stdSimplex.{u}.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ 0 =
          SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ 1 :=
        SSet.stdSimplex.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := 0) (by decide)
      erw [face_splitRectangle_π, he, tensorHom_fst_assoc, e',
        SSet.stdSimplex.δ_one_eq_const, Category.assoc, SSet.const_comp]
      exact ⟨_, rfl⟩
    · exact (h rfl).elim
    · exact hr.splitRectangle_other _ k (by simpa using hi)

/-- The right square moves only in the first distinguished and auxiliary directions. -/
public lemma IsRectangle.face_zero_splitRectangle (hr : IsRectangle none (some i) r) :
    IsRectangle none (some (some i)) (SSet.rectangle.face 0 ≫ splitRectangle r) := by
  obtain ⟨e, he⟩ := hr.fst
  refine ⟨⟨e, ?_⟩, hr.splitRectangle_snd _, ?_⟩
  · erw [face_splitRectangle_π, he, tensorHom_fst_assoc]
    rw [SSet.stdSimplex.δ_comp_σ_self' (by rfl), Category.id_comp]
  · rintro (_ | _ | k) h hi
    · exact (h rfl).elim
    · have e' : SSet.stdSimplex.{u}.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ 1 =
          SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ 0 :=
        SSet.stdSimplex.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := 0) (by decide)
      erw [face_splitRectangle_π, he, tensorHom_fst_assoc, e',
        SSet.stdSimplex.δ_zero_eq_const, Category.assoc, SSet.const_comp]
      exact ⟨_, rfl⟩
    · exact hr.splitRectangle_other _ k (by simpa using hi)

/-- Interchange the two axes of a coordinate rectangle. -/
public lemma IsRectangle.flip {a b : Option I} (hr : IsRectangle a b r) :
    IsRectangle b a ((β_ _ _).hom ≫ r) := by
  constructor
  · obtain ⟨e, he⟩ := hr.snd
    exact ⟨e, by rw [Category.assoc, he, braiding_hom_snd_assoc]⟩
  · obtain ⟨e, he⟩ := hr.fst
    exact ⟨e, by rw [Category.assoc, he, braiding_hom_fst_assoc]⟩
  · intro k hb ha
    obtain ⟨x, hx⟩ := hr.other k ha hb
    exact ⟨x, by rw [Category.assoc, hx, SSet.comp_const]⟩

variable {C : SSet.{u}} [C.Quasicategory] {E : Option (Option I) → Set (C _⦋1⦌)}
  {F : ∏ᶜ (fun k : Option (Option I) => D k.join) ⟶ C}
  (hF : IsGrid E (fun _ _ => { p | SSet.IsPullbackSquare p }) F)

include hF

private lemma IsGrid.pullback_leading (hr : IsRectangle none (some i) r) :
    SSet.IsPullbackSquare (r ≫ duplicate D ≫ F) := by
  rw [← face_one_splitRectangle_assoc]
  apply (SSet.rectangle.isPullbackSquare_paste_horiz_iff _ ?_).1
  · rw [← Category.assoc]
    exact hF.square _ _ (by simp) _ hr.face_two_splitRectangle
  · rw [← Category.assoc]
    exact hF.square _ _ (by simp) _ hr.face_zero_splitRectangle

/-- All rectangles after the partial diagonal are pullbacks, by pasting the
two distinguished rectangles and retaining the auxiliary rectangles. -/
public theorem IsGrid.pullback_duplicate {a b : Option I} (hab : a ≠ b)
    (hr : IsRectangle a b r) :
    SSet.IsPullbackSquare (r ≫ duplicate D ≫ F) := by
  match a, b with
  | none, none => exact (hab rfl).elim
  | none, some _ => exact hF.pullback_leading hr
  | some _, none =>
    rw [← SSet.square.isPullbackSquare_flip_iff, ← Category.assoc]
    exact hF.pullback_leading hr.flip
  | some _, some _ =>
    rw [← Category.assoc]
    exact hF.square _ _ (by simpa using hab) _ hr.duplicate_some

/-- Restriction along the partial diagonal of a cartesian grid satisfies
both the merged marking condition and the pullback condition. -/
public theorem IsGrid.duplicate_cartesian {E₀ : Set (C _⦋1⦌)}
    (h : ∀ t : C _⦋2⦌, C.δ 2 t ∈ E (some none) → C.δ 0 t ∈ E none → C.δ 1 t ∈ E₀) :
    IsGrid (mergeMarkings E E₀) (fun _ _ => { p | SSet.IsPullbackSquare p })
      (duplicate D ≫ F) where
  edge := hF.edge_duplicate h
  square _ _ hab _ hr := hF.pullback_duplicate hab hr

end TauCeti.restrictedMultinerve
