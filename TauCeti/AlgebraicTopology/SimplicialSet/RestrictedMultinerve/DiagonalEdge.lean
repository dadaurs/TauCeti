/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedMultinerve.Basic

/-!
# Merging two marked directions

Duplicate the leading coordinate of a product and restrict a diagram along
the resulting partial diagonal. A leading edge in the new diagram is the
long edge of a coherent composition triangle, with short edges in the second
and first directions respectively. The other directions are unchanged.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Theorem 5.4, condition (1).
-/

noncomputable section

open CategoryTheory Limits Simplicial

universe u

namespace TauCeti.restrictedMultinerve

variable {I : Type} {D : Option I → SSet.{u}}

/-- Duplicate the leading coordinate of the grid. -/
public def duplicate (D : Option I → SSet.{u}) :
    ∏ᶜ D ⟶ ∏ᶜ (fun j : Option (Option I) => D j.join) :=
  Pi.lift fun j => Pi.π D j.join

@[reassoc (attr := simp)]
public lemma duplicate_π (j : Option (Option I)) :
    duplicate D ≫ Pi.π (fun j : Option (Option I) => D j.join) j = Pi.π D j.join :=
  Pi.lift_comp_π _ _

/-- On auxiliary axes the diagonal is a coordinate edge. -/
public lemma IsAxis.duplicate_some {i : I} {e : Δ[1] ⟶ ∏ᶜ D}
    (he : IsAxis (some i) e) : IsAxis (some (some i)) (e ≫ duplicate D) := by
  intro k hk
  rw [Category.assoc, duplicate_π]
  apply he
  cases k with
  | none => simp
  | some k => exact fun h => hk (congrArg some h)

/-- Move in the second direction first, then in the first. -/
public def splitEdge (e : Δ[1] ⟶ ∏ᶜ D) :
    Δ[2] ⟶ ∏ᶜ (fun j : Option (Option I) => D j.join) :=
  Pi.lift fun j => SSet.stdSimplex.σ (if j.isSome then 1 else 0) ≫ e ≫ Pi.π D j.join

@[reassoc]
public lemma splitEdge_π (e : Δ[1] ⟶ ∏ᶜ D) (j : Option (Option I)) :
    splitEdge e ≫ Pi.π (fun j : Option (Option I) => D j.join) j =
      SSet.stdSimplex.σ (if j.isSome then 1 else 0) ≫ e ≫ Pi.π D j.join :=
  Pi.lift_comp_π _ _

/-- The long edge is precisely the restriction along the diagonal. -/
@[reassoc]
public lemma δ_one_splitEdge (e : Δ[1] ⟶ ∏ᶜ D) :
    SSet.stdSimplex.δ 1 ≫ splitEdge e = e ≫ duplicate D := by
  apply Pi.hom_ext
  intro j
  rw [Category.assoc, splitEdge_π, Category.assoc, duplicate_π, ← Category.assoc]
  split
  · rw [SSet.stdSimplex.δ_comp_σ_self' (by rfl), Category.id_comp]
  · rw [SSet.stdSimplex.δ_comp_σ_succ' (by rfl), Category.id_comp]

/-- The first short edge only varies in the second distinguished direction. -/
public lemma IsAxis.δ_two_splitEdge {e : Δ[1] ⟶ ∏ᶜ D} (he : IsAxis none e) :
    IsAxis (some none) (SSet.stdSimplex.δ 2 ≫ splitEdge e) := by
  intro k hk
  rw [Category.assoc, splitEdge_π]
  match k with
  | none =>
    have h : SSet.stdSimplex.{u}.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ 0 =
        SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ 1 :=
      SSet.stdSimplex.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := 0) (by decide)
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, ← Category.assoc, h,
      SSet.stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.const_comp]
    exact ⟨_, rfl⟩
  | some i =>
    obtain ⟨x, hx⟩ := he i (fun h => hk (congrArg some h))
    exact ⟨x, by erw [hx, SSet.comp_const]⟩

/-- The second short edge only varies in the first distinguished direction. -/
public lemma isAxis_δ_zero_splitEdge (e : Δ[1] ⟶ ∏ᶜ D) :
    IsAxis none (SSet.stdSimplex.δ 0 ≫ splitEdge e) := by
  intro k hk
  obtain _ | i := k
  · exact (hk rfl).elim
  rw [Category.assoc, splitEdge_π]
  have h : SSet.stdSimplex.{u}.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ 1 =
      SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ 0 :=
    SSet.stdSimplex.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := 0) (by decide)
  simp only [Option.isSome_some, ite_true, ← Category.assoc, h, SSet.stdSimplex.δ_zero_eq_const,
    SSet.comp_const, SSet.const_comp]
  exact ⟨_, rfl⟩

variable {C : SSet.{u}} {E : Option (Option I) → Set (C _⦋1⦌)} {E₀ : Set (C _⦋1⦌)}

/-- Replace the first two markings by a single marking. -/
@[expose]
public def mergeMarkings (E : Option (Option I) → Set (C _⦋1⦌))
    (E₀ : Set (C _⦋1⦌)) : Option I → Set (C _⦋1⦌)
  | none => E₀
  | some i => E (some (some i))

/-- The partial diagonal preserves the specified edge conditions whenever
the merged marking contains composites in the prescribed order. -/
public lemma IsGrid.edge_duplicate {T} {F : ∏ᶜ (fun j : Option (Option I) => D j.join) ⟶ C}
    (hF : IsGrid E T F)
    (h : ∀ t : C _⦋2⦌, C.δ 2 t ∈ E (some none) → C.δ 0 t ∈ E none → C.δ 1 t ∈ E₀)
    (i : Option I) (e : Δ[1] ⟶ ∏ᶜ D) (he : IsAxis i e) :
    SSet.yonedaEquiv (e ≫ duplicate D ≫ F) ∈ mergeMarkings E E₀ i := by
  cases i with
  | some i =>
    rw [← Category.assoc]
    exact hF.edge _ _ he.duplicate_some
  | none =>
    have ht := h (SSet.yonedaEquiv (splitEdge e ≫ F))
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
      ← SSet.stdSimplex.yonedaEquiv_δ_comp, δ_one_splitEdge_assoc] at ht
    apply ht
    · rw [← Category.assoc]
      exact hF.edge _ _ he.δ_two_splitEdge
    · rw [← Category.assoc]
      exact hF.edge _ _ (isAxis_δ_zero_splitEdge e)

end TauCeti.restrictedMultinerve
