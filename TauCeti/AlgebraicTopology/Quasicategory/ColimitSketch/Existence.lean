/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Pi
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCells
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Presentation

/-!
# Existence of the quasicategories that represent functors of several variables

Let `A j` be a family of simplicial sets indexed by `J`, and `K i` a small family of small
simplicial sets. If the product of the `A j` is small, then there is a small quasicategory `B` with
colimits of the shapes `K i` and a universal functor `∏ A j ⟶ B` which preserves these colimits in
each variable.

## Main results

* `SSet.ColimitSketch.exists_isLocalEquivalence_pi`: the existence.

## References

* J. Lurie, *Higher Algebra*, Proposition 4.8.1.3.
-/

public section

universe w u v v'

open CategoryTheory MonoidalCategory Simplicial

namespace SSet

section Reindex

variable {ι : Type v} {ι' : Type v'} {K : ι → SSet.{u}} {X Y : SSet.{u}} {e : ι' → ι}

/-- The existence of colimits does not change if shapes are repeated. -/
lemma hasColimitsOfShapes_comp_iff (he : Function.Surjective e) :
    HasColimitsOfShapes (fun i ↦ K (e i)) X ↔ HasColimitsOfShapes K X :=
  ⟨fun h i ↦ by obtain ⟨i, rfl⟩ := he i; exact h i, fun h i ↦ h (e i)⟩

/-- The preservation of colimits does not change if shapes are repeated. -/
lemma preservesColimitsOfShapes_comp_iff (he : Function.Surjective e) {p : X ⟶ Y} :
    PreservesColimitsOfShapes (fun i ↦ K (e i)) p ↔ PreservesColimitsOfShapes K p :=
  ⟨fun h i ↦ by obtain ⟨i, rfl⟩ := he i; exact h i, fun h i ↦ h (e i)⟩

/-- A presentation does not change if shapes are repeated. -/
private lemma isColimitPresentation_of_comp (he : Function.Surjective e) {A B : SSet.{u}}
    {R : ∀ i, (join (K i) Δ[0] ⟶ A) → Prop} {k : A ⟶ B}
    (h : IsColimitPresentation (fun i ↦ K (e i)) (fun i ↦ R (e i)) k) :
    IsColimitPresentation K R k where
  quasicategory := h.quasicategory
  hasColimitsOfShapes := (hasColimitsOfShapes_comp_iff he).1 h.hasColimitsOfShapes
  isColimitCocone {i} := by obtain ⟨i, rfl⟩ := he i; exact h.isColimitCocone (i := i)
  exists_lift X S _ _ p _ hX hp s t w hs ht := by
    obtain ⟨l, hl₁, hl₂, hl₃⟩ := h.exists_lift p ((hasColimitsOfShapes_comp_iff he).2 hX)
      ((preservesColimitsOfShapes_comp_iff he).2 hp) s t w (fun i ↦ hs (e i))
      ((preservesColimitsOfShapes_comp_iff he).2 ht)
    exact ⟨l, hl₁, hl₂, (preservesColimitsOfShapes_comp_iff he).1 hl₃⟩

end Reindex

namespace ColimitSketch

variable {ι : Type v} [Small.{w} ι] (K : ι → SSet.{max w u})
  [∀ i, Small.{w} (Σ n : ℕ, K i _⦋n⦌)]

/-- **Universal functors of several variables.** Let `K i` be a small family of small simplicial
sets and `A j` a family of simplicial sets whose product is isomorphic to the universe lift of a
small simplicial set. There is a small quasicategory with colimits of the shapes `K i` and a
universal functor from the product which preserves these colimits in each variable. -/
theorem exists_isLocalEquivalence_pi {J : Type} [Finite J] (A : J → SSet.{max w u}) {S : SSet.{w}}
    (i : SSet.uliftFunctor.{u, w}.obj S ≅ piObj A) :
    ∃ (B : SSet.{w}) (k : piObj A ⟶ SSet.uliftFunctor.{u, w}.obj B),
      Quasicategory (SSet.uliftFunctor.{u, w}.obj B) ∧
      HasColimitsOfShapes K (SSet.uliftFunctor.{u, w}.obj B) ∧
      IsLocalEquivalence (X := .pi fun j ↦ .ofSSet K (A j))
        (Y := .ofSSet K (SSet.uliftFunctor.{u, w}.obj B)) k := by
  let X : ColimitSketch K := .pi fun j ↦ .ofSSet _ (A j)
  let X' : ColimitSketch K := ⟨SSet.uliftFunctor.{u, w}.obj S, fun k φ ↦ X.rel k (φ ≫ i.hom)⟩
  let e := (equivShrink.{w} ι).symm
  obtain ⟨B, k, hk⟩ := exists_isColimitPresentation.{w, u} (fun i ↦ K (e i)) S
    fun i ↦ X'.rel (e i)
  have hk := isColimitPresentation_of_comp (R := X'.rel) e.surjective hk
  refine ⟨B, i.inv ≫ SSet.uliftFunctor.{u, w}.map k, hk.quasicategory, hk.hasColimitsOfShapes, ?_⟩
  refine IsLocalEquivalence.comp (X := X) (Y := X')
    (.of_iso (X := X) (Y := X') i.symm (fun k φ hφ ↦ ?_) fun k φ hφ ↦ hφ)
      (hk.isLocalEquivalence (X := X'))
  refine (congrArg (X.rel k) ?_).mpr hφ
  exact (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) i.inv_hom_id).trans (Category.comp_id φ))

end ColimitSketch

end SSet

end
