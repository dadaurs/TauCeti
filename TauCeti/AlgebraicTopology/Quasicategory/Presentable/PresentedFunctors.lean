/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Presentation
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
public import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.Basic
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.PresentationInduction
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.MarkedFunctors

/-!
# Functors out of a quasicategory presented by `κ`-small data

Let `B` be a quasicategory with `κ`-small colimits which is presented by a `κ`-small quasicategory
`S` of generators and fewer than `κ` relations. If `D` is `κ`-accessible with small colimits, then
so is the quasicategory of functors `B ⟶ D` that preserve `κ`-small colimits, and its `κ`-compact
objects are the functors with `κ`-compact values.

## Main results

* `SSet.IsColimitPresentation.isCardinalAccessible_rexFunctors`.
-/

public section

open CategoryTheory MonoidalClosed Limits Simplicial

universe w

namespace SSet

/-- A categorical equivalence between full subcategories, transported along equalities. -/
lemma exists_isCategoricalEquivalence_of_eq {X Y : SSet.{w}} {A A' : X.Subcomplex}
    {B B' : Y.Subcomplex} [Quasicategory (A : SSet)] [Quasicategory (B : SSet)]
    [Quasicategory (A' : SSet)] [Quasicategory (B' : SSet)] (hA : A = A') (hB : B = B')
    {f : X ⟶ Y} (h : ∃ q : (A : SSet) ⟶ B, q ≫ B.ι = A.ι ≫ f ∧ QCat.IsCategoricalEquivalence
      (X := ⟨A, inferInstance⟩) (Y := ⟨B, inferInstance⟩) (ObjectProperty.homMk q)) :
    ∃ q : (A' : SSet) ⟶ B', q ≫ B'.ι = A'.ι ≫ f ∧ QCat.IsCategoricalEquivalence
      (X := ⟨A', inferInstance⟩) (Y := ⟨B', inferInstance⟩) (ObjectProperty.homMk q) := by
  subst hA hB
  exact h

/-- **Functors out of a quasicategory presented by `κ`-small data.** Let `κ` be an uncountable
regular cardinal, and let `k : S ⟶ B` present a quasicategory with `κ`-small colimits by a
quasicategory `S` with fewer than `κ` simplices and fewer than `κ` relations `φ i m`. Let `D` be a
`κ`-accessible quasicategory with small colimits. Then the quasicategory of functors `B ⟶ D` that
preserve `κ`-small colimits is `κ`-accessible, and its `κ`-compact objects are the functors with
`κ`-compact values. -/
theorem IsColimitPresentation.isCardinalAccessible_rexFunctors {κ : Cardinal.{w}}
    (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ) {ι : Type w} {K : ι → SSet.{w + 1}}
    (hK : IsCardinalShapeFamily κ K) {S B : SSet.{w + 1}} [Quasicategory S]
    (hS : HasCardinalLT S.N κ) {L : ι → Type (w + 1)} (hL : HasCardinalLT (Σ i, L i) κ)
    {φ : ∀ i, L i → (join (K i) Δ[0] ⟶ S)} {k : S ⟶ B}
    (h : IsColimitPresentation K (fun i ψ ↦ ∃ m, φ i m = ψ) k) (D : SSet.{w + 1})
    [Quasicategory D] [HasColimitsOfSize.{w, w + 1} D] [IsCardinalAccessible D κ] :
    IsCardinalAccessible (rexFunctors κ B D : SSet) κ ∧
      ∀ F : (rexFunctors κ B D : SSet) _⦋0⦌,
        IsCardinalCompact F κ ↔ ∀ b, IsCardinalCompact ((evalAt b D).app _ F.val) κ := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  have := h.quasicategory
  have := HasCardinalSmallColimits.of_hasColimitsOfSize.{w, w + 1} D κ
  have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, w + 1} D κ
  have hD : HasColimitsOfShapes K D := (hK.hasColimitsOfShapes_iff D).2 inferInstance
  have := (hK.hasColimitsOfShapes_iff B).1 h.hasColimitsOfShapes
  have hP : (((ihom B).obj D).fullEnhancedSubcategory fun F ↦
      PreservesColimitsOfShapes K (ihomObj₀Equiv _ _ F)) = rexFunctors κ B D :=
    congrArg _ (funext fun F ↦ propext (hK.preservesColimitsOfShapes_iff _))
  let φ' (r : Σ i, L i) : join (K r.1) Δ[0] ⟶ S := φ r.1 r.2
  have hQ : (((ihom S).obj D).fullEnhancedSubcategory fun F ↦ ∀ (i) (ψ : join (K i) Δ[0] ⟶ S),
      (∃ m, φ i m = ψ) → IsColimitCocone (ψ ≫ ihomObj₀Equiv _ _ F)) = markedFunctors φ' D := by
    rw [markedFunctors_eq]
    refine congrArg _ (funext fun F ↦ propext ⟨fun h r ↦ h _ _ ⟨_, rfl⟩, ?_⟩)
    rintro h i _ ⟨m, rfl⟩
    exact h ⟨i, m⟩
  obtain ⟨q, hq, hq'⟩ := exists_isCategoricalEquivalence_of_eq hP hQ
    (h.exists_isCategoricalEquivalence hD)
  have h₁ := markedFunctors.isCardinalAccessible (D := D) φ' hκ hκ' hS hL
    fun r ↦ hK.hasCardinalLT r.1
  refine ⟨(hq'.isCardinalAccessible_iff κ).2 h₁, fun F ↦ ?_⟩
  rw [← hq'.isCardinalCompact_iff F κ,
    markedFunctors.isCardinalCompact_iff φ' hκ hκ' hS hL fun r ↦ hK.hasCardinalLT r.1]
  have hF (s : S _⦋0⦌) : (evalAt s D).app _ (q.app _ F).val =
      (evalAt (k.app _ s) D).app _ F.val := by
    rw [← pre_app_comp_evalAt, NatTrans.comp_app_apply]
    exact congrArg ((evalAt s D).app _) (congrArg (fun f ↦ f.app _ F) hq)
  refine ⟨fun hc ↦ h.induction (fun x y e he hx ↦ ?_) (fun i ψ hψ hi ↦ ?_) fun s ↦ hF s ▸ hc s,
    fun hc s ↦ hF s ▸ hc _⟩
  all_goals
    obtain ⟨f, hf⟩ := (ihomObj₀Equiv B D).symm.surjective F.val
    have hf' := rexFunctors.preserves F
    rw [← hf, Equiv.apply_symm_apply] at hf'
    simp only [← hf, evalAt_app_ihomObj₀Equiv_symm] at *
  · exact (he.map f).isCardinalCompact_iff.1 hx
  · have hc' : IsColimitCocone (ψ ≫ f) := hK.preservesColimitsOfShapes hf' i ψ hψ
    have := IsCardinalCompact.of_isColimit (κ := κ) (hK.hasCardinalLT i)
      (fun a ↦ hi a) ((isColimitCocone_iff_of_eq (Category.assoc _ _ _).symm).1 hc')
    rw [coslice.π_app, Equiv.apply_symm_apply, ← Category.assoc, yonedaEquiv_comp] at this
    exact this

end SSet
