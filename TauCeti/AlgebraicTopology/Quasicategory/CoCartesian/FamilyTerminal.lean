/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyFiber
public import TauCeti.AlgebraicTopology.Quasicategory.RelativeTerminalVertex
import TauCeti.AlgebraicTopology.SimplicialSet.RelativeExtension

/-!
# Pointwise relatively terminal functors

Let `p : E ⟶ Z` be a map of simplicial sets. A functor `K ⟶ E` whose values are terminal over `Z` is
terminal among the functors with the same image in `Z`. This is the relative form of
`SSet.isTerminalVertex_of_forall_evalAt`.

## Main results

* `SSet.exists_lift_of_boundary_at_vertex`: a lifting problem of a monomorphism has a solution if
  each new simplex has a marked vertex at which boundaries can be filled.
* `SSet.ihomFamily.isTerminalVertexOver_of_forall_evalAt`: functors with relatively terminal values
  are relatively terminal.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

variable {A B E K X Z : SSet.{u}}

open relativeCellComplexOfMono

/-- A lift over a relative skeleton extends to the next stage as soon as the lifting problem of each
new cell has a solution. -/
private lemma exists_lift_skeleton_succ (i : A ⟶ B) (d : ℕ) (p : E ⟶ Z) (b : B ⟶ Z)
    (g : (skeletonOfMono i d : SSet) ⟶ E) (hg : g ≫ p = (skeletonOfMono i d).ι ≫ b)
    (h : ∀ c : Cell i d, ∃ σ : Δ[d] ⟶ E, ∂Δ[d].ι ≫ σ = c.ιSigmaBoundary ≫ t i d ≫ g ∧
      σ ≫ p = c.map ≫ b) :
    ∃ g' : (skeletonOfMono i (d + 1) : SSet) ⟶ E, r i d ≫ g' = g ∧
      g' ≫ p = (skeletonOfMono i (d + 1)).ι ≫ b := by
  choose σ hσ hσp using h
  have he : t i d ≫ g = l i d ≫ Sigma.desc σ := by
    refine Sigma.hom_ext _ _ fun c ↦ ?_
    -- The coproduct injection at c is exactly the abbreviation c.ιSigmaBoundary.
    change c.ιSigmaBoundary ≫ _ = c.ιSigmaBoundary ≫ _
    rw [Cell.ι_l_assoc, ← hσ, Sigma.ι_comp_desc]
  refine ⟨_, (isPushout i d).inl_desc g (Sigma.desc σ) he, (isPushout i d).hom_ext ?_ ?_⟩
  · rw [(isPushout i d).inl_desc_assoc, hg]
    rfl
  · rw [(isPushout i d).inr_desc_assoc]
    refine Sigma.hom_ext _ _ fun c ↦ ?_
    rw [Sigma.ι_comp_desc_assoc, hσp, ← c.ι_b_ι]
    simp only [Category.assoc]

/-- **Lifting with a marked vertex.** A lifting problem of a monomorphism `i : A ⟶ B` against
`p : E ⟶ Z` has a solution whenever every new nondegenerate simplex has a marked vertex already in
`A` at whose image in `E` the boundaries can be filled over `Z`. -/
theorem exists_lift_of_boundary_at_vertex (i : A ⟶ B) [Mono i] (p : E ⟶ Z) (a : A ⟶ E) (b : B ⟶ Z)
    (w : a ≫ p = i ≫ b) (v : ∀ n : ℕ, Fin (n + 1)) (P : E _⦋0⦌ → Prop)
    (hp : ∀ n (σ₀ : (∂Δ[n + 1] : SSet) ⟶ E) (β : Δ[n + 1] ⟶ Z), σ₀ ≫ p = ∂Δ[n + 1].ι ≫ β →
      P (σ₀.app _ (boundary.vertex n (v (n + 1)))) →
        ∃ σ : Δ[n + 1] ⟶ E, ∂Δ[n + 1].ι ≫ σ = σ₀ ∧ σ ≫ p = β)
    (h : ∀ d (c : Cell i d), ∃ x : A _⦋0⦌,
      i.app _ x = B.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ (v d)).op c.simplex ∧ P (a.app _ x)) :
    ∃ g : B ⟶ E, i ≫ g = a ∧ g ≫ p = b := by
  let T := relativeCellComplexOfMono i
  let S (d : ℕ) := { g : (skeletonOfMono i d : SSet) ⟶ E //
    stageInclusion i d ≫ g = a ∧ g ≫ p = (skeletonOfMono i d).ι ≫ b }
  let e : (skeletonOfMono i 0 : SSet) ≅ A := T.isoBot
  have hj : stageInclusion i 0 = e.inv := by
    apply (cancel_mono (skeletonOfMono i 0).ι).1
    exact (stageInclusion_ι i 0).trans T.fac.symm
  let base : S 0 := ⟨e.hom ≫ a, by rw [hj, Iso.inv_hom_id_assoc], by
    have h₀ := stageInclusion_ι i 0
    rw [hj, Iso.inv_comp_eq] at h₀
    rw [h₀, Category.assoc, Category.assoc, w]⟩
  have step (d : ℕ) (g : S d) : ∃ g' : S (d + 1), r i d ≫ g'.val = g.val := by
    obtain ⟨g', hg', hgp⟩ := exists_lift_skeleton_succ i d p b g.val g.property.2 fun c ↦ by
      obtain ⟨x, hx, hax⟩ := h d c
      cases d with
      | zero =>
        have hv : v 0 = 0 := Fin.eq_zero _
        rw [hv, SimplexCategory.const_eq_id, op_id, B.map_id, ConcreteCategory.id_apply] at hx
        exact (c.notMem ⟨x, hx⟩).elim
      | succ n =>
        refine hp n _ _ ?_ ?_
        · rw [Category.assoc, Category.assoc, g.property.2, ← c.ι_b_ι]
          have := c.ι_t_ι_eq_ι_l_b_ι_assoc b
          simpa only [Category.assoc] using this
        · let y := boundary.vertex.{u} n (v (n + 1))
          have he : (c.ιSigmaBoundary ≫ t i _).app _ y = (stageInclusion i (n + 1)).app _ x := by
            have hi := stageInclusion_ι i (n + 1)
            apply (mono_iff_injective ((skeletonOfMono i (n + 1)).ι.app _)).1 (by infer_instance)
            exact (c.vertex_eq _).trans ((congr($(hi).app _ x)).trans hx).symm
          rw [← g.property.1, NatTrans.comp_app, ConcreteCategory.comp_apply, ← he] at hax
          exact hax
    exact ⟨⟨g', by rw [← stageInclusion_comp_r, Category.assoc, hg', g.property.1], hgp⟩, hg'⟩
  let s (d : ℕ) : S d := Nat.rec (motive := S) base (fun n g ↦ (step n g).choose) d
  let cocone : Cocone T.F := ⟨E, NatTrans.ofSequence (fun n ↦ (s n).val) fun n ↦
    (step n (s n)).choose_spec.trans (Category.comp_id _).symm⟩
  have hc (n : ℕ) : (skeletonOfMono i n).ι ≫ T.isColimit.desc cocone = (s n).val :=
    T.isColimit.fac cocone n
  refine ⟨T.isColimit.desc cocone, ?_, T.isColimit.hom_ext fun n ↦ ?_⟩
  · have h0 := (s 0).property.1
    rw [← hc, ← Category.assoc, stageInclusion_ι] at h0
    exact h0
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) (hc n)).trans ?_)
    exact (s n).property.2

/-- A functor in a family whose values are terminal over the base is terminal over the
parameters. -/
theorem ihomFamily.isTerminalVertexOver_of_forall_evalAt {q : X ⟶ Z} {f : K ⊗ B ⟶ Z}
    {G : (ihomFamily q f) _⦋0⦌} (hG : ∀ k, IsTerminalVertexOver q ((evalAt q f k).app _ G)) :
    IsTerminalVertexOver (π q f) G := by
  rw [isTerminalVertexOver_iff]
  intro n t b ht hb
  have : Mono (K ◁ ∂Δ[n + 1].ι) := by
    have (m : SimplexCategoryᵒᵖ) : Mono ((K ◁ ∂Δ[n + 1].ι).app m) := by
      rw [mono_iff_injective]
      intro x y (h : ((x.1, x.2.val) : K.obj m × (Δ[n + 1] : SSet.{u}).obj m) = (y.1, y.2.val))
      exact Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)
    exact NatTrans.mono_of_mono_app _
  have key (d : ℕ) (c : Cell (K ◁ ∂Δ[n + 1].ι) d) : ∃ x : (K ⊗ (∂Δ[n + 1] : SSet) : SSet) _⦋0⦌,
      (K ◁ ∂Δ[n + 1].ι).app _ x =
        (K ⊗ Δ[n + 1]).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ (Fin.last d)).op c.simplex ∧
          IsTerminalVertexOver q ((K ◁ t ≫ ev q f).app _ x) := by
    let y := c.simplex
    have hs : Function.Surjective y.2 := by
      by_contra hn
      exact c.notMem ⟨(y.1, ⟨y.2, hn⟩), rfl⟩
    obtain ⟨j, hj⟩ := hs (Fin.last (n + 1))
    have hlast : y.2 (Fin.last d) = Fin.last (n + 1) :=
      Fin.last_le_iff.mp (hj ▸ y.2.down.toOrderHom.monotone (Fin.le_last j))
    let k := K.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ (Fin.last d)).op y.1
    refine ⟨(k, boundary.vertex n (Fin.last (n + 1))), Prod.ext rfl ?_, ?_⟩
    · change (boundary.vertex n (Fin.last (n + 1))).val = _
      rw [← hlast]
      ext a
      simp [y]
    · convert hG k using 1
      rw [evalAt_eq, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
      refine congrArg ((ev q f).app _) (Prod.ext ?_ ht)
      refine (show (const k : ihomFamily q f ⟶ K).app _ G = k from ?_).symm
      refine (show _ = K.map (SimplexCategory.const _ _ 0).op k from rfl).trans ?_
      simp [SimplexCategory.const_eq_id]
  obtain ⟨g, hg, hgq⟩ := exists_lift_of_boundary_at_vertex (K ◁ (∂Δ[n + 1]).ι) q (K ◁ t ≫ ev q f)
    (K ◁ b ≫ f) (by rw [Category.assoc, ev_comp, ← whiskerLeft_comp_assoc, hb,
      whiskerLeft_comp_assoc]) Fin.last (IsTerminalVertexOver q)
    (fun m σ₀ β hβ hσ ↦ (isTerminalVertexOver_iff _ _).1 hσ σ₀ β rfl hβ) key
  refine ⟨lift b g hgq, ihomFamily.hom_ext ?_ ?_, lift_π _ _ _⟩
  · rw [Category.assoc, lift_π, hb]
  · rw [whiskerLeft_comp_assoc, whiskerLeft_lift_ev, hg]

end SSet
