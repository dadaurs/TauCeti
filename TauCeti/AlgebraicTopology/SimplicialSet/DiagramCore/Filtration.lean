/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.Restriction
import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# The filtration argument for cartesian gluing

Let a simplicial set be the union of an increasing sequence of subcomplexes. Fix
a quasicategory of coefficients. We show that restriction to stage zero is a
trivial fibration provided diagrams at stage $n$ extend to stage $n + 1$ relative
to a parameter boundary, with agreement required **only on stage zero**.

In the application to cartesian gluing, stage zero consists of cartesian diagrams,
stage $n$ allows defects of truncation level $n-2$, and the weakly contractible
spaces of cartesianizations only have preferred sections over stage zero.
The proof uses cancellation of trivial fibrations to obtain compatible lifts
throughout the sequence. It does not require a model structure for quasicategories.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 1.9 and the proof of Theorem 5.1.
-/

public section

open CategoryTheory Simplicial MonoidalClosed MorphismProperty

universe u v

namespace CategoryTheory.MonoidalClosed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [MonoidalClosed C] {A B L K : C}

private lemma transpose_lifting (j : A ⟶ B) (f : L ⟶ K) (Q : C)
    (h : HasLiftingProperty f ((pre j).app Q)) : HasLiftingProperty j ((pre f).app Q) := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  have t : CommSq (ihomSwapEquiv L B Q b) f ((pre j).app Q) (ihomSwapEquiv K A Q a) :=
    ⟨by rw [← ihomSwapEquiv_comp, ← sq.w, ihomSwapEquiv_comp_pre_app]⟩
  refine ⟨⟨{ l := (ihomSwapEquiv K B Q).symm t.lift, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply (ihomSwapEquiv K A Q).injective
    rw [ihomSwapEquiv_comp, Equiv.apply_symm_apply, t.fac_right]
  · apply (ihomSwapEquiv L B Q).injective
    rw [ihomSwapEquiv_comp_pre_app, Equiv.apply_symm_apply, t.fac_left]

/-- Exchanging the exponents transposes a lifting problem for restriction. -/
lemma hasLiftingProperty_pre_app_iff (j : A ⟶ B) (f : L ⟶ K) (Q : C) :
    HasLiftingProperty j ((pre f).app Q) ↔ HasLiftingProperty f ((pre j).app Q) :=
  ⟨transpose_lifting f j Q, transpose_lifting j f Q⟩

end CategoryTheory.MonoidalClosed

namespace SSet

variable {K L M A B Q : SSet.{u}}

/-- The lifting criterion for a map to induce a trivial fibration on functor
simplicial sets, in terms of a boundary parameter on the target. -/
theorem rlp_monomorphisms_pre_app_iff (f : L ⟶ K) (Q : SSet.{u}) :
    (monomorphisms SSet.{u}).rlp ((pre f).app Q) ↔
      ∀ l : ℕ, HasLiftingProperty f ((pre ∂Δ[l].ι).app Q) := by
  rw [rlp_monomorphisms]
  constructor
  · intro h l
    exact (hasLiftingProperty_pre_app_iff _ _ _).mp
      (h _ (modelCategoryQuillen.boundary_ι_mem_I l))
  · rintro h _ _ _ ⟨l⟩
    exact (hasLiftingProperty_pre_app_iff _ _ _).mpr (h l)

/-- Left lifting passes to the inclusion of the first stage in a countable union. -/
theorem Subcomplex.hasLiftingProperty_ι_of_iSup_eq_top (W : ℕ →o K.Subcomplex)
    (hW : ⨆ n, W n = ⊤) (p : A ⟶ B)
    (h : ∀ n : ℕ, HasLiftingProperty (homOfLE (W.monotone n.le_succ)) p) :
    HasLiftingProperty (W 0).ι p := by
  refine ⟨fun {v a} sq ↦ ?_⟩
  let F (n : ℕ) := {b : (W n : SSet) ⟶ A // b ≫ p = (W n).ι ≫ a}
  have next (n : ℕ) (b : F n) :
      ∃ c : F (n + 1), homOfLE (W.monotone n.le_succ) ≫ c.val = b.val := by
    have := h n
    have s : CommSq b.val (homOfLE (W.monotone n.le_succ)) p ((W (n + 1)).ι ≫ a) :=
      ⟨by rw [b.property, homOfLE_ι_assoc]⟩
    exact ⟨⟨s.lift, s.fac_right⟩, s.fac_left⟩
  let b : ∀ n, F n := Nat.rec ⟨v, sq.w⟩ fun n x ↦ (next n x).choose
  obtain ⟨u, hu⟩ := exists_ι_comp_eq_of_iSup_eq_top hW (fun n ↦ (b n).val)
    (fun n ↦ (next n (b n)).choose_spec)
  refine ⟨⟨{ l := u, fac_left := hu 0, fac_right := ?_ }⟩⟩
  apply hom_ext_of_iSup_eq_top hW
  intro n
  rw [← Category.assoc, hu, (b n).property]

/-- One filtration step. It suffices to recover the given diagrams over the initial
stage if restriction to it is already a trivial fibration. -/
theorem rlp_monomorphisms_pre_app_comp_of_extension (i : M ⟶ L) (f : L ⟶ K)
    (hi : (monomorphisms SSet.{u}).rlp ((pre i).app Q))
    (step : ∀ (l : ℕ) (v : L ⟶ (ihom Δ[l]).obj Q)
        (a : K ⟶ (ihom (∂Δ[l] : SSet)).obj Q),
      v ≫ (pre ∂Δ[l].ι).app Q = f ≫ a →
      ∃ u : K ⟶ (ihom Δ[l]).obj Q, (i ≫ f) ≫ u = i ≫ v ∧ u ≫ (pre ∂Δ[l].ι).app Q = a) :
    (monomorphisms SSet.{u}).rlp ((pre (i ≫ f)).app Q) := by
  rw [rlp_monomorphisms_pre_app_iff] at hi ⊢
  intro l
  have := hi l
  refine ⟨fun {v a} sq ↦ ?_⟩
  have t : CommSq v i ((pre ∂Δ[l].ι).app Q) (f ≫ a) := ⟨by rw [sq.w, Category.assoc]⟩
  obtain ⟨u, hu, hu'⟩ := step l t.lift a t.fac_right
  exact ⟨⟨{ l := u, fac_left := hu.trans t.fac_left, fac_right := hu' }⟩⟩

/-- In a countable filtration, relative extension with prescribed values only on
the bottom stage implies that restriction to the bottom is a trivial fibration. -/
theorem rlp_monomorphisms_pre_app_of_filtration [Q.Quasicategory] (W : ℕ →o K.Subcomplex)
    (hW : ⨆ n, W n = ⊤)
    (step : ∀ (n l : ℕ) (v : (W n : SSet) ⟶ (ihom Δ[l]).obj Q)
        (a : (W (n + 1) : SSet) ⟶ (ihom (∂Δ[l] : SSet)).obj Q),
      v ≫ (pre ∂Δ[l].ι).app Q = Subcomplex.homOfLE (W.monotone n.le_succ) ≫ a →
      ∃ u : (W (n + 1) : SSet) ⟶ (ihom Δ[l]).obj Q,
        Subcomplex.homOfLE (W.monotone (Nat.zero_le (n + 1))) ≫ u =
          Subcomplex.homOfLE (W.monotone (Nat.zero_le n)) ≫ v ∧ u ≫ (pre ∂Δ[l].ι).app Q = a) :
    (monomorphisms SSet.{u}).rlp ((pre (W 0).ι).app Q) := by
  let i (n : ℕ) := Subcomplex.homOfLE (W.monotone (Nat.zero_le n))
  let f (n : ℕ) := Subcomplex.homOfLE (W.monotone n.le_succ)
  have hi (n : ℕ) : (monomorphisms SSet.{u}).rlp ((pre (i n)).app Q) := by
    induction n with
    | zero =>
      have h : i 0 = 𝟙 _ := Subcomplex.homOfLE_refl _
      rw [h, pre_id, NatTrans.id_app]
      exact MorphismProperty.id_mem _ _
    | succ n ih => exact rlp_monomorphisms_pre_app_comp_of_extension (i n) (f n) ih (step n)
  have hf (n : ℕ) : (monomorphisms SSet.{u}).rlp ((pre (f n)).app Q) := by
    apply rlp_monomorphisms_pre_app_of_comp (f n) _ (hi n)
    rw [← NatTrans.comp_app, ← pre_map]
    exact hi (n + 1)
  rw [rlp_monomorphisms_pre_app_iff]
  intro l
  exact Subcomplex.hasLiftingProperty_ι_of_iSup_eq_top W hW _ fun n ↦
    (rlp_monomorphisms_pre_app_iff _ _).mp (hf n) l

end SSet
