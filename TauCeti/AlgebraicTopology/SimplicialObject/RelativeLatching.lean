/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
public import Mathlib.CategoryTheory.MorphismProperty.Limits
import TauCeti.CategoryTheory.Subfunctor.Pushout

/-!
# Relative latching maps of bisimplicial sets

Let `V` be a class of maps of simplicial sets which has the cancellation property for a
map followed by one of `V` and whose monomorphisms are stable under pushouts. The weak
homotopy equivalences form such a class. For a monomorphism of bisimplicial sets which
belongs to `V` in each degree, the inclusion of the union of its image and the degenerate
simplices into the target belongs to `V` as well. We filter this union by adjoining the degeneracy
images in order.
The preimage of the first `k` stages under the next degeneracy is the corresponding
union one dimension lower, so induction on `k` and a pushout suffice.
-/

universe u

open Simplicial Opposite SSet

namespace CategoryTheory.SimplicialObject

private lemma preimage_range_of_retraction {A B A' B' : SSet.{u}}
    (f : A ⟶ B) (g : A' ⟶ B') (i : B ⟶ B') (p : B' ⟶ B)
    (j : A ⟶ A') (q : A' ⟶ A) (r : i ≫ p = 𝟙 _)
    (hi : j ≫ g = f ≫ i) (hp : q ≫ f = g ≫ p) :
    (Subcomplex.range g).preimage i = Subcomplex.range f := by
  ext a x
  change (∃ y, g.app a y = i.app a x) ↔ ∃ y, f.app a y = x
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨q.app a y, ?_⟩
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app hp a) y
    have e' := ConcreteCategory.congr_hom (NatTrans.congr_app r a) x
    simp only [NatTrans.comp_app_apply] at e e'
    exact e.trans ((congrArg (p.app a) hy).trans e')
  · rintro ⟨y, rfl⟩
    exact ⟨j.app a y, ConcreteCategory.congr_hom (NatTrans.congr_app hi a) y⟩

private lemma preimage_range_σ_of_lt (Y : SimplicialObject SSet.{u}) {n : ℕ}
    (i : Fin (n + 2)) (j : Fin (n + 1)) (h : j.castSucc < i) :
    (Subcomplex.range (Y.σ j.castSucc)).preimage (Y.σ i) = Subcomplex.range (Y.σ j) := by
  have hi := Fin.ne_zero_of_lt h
  have hj : j ≤ i.pred hi := (Fin.le_pred_iff hi).mpr h
  refine preimage_range_of_retraction _ _ _ (Y.δ i.succ) (Y.σ (i.pred hi)) (Y.δ i)
    Y.δ_comp_σ_succ ?_ (Y.δ_comp_σ_of_gt h).symm
  simpa only [Fin.succ_pred] using Y.σ_comp_σ hj

variable {V : MorphismProperty SSet.{u}} [V.HasOfPrecompProperty V]

private lemma mem_sup_range
    [(MorphismProperty.monomorphisms SSet.{u} ⊓ V).IsStableUnderCobaseChange]
    {A B : SSet.{u}} (U : B.Subcomplex) (i : A ⟶ B) [Mono i]
    (hU : V U.ι) (hpre : V (U.preimage i).ι) : V (Subcomplex.range i ⊔ U).ι := by
  have hs := Subfunctor.isPushout_preimage U i fun a ↦
    ((mono_iff_injective (i.app a)).mp inferInstance).injOn
  have : Mono (Subfunctor.fromPreimage U i) :=
    mono_of_mono_fac (Subfunctor.fromPreimage_ι U i)
  have h := (MorphismProperty.monomorphisms SSet.{u} ⊓ V).of_isPushout hs.flip
    ⟨inferInstanceAs (Mono (Subcomplex.ι _)), hpre⟩
  exact V.of_precomp (Subfunctor.homOfLe (le_sup_right : U ≤ Subcomplex.range i ⊔ U)) _ h.2 hU

private lemma iSup_fin_last {α : Type*} [CompleteLattice α] {k : ℕ} (p : Fin (k + 1) → α) :
    (⨆ j, p j) = p (Fin.last k) ⊔ ⨆ j : Fin k, p j.castSucc := by
  refine le_antisymm (iSup_le ?_) (sup_le (le_iSup p _) (iSup_le fun j ↦ le_iSup p _))
  intro j
  cases j using Fin.lastCases with
  | last => exact le_sup_left
  | cast j => exact le_sup_of_le_right (le_iSup (fun j : Fin k ↦ p j.castSucc) j)

variable {X Y : SimplicialObject SSet.{u}} (f : X ⟶ Y)

private lemma preimage_range_σ {n : ℕ} (i : Fin (n + 1)) :
    (Subcomplex.range (f.app (op ⦋n + 1⦌))).preimage (Y.σ i) =
      Subcomplex.range (f.app (op ⦋n⦌)) :=
  preimage_range_of_retraction _ _ _ (Y.δ i.succ) (X.σ i) (X.δ i.succ) Y.δ_comp_σ_succ
    (σ_naturality f i) (δ_naturality f i.succ)

private def stage : (m k : ℕ) → k ≤ m → (Y.obj (op ⦋m⦌)).Subcomplex
  | 0, _, _ => Subcomplex.range (f.app (op ⦋0⦌))
  | n + 1, k, hk => Subcomplex.range (f.app (op ⦋n + 1⦌)) ⊔
      ⨆ j : Fin k, Subcomplex.range (Y.σ (j.castLE hk))

private lemma stage_zero (m : ℕ) :
    stage f m 0 (Nat.zero_le _) = Subcomplex.range (f.app (op ⦋m⦌)) := by
  cases m <;> simp [stage]

private lemma stage_succ {m k : ℕ} (hk : k ≤ m) :
    stage f (m + 1) (k + 1) (by omega) =
      Subcomplex.range (Y.σ (⟨k, by omega⟩ : Fin (m + 1))) ⊔ stage f (m + 1) k (by omega) := by
  rw [stage, stage, iSup_fin_last, sup_left_comm]
  rfl

private lemma stage_preimage_σ {m k : ℕ} (hk : k ≤ m) :
    (stage f (m + 1) k (by omega)).preimage (Y.σ (⟨k, by omega⟩ : Fin (m + 1))) =
      stage f m k hk := by
  cases m with
  | zero =>
    obtain rfl : k = 0 := by omega
    rw [stage_zero, stage_zero, preimage_range_σ]
  | succ n =>
    have preimage_sup {A B : SSet.{u}} (U V : B.Subcomplex) (p : A ⟶ B) :
        (U ⊔ V).preimage p = U.preimage p ⊔ V.preimage p := rfl
    rw [stage, stage, preimage_sup, preimage_range_σ, Subcomplex.preimage_iSup]
    refine congrArg (_ ⊔ ·) (iSup_congr ?_)
    intro j
    exact preimage_range_σ_of_lt Y ⟨k, by omega⟩ (j.castLE hk) j.isLt

variable [V.RespectsIso]
  [(MorphismProperty.monomorphisms SSet.{u} ⊓ V).IsStableUnderCobaseChange]

private lemma stage_mem [Mono f] (h : ∀ a, V (f.app a)) (m k : ℕ) (hk : k ≤ m) :
    V (stage f m k hk).ι := by
  induction k generalizing m with
  | zero =>
    rw [stage_zero]
    rw [← V.cancel_left_of_respectsIso (Subcomplex.toRange (f.app (op ⦋m⦌)))]
    simpa using h _
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hkm := Nat.le_of_succ_le_succ hk
      rw [stage_succ f hkm]
      have : Mono (Y.σ (⟨k, by omega⟩ : Fin (m + 1))) :=
        mono_of_mono_fac Y.δ_comp_σ_succ
      refine mem_sup_range _ _ (ih (m + 1) (by omega)) ?_
      rw [stage_preimage_σ f hkm]
      exact ih m hkm

/-- If a monomorphism of bisimplicial sets belongs to `V` in each degree, then so does its
relative latching map in each positive degree. -/
public theorem relativeLatching_mem [Mono f] (h : ∀ a, V (f.app a)) (n : ℕ) :
    V ((Subcomplex.range (f.app (op ⦋n + 1⦌)) ⊔
      ⨆ i : Fin (n + 1), Subcomplex.range (Y.σ i)).ι) :=
  stage_mem f h (n + 1) (n + 1) le_rfl

end CategoryTheory.SimplicialObject
