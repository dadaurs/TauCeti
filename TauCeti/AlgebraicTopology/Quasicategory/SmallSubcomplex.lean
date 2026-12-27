/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices
public import Mathlib.SetTheory.Cardinal.HasCardinalLT
public import Mathlib.SetTheory.Cardinal.Regular
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.Coslice
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalPresentable
import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Small subcomplexes of quasicategories

Let `κ` be an uncountable regular cardinal. Every subcomplex of a quasicategory with fewer than `κ`
nondegenerate simplices is contained in such a subcomplex which is itself a quasicategory: we add
chosen fillers of all inner horns, and repeat this countably many times.

## Main results

* `SSet.Subcomplex.exists_quasicategory_ge`.

## References

* J. Lurie, *Higher Topos Theory*, §5.4.
-/

public section

open CategoryTheory Limits Simplicial Opposite

universe w u

namespace SSet.Subcomplex

variable {κ : Cardinal.{w}} [Fact κ.IsRegular]

/-- Finite products of sets with fewer than `κ` elements have fewer than `κ` elements. -/
private lemma hasCardinalLT_fin_arrow {T : Type u} (hT : HasCardinalLT T κ) (m : ℕ) :
    HasCardinalLT (Fin m → T) κ := by
  have hκ := (Fact.out : κ.IsRegular).aleph0_le
  induction m with
  | zero => exact hasCardinalLT_of_finite _ κ hκ
  | succ m hm => 
    exact (hasCardinalLT_prod hκ hT hm).of_injective
      (fun f : Fin (m + 1) → T ↦ (f 0, fun j ↦ f j.succ)) fun f g h ↦ by
        obtain ⟨h₀, h₁⟩ := Prod.mk.inj h
        exact funext (Fin.cases h₀ (congrFun h₁))

/-- The inner horns in a simplicial set. -/
private abbrev InnerHorn (X : SSet.{u}) : Type u :=
  Σ (n : ℕ) (i : {i : Fin (n + 3) // 0 < i ∧ i < Fin.last (n + 2)}),
    ((Λ[n + 2, i.val] : SSet.{u}) ⟶ X)

private lemma hasCardinalLT_innerHorn (hκ : Cardinal.aleph0 < κ) {X : SSet.{u}}
    (hX : HasCardinalLT X.N κ) : HasCardinalLT (InnerHorn X) κ := by
  have hX' := (hasCardinalLT_N_iff hκ X).1 hX
  have hn (n : ℕ) : HasCardinalLT (X _⦋n⦌) κ := hX'.of_injective
    (Sigma.mk (β := fun n : ℕ ↦ X _⦋n⦌) n) sigma_mk_injective
  have hN : HasCardinalLT ℕ κ := by
    rw [HasCardinalLT, Cardinal.mk_nat, Cardinal.lift_aleph0, ← Cardinal.lift_aleph0.{0, w},
      Cardinal.lift_lt]
    exact hκ
  refine hasCardinalLT_sigma _ κ hN fun n ↦ hasCardinalLT_sigma _ κ
    (hasCardinalLT_of_finite _ κ hκ.le) fun i ↦ ?_
  refine (hasCardinalLT_fin_arrow ((hasCardinalLT_option_iff _ κ hκ.le).2 (hn (n + 1)))
    (n + 3)).of_injective (fun σ j ↦ if h : j ≠ i.val then some (σ.app _ (horn.face i.val j h))
      else none) fun σ τ h ↦ horn.hom_ext _ _ fun j hj ↦ ?_
  simpa [hj] using congrFun h j

variable {X : SSet.{u}} [Quasicategory X]

/-- A chosen filler in `X` of an inner horn in `A`. -/
private noncomputable def filler (A : X.Subcomplex) (h : InnerHorn (A : SSet)) : Δ[h.1 + 2] ⟶ X :=
  (Quasicategory.hornFilling h.2.1.property.1 h.2.1.property.2 (h.2.2 ≫ A.ι)).choose

private lemma ι_comp_filler (A : X.Subcomplex) (h : InnerHorn (A : SSet)) :
    Λ[h.1 + 2, h.2.1.val].ι ≫ filler A h = h.2.2 ≫ A.ι :=
  (Quasicategory.hornFilling h.2.1.property.1 h.2.1.property.2 (h.2.2 ≫ A.ι)).choose_spec.symm

/-- A subcomplex together with chosen fillers in `X` of its inner horns. -/
private noncomputable def addFillers (A : X.Subcomplex) : X.Subcomplex :=
  A ⊔ ⨆ h, range (filler A h)

private lemma le_addFillers (A : X.Subcomplex) : A ≤ addFillers A :=
  le_sup_left

private lemma range_filler_le (A : X.Subcomplex) (h : InnerHorn (A : SSet)) :
    range (filler A h) ≤ addFillers A :=
  (le_iSup (fun h ↦ range (filler A h)) h).trans le_sup_right

/-- A union of fewer than `κ` subcomplexes with fewer than `κ` nondegenerate simplices has fewer
than `κ` nondegenerate simplices. -/
private lemma hasCardinalLT_iSup {X : SSet.{u}} {ι : Type u} (hι : HasCardinalLT ι κ)
    (A : ι → X.Subcomplex) (hA : ∀ i, HasCardinalLT (A i : SSet).N κ) :
    HasCardinalLT ((⨆ i, A i : X.Subcomplex) : SSet).N κ := by
  refine hasCardinalLT_N_of_jointly_surjective hι hA (fun i ↦ homOfLE (le_iSup A i))
    fun n ⟨y, hy⟩ ↦ ?_
  obtain ⟨i, hi⟩ : ∃ i, y ∈ (A i).obj _ := by simpa using hy
  exact ⟨i, ⟨y, hi⟩, rfl⟩

private lemma hasCardinalLT_addFillers (hκ : Cardinal.aleph0 < κ) (A : X.Subcomplex)
    (hA : HasCardinalLT (A : SSet).N κ) : HasCardinalLT (addFillers A : SSet).N κ := by
  have h := hasCardinalLT_iSup (κ := κ) (ι := Option (InnerHorn (A : SSet)))
    ((hasCardinalLT_option_iff _ κ hκ.le).2 (hasCardinalLT_innerHorn hκ hA))
    (fun o ↦ o.elim A fun h ↦ range (filler A h)) (by
        rintro (_ | h)
        · exact hA
        · exact hasCardinalLT_N_of_jointly_surjective (ι := Unit)
            (hasCardinalLT_of_finite _ κ hκ.le)
            (fun _ ↦ hasCardinalLT_of_finite (Δ[h.1 + 2] : SSet.{u}).N κ hκ.le)
            (fun _ ↦ toRange (filler A h)) fun n ⟨y, x, hx⟩ ↦ ⟨(), x, Subtype.ext hx⟩)
  rw [iSup_option] at h
  exact h

private lemma exists_filler_addFillers (A : X.Subcomplex) {n : ℕ} {i : Fin (n + 3)} (h₀ : 0 < i)
    (hn : i < Fin.last (n + 2)) (σ : (Λ[n + 2, i] : SSet) ⟶ A) :
    ∃ τ : Δ[n + 2] ⟶ (addFillers A : SSet),
      Λ[n + 2, i].ι ≫ τ = σ ≫ homOfLE (le_addFillers A) := by
  let h : InnerHorn (A : SSet) := ⟨n, ⟨i, h₀, hn⟩, σ⟩
  refine ⟨lift (filler A h) (range_filler_le A h), ?_⟩
  rw [← cancel_mono (addFillers A).ι, Category.assoc, lift_ι, Category.assoc, homOfLE_ι]
  exact ι_comp_filler A h

/-- A map from a finite simplicial set to an increasing union of subcomplexes has values in a member
of the sequence. -/
private lemma exists_range_le_of_monotone {X W : SSet.{u}} [Finite W.N] (A : ℕ →o X.Subcomplex)
    (f : W ⟶ X) (hf : range f ≤ ⨆ n, A n) : ∃ n, range f ≤ A n := by
  have h (x : W.N) : ∃ n, f.app _ x.simplex ∈ (A n).obj _ := by
    simpa using hf _ ⟨x.simplex, rfl⟩
  choose k hk using h
  obtain ⟨n, hn⟩ := (Set.finite_range k).bddAbove
  refine ⟨n, ?_⟩
  have ht : (A n).preimage f = ⊤ := (Subcomplex.eq_top_iff_contains_nonDegenerate _).2
    fun m x hx ↦ A.monotone (hn ⟨SSet.N.mk x hx, rfl⟩) _ (hk (SSet.N.mk x hx))
  rintro m _ ⟨x, rfl⟩
  have hx : x ∈ ((A n).preimage f).obj m := ht ▸ trivial
  exact hx

/-- Every subcomplex with fewer than `κ` nondegenerate simplices of a quasicategory is contained in
such a subcomplex which is a quasicategory. -/
theorem exists_quasicategory_ge (hκ : Cardinal.aleph0 < κ) (A : X.Subcomplex)
    (hA : HasCardinalLT (A : SSet).N κ) :
    ∃ B : X.Subcomplex, A ≤ B ∧ HasCardinalLT (B : SSet).N κ ∧ Quasicategory (B : SSet) := by
  let F : ℕ →o X.Subcomplex :=
    ⟨fun n ↦ addFillers^[n] A, monotone_nat_of_le_succ fun n ↦ by
      rw [Function.iterate_succ_apply']
      exact le_addFillers _⟩
  have hF (n : ℕ) : F (n + 1) = addFillers (F n) := Function.iterate_succ_apply' addFillers n A
  refine ⟨⨆ n, F n, le_iSup F 0, ?_, ⟨fun n i σ h₀ hn ↦ ?_⟩⟩
  · have hN : HasCardinalLT (ULift.{u} ℕ) κ := by
      rw [hasCardinalLT_ulift_iff, HasCardinalLT, Cardinal.mk_nat, Cardinal.lift_aleph0,
        ← Cardinal.lift_aleph0.{0, w}, Cardinal.lift_lt]
      exact hκ
    have h := hasCardinalLT_iSup hN (fun n ↦ F n.down) fun ⟨n⟩ ↦ by
      induction n with
      | zero => exact hA
      | succ n ih => exact (hF n).symm ▸ hasCardinalLT_addFillers hκ _ ih
    rwa [iSup_ulift] at h
  · obtain ⟨k, hk⟩ := exists_range_le_of_monotone F (σ ≫ Subcomplex.ι _) (by
      rintro _ _ ⟨x, rfl⟩
      exact (σ.app _ x).property)
    obtain ⟨τ, hτ⟩ := exists_filler_addFillers (F k) h₀ hn (lift _ hk)
    refine ⟨τ ≫ homOfLE ((hF k).symm.le.trans (le_iSup F (k + 1))), ?_⟩
    rw [reassoc_of% hτ, ← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc,
      homOfLE_ι, homOfLE_ι, lift_ι]

end SSet.Subcomplex
