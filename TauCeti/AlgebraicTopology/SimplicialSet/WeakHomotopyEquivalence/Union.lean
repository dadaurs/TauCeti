/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Pushout

/-!
# Weak homotopy equivalences and finite unions of subcomplexes

Let `A i ≤ B i` be finitely many pairs of subcomplexes of a simplicial set `X`. If, for every
nonempty set `t` of indices, the inclusion of the intersection of the `A i` with `i ∈ t` in that
of the `B i` is a weak homotopy equivalence, then so is the inclusion of the union of the `A i` in
the union of the `B i`. This follows from the gluing lemma by induction on the number of indices.

## Main results

* `SSet.Subcomplex.inf_finsetSup`: intersections distribute over finite unions.
* `SSet.Subcomplex.isWeakHomotopyEquivalence_homOfLE_sup`: the gluing lemma for two pairs of
  subcomplexes.
* `SSet.Subcomplex.isWeakHomotopyEquivalence_homOfLE_finsetSup`: the statement above.
-/

public section

universe u

open CategoryTheory Limits

namespace SSet.Subcomplex

variable {X : SSet.{u}}

/-- Intersections of subcomplexes distribute over finite unions. -/
lemma inf_finsetSup {ι : Type*} (s : Finset ι) (A : X.Subcomplex) (B : ι → X.Subcomplex) :
    A ⊓ s.sup B = s.sup fun i ↦ A ⊓ B i := by
  classical
  have h (P Q : X.Subcomplex) : A ⊓ (P ⊔ Q) = A ⊓ P ⊔ A ⊓ Q := by
    ext n x
    exact and_or_left
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert, h, ih]

/-- Whether an inclusion of subcomplexes is a weak homotopy equivalence only depends on the two
subcomplexes. -/
lemma isWeakHomotopyEquivalence_homOfLE_congr {P Q P' Q' : X.Subcomplex} (hP : P = P')
    (hQ : Q = Q') (h₁ : P ≤ Q) (h₂ : P' ≤ Q') (hw : IsWeakHomotopyEquivalence (homOfLE h₁)) :
    IsWeakHomotopyEquivalence (homOfLE h₂) := by
  subst hP hQ
  exact hw

/-- For monomorphisms `f` and `g`, the map `f` is a weak homotopy equivalence exactly when the
inclusion of the image of `f ≫ g` in the image of `g` is one. -/
lemma isWeakHomotopyEquivalence_homOfLE_range_iff {Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Mono f] [Mono g] (h : range (f ≫ g) ≤ range g) :
    IsWeakHomotopyEquivalence (homOfLE h) ↔ IsWeakHomotopyEquivalence f := by
  have e : toRange (f ≫ g) ≫ homOfLE h = f ≫ toRange g := rfl
  constructor
  · intro _
    have : IsWeakHomotopyEquivalence (f ≫ toRange g) := by
      rw [← e]
      infer_instance
    exact .of_postcomp _ (toRange g)
  · intro _
    have : IsWeakHomotopyEquivalence (toRange (f ≫ g) ≫ homOfLE h) := by
      rw [e]
      infer_instance
    exact .of_precomp (toRange (f ≫ g)) _

/-- **The gluing lemma for pairs of subcomplexes.** If the inclusions of `A` in `A'`, of `B` in `B'`
and of `A ⊓ B` in `A' ⊓ B'` are weak homotopy equivalences, then so is the inclusion of `A ⊔ B` in
`A' ⊔ B'`. -/
theorem isWeakHomotopyEquivalence_homOfLE_sup {A A' B B' : X.Subcomplex} (hA : A ≤ A')
    (hB : B ≤ B') [IsWeakHomotopyEquivalence (homOfLE hA)] [IsWeakHomotopyEquivalence (homOfLE hB)]
    [IsWeakHomotopyEquivalence (homOfLE (inf_le_inf hA hB))] :
    IsWeakHomotopyEquivalence (homOfLE (sup_le_sup hA hB)) :=
  have sq : BicartSq (A ⊓ B) A B (A ⊔ B) := ⟨rfl, rfl⟩
  have sq' : BicartSq (A' ⊓ B') A' B' (A' ⊔ B') := ⟨rfl, rfl⟩
  isWeakHomotopyEquivalence_of_isPushout_of_isPushout sq.isPushout sq'.isPushout
    (a := homOfLE (inf_le_inf hA hB)) (b := homOfLE hA) (c := homOfLE hB) rfl rfl rfl

/-- **The gluing lemma for finite unions.** Let `A i ≤ B i` be finitely many pairs of subcomplexes
of `X`. If the inclusion of the intersection of the `A i` in that of the `B i`, for `i` in any
nonempty set of indices, is a weak homotopy equivalence, then so is the inclusion of the union of
the `A i` in the union of the `B i`. -/
theorem isWeakHomotopyEquivalence_homOfLE_finsetSup {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {A B : ι → X.Subcomplex} (h : ∀ i, A i ≤ B i)
    (hW : ∀ t ⊆ s, t.Nonempty → IsWeakHomotopyEquivalence
      (homOfLE (Finset.inf_mono_fun (s := t) fun i _ ↦ h i))) :
    IsWeakHomotopyEquivalence (homOfLE (Finset.sup_mono_fun (s := s) fun i _ ↦ h i)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction generalizing A B with
  | singleton i =>
    exact isWeakHomotopyEquivalence_homOfLE_congr (by simp) (by simp) _ _
      (hW {i} subset_rfl (Finset.singleton_nonempty i))
  | cons i s hi _ ih =>
    have h₁ := isWeakHomotopyEquivalence_homOfLE_congr (P' := A i) (Q' := B i) (by simp)
      (by simp) _ (h i)
      (hW {i} (by simp) (Finset.singleton_nonempty i))
    have h₂ := ih h fun t ht ↦ hW t (ht.trans (Finset.subset_cons hi))
    have h₃ := ih (A := fun j ↦ A i ⊓ A j) (B := fun j ↦ B i ⊓ B j)
      (fun j ↦ inf_le_inf (h i) (h j)) fun t ht ht' ↦ by
        refine isWeakHomotopyEquivalence_homOfLE_congr ?_ ?_ _ _
          (hW (insert i t) ?_ (Finset.insert_nonempty i t))
        · obtain ⟨j, hj⟩ := ht'
          refine le_antisymm (Finset.le_inf fun k hk ↦ ?_) ?_
          · exact le_inf (Finset.inf_le (by simp)) (Finset.inf_le (by simp [hk]))
          · rw [Finset.inf_insert]
            exact le_inf ((Finset.inf_le hj).trans inf_le_left)
              (Finset.le_inf fun k hk ↦ (Finset.inf_le hk).trans inf_le_right)
        · obtain ⟨j, hj⟩ := ht'
          refine le_antisymm (Finset.le_inf fun k hk ↦ ?_) ?_
          · exact le_inf (Finset.inf_le (by simp)) (Finset.inf_le (by simp [hk]))
          · rw [Finset.inf_insert]
            exact le_inf ((Finset.inf_le hj).trans inf_le_left)
              (Finset.le_inf fun k hk ↦ (Finset.inf_le hk).trans inf_le_right)
        · rw [Finset.cons_eq_insert]
          exact Finset.insert_subset_insert i ht
    have h₃' := isWeakHomotopyEquivalence_homOfLE_congr (inf_finsetSup s (A i) A).symm
      (inf_finsetSup s (B i) B).symm _
      (inf_le_inf (h i) (Finset.sup_mono_fun fun i _ ↦ h i)) h₃
    exact isWeakHomotopyEquivalence_homOfLE_congr (Finset.sup_cons hi).symm
      (Finset.sup_cons hi).symm _ _
      (isWeakHomotopyEquivalence_homOfLE_sup (h i) (Finset.sup_mono_fun fun i _ ↦ h i))

end SSet.Subcomplex
