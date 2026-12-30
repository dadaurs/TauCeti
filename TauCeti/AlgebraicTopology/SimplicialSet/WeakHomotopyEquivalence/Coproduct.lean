/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence

/-!
# Weak homotopy equivalences and coproducts

A coproduct of weak homotopy equivalences of simplicial sets is a weak homotopy equivalence. We
state this for a decomposition of a given map: a family of maps `Y' i ⟶ Y` presents `Y` as the
coproduct of the `Y' i` when every simplex of `Y` comes from exactly one simplex of exactly one of
the `Y' i`.

## Main definitions

* `SSet.IsDisjointCover`: a family of maps presents its target as the coproduct of its sources.

## Main results

* `SSet.IsDisjointCover.exists_desc`: maps out of the target can be defined on the members.
* `SSet.IsDisjointCover.of_isPullback`: disjoint covers are stable under base change.
* `SSet.IsDisjointCover.isWeakHomotopyEquivalence`: a map which decomposes into weak homotopy
  equivalences is a weak homotopy equivalence.
-/

public section

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace SSet

/-- A family of maps `g i : Y' i ⟶ Y` is a *disjoint cover* if every simplex of `Y` is the image of
exactly one simplex of exactly one `Y' i`, that is, if it presents `Y` as the coproduct of the
`Y' i`. -/
structure IsDisjointCover {ι : Type v} {Y : SSet.{u}} {Y' : ι → SSet.{u}} (g : ∀ i, Y' i ⟶ Y) :
    Prop where
  bijective (n : SimplexCategoryᵒᵖ) :
    Function.Bijective fun x : Σ i, (Y' i).obj n ↦ (g x.1).app n x.2

namespace IsDisjointCover

variable {ι : Type v} {X Y Z : SSet.{u}} {X' Y' : ι → SSet.{u}} {g : ∀ i, Y' i ⟶ Y}

/-- A map out of the target of a disjoint cover can be defined on the members of the cover. -/
lemma exists_desc (hg : IsDisjointCover g) (h : ∀ i, Y' i ⟶ Z) :
    ∃ k : Y ⟶ Z, ∀ i, g i ≫ k = h i := by
  let e (n) := Equiv.ofBijective _ (hg.bijective n)
  have he (n) (i) (y : (Y' i).obj n) : (e n).symm ((g i).app n y) = ⟨i, y⟩ :=
    (e n).symm_apply_eq.2 rfl
  refine ⟨{ app n := ↾fun y ↦ (h ((e n).symm y).1).app n ((e n).symm y).2
            naturality n m a := ?_ }, fun i ↦ ?_⟩
  · ext y
    obtain ⟨⟨i, y⟩, rfl⟩ := (hg.bijective n).2 y
    have : Y.map a ((g i).app n y) = (g i).app m ((Y' i).map a y) :=
      (NatTrans.naturality_apply (g i) a y).symm
    dsimp
    rw [this, he, he]
    exact NatTrans.naturality_apply (h i) a y
  · ext n y
    dsimp
    rw [he]

/-- Maps out of the target of a disjoint cover are determined by their restrictions. -/
lemma hom_ext (hg : IsDisjointCover g) {k k' : Y ⟶ Z} (h : ∀ i, g i ≫ k = g i ≫ k') : k = k' := by
  ext n y
  obtain ⟨⟨i, y⟩, rfl⟩ := (hg.bijective n).2 y
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) n) y

/-- The product of a disjoint cover with a simplicial set. -/
lemma whiskerRight (hg : IsDisjointCover g) (K : SSet.{u}) : IsDisjointCover fun i ↦ g i ▷ K where
  bijective n := by
    refine ⟨?_, fun ⟨y, k⟩ ↦ ?_⟩
    · rintro ⟨i, y, k⟩ ⟨j, z, l⟩ h
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj ((hg.bijective n).1 (a₁ := ⟨i, y⟩) (a₂ := ⟨j, z⟩) h₁)
      obtain rfl := eq_of_heq h
      obtain rfl : k = l := h₂
      rfl
    · obtain ⟨⟨i, y⟩, rfl⟩ := (hg.bijective n).2 y
      exact ⟨⟨i, y, k⟩, rfl⟩

/-- Disjoint covers are stable under base change. -/
lemma of_isPullback (hg : IsDisjointCover g) {f : X ⟶ Y} {g' : ∀ i, X' i ⟶ X}
    {f' : ∀ i, X' i ⟶ Y' i} (sq : ∀ i, IsPullback (g' i) (f' i) f (g i)) : IsDisjointCover g' where
  bijective n := by
    induction n using Opposite.rec with | _ n
    induction n using SimplexCategory.rec with | _ n
    have hw (i) (x : (X' i) _⦋n⦌) : f.app _ ((g' i).app _ x) = (g i).app _ ((f' i).app _ x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (sq i).w _) x
    refine ⟨?_, fun x ↦ ?_⟩
    · rintro ⟨i, x⟩ ⟨j, y⟩ h
      have h : (g' i).app _ x = (g' j).app _ y := h
      have h' := (hg.bijective _).1 (a₁ := ⟨i, (f' i).app _ x⟩) (a₂ := ⟨j, (f' j).app _ y⟩)
        ((hw i x).symm.trans ((congrArg _ h).trans (hw j y)))
      obtain ⟨rfl, h'⟩ := Sigma.mk.inj h'
      refine Sigma.ext rfl (heq_of_eq (yonedaEquiv.symm.injective ((sq i).hom_ext ?_ ?_)))
      · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h]
      · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, eq_of_heq h']
    · obtain ⟨⟨i, y⟩, hy⟩ := (hg.bijective _).2 (f.app _ x)
      let l := (sq i).lift (yonedaEquiv.symm x) (yonedaEquiv.symm y) (by
        rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
        exact congrArg _ hy.symm)
      refine ⟨⟨i, yonedaEquiv l⟩, ?_⟩
      change (g' i).app _ (yonedaEquiv l) = x
      rw [← yonedaEquiv_comp, (sq i).lift_fst, Equiv.apply_symm_apply]

/-- Homotopies between maps out of the target of a disjoint cover can be defined on the members. -/
lemma nonempty_homotopy (hg : IsDisjointCover g) {k k' : Y ⟶ Z}
    (h : ∀ i, Nonempty (Homotopy (g i ≫ k) (g i ≫ k'))) : Nonempty (Homotopy k k') := by
  have H i := (h i).some
  obtain ⟨K, hK⟩ := (hg.whiskerRight Δ[1]).exists_desc fun i ↦ (H i).h
  refine ⟨Homotopy.mk' K (hg.hom_ext fun i ↦ ?_) (hg.hom_ext fun i ↦ ?_)⟩
  · rw [← ι₀_comp_assoc, hK, (H i).h₀]
  · rw [← ι₁_comp_assoc, hK, (H i).h₁]

/-- **Coproducts of weak homotopy equivalences.** A map which decomposes into weak homotopy
equivalences between the members of disjoint covers is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence (hg : IsDisjointCover g) {f : X ⟶ Y} {g' : ∀ i, X' i ⟶ X}
    (hg' : IsDisjointCover g') {f' : ∀ i, X' i ⟶ Y' i} (w : ∀ i, g' i ≫ f = f' i ≫ g i)
    (h : ∀ i, IsWeakHomotopyEquivalence (f' i)) : IsWeakHomotopyEquivalence f := by
  refine (isWeakHomotopyEquivalence_iff_homotopy f).2 fun Z _ ↦ ⟨fun a ↦ ?_, fun b b' ⟨H⟩ ↦ ?_⟩
  · choose b hb using fun i ↦ IsWeakHomotopyEquivalence.exists_homotopy (f' i) (g' i ≫ a)
    obtain ⟨k, hk⟩ := hg.exists_desc b
    refine ⟨k, hg'.nonempty_homotopy fun i ↦ ?_⟩
    rw [reassoc_of% w i, hk i]
    exact hb i
  · refine hg.nonempty_homotopy fun i ↦ ?_
    refine ((isWeakHomotopyEquivalence_iff_homotopy (f' i)).1 (h i) Z).2 _ _ ?_
    rw [← reassoc_of% w i, ← reassoc_of% w i]
    exact ⟨H.precomp (g' i)⟩

end IsDisjointCover

end SSet
