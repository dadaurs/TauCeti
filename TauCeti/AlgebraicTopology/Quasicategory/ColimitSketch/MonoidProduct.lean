/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidDiagram
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Segal

/-!
# Reducing the operations of a homotopy commutative monoid to its product

Let `M` be a functor from finite pointed sets to quasicategories such that `M⟨n⟩ ⟶ M⟨1⟩ ^ n` is an
equivalence for `n = 0` and `n = 2`. If multiplication by each object of `M⟨1⟩` preserves
colimits of given shapes, then the operations of `n` variables preserve them in each variable.

## Main definitions

* `SSet.PreservesProductColimits K M`: multiplication by an object preserves colimits.

## Main results

* `SSet.PreservesProductColimits.isMultilinearMonoid`.

## References

* J. Lurie, *Higher Algebra*, §2.4.2 and Definition 3.1.1.18.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  TauCeti

namespace SSet

open HomotopyCategory

section reindex

variable {I I' : Type} {ι : Type w'} {K : ι → SSet.{u}} {T D : SSet.{u}} {A : I → SSet.{u}}
  [∀ i, Quasicategory (A i)] {q : ∀ i, T ⟶ A i} {F : T ⟶ D}

/-- Functors multilinear over a family are multilinear over each reindexing of the family by a
bijection. -/
lemma IsMultilinearOver.reindex (hF : IsMultilinearOver K q F) {e : I' → I}
    (he : Function.Bijective e) : IsMultilinearOver K (fun i ↦ q (e i)) F := by
  let e' := Equiv.ofBijective e he
  have h (i') (j) (hij : e i' = j) : IsMultilinearOver K (fun _ : Unit ↦ q (e i')) (𝟙 T ≫ q j) := by
    subst hij
    exact isMultilinearOver_self K (fun _ : Unit ↦ q (e i')) ()
  have key := IsMultilinearOver.precomp (q' := fun i ↦ q (e i)) (R := fun _ ↦ Unit)
    (fun j _ ↦ e'.symm j)
    ⟨fun ⟨i, _⟩ ⟨j, _⟩ hij ↦ by obtain rfl := e'.symm.injective hij; rfl,
      fun i ↦ ⟨⟨e' i, ()⟩, e'.symm_apply_apply i⟩⟩ (𝟙 T)
      (fun j ↦ h _ _ (e'.apply_symm_apply j)) hF
  exact key

end reindex

variable {ι : Type w'} (K : ι → SSet.{u}) (M : FinPointed.{u} ⥤ SSet.{u})

/-- Multiplication by each object of `M⟨1⟩` preserves colimits of the shapes `K`. We express the
multiplication by `a` through a functor `s : M⟨1⟩ ⟶ M⟨2⟩` with components the constant functor
at `a` and the identity. -/
@[expose]
def PreservesProductColimits : Prop :=
  ∀ a : (M.obj (.mk 1)) _⦋0⦌, ∃ s : M.obj (.mk 1) ⟶ M.obj (.mk 2),
    EquivalentFunctors (s ≫ M.map (FinPointed.ρ (n := .mk 2) (0 : Fin 2))) (const a) ∧
    EquivalentFunctors (s ≫ M.map (FinPointed.ρ (n := .mk 2) (1 : Fin 2))) (𝟙 _) ∧
    PreservesColimitsOfShapes K (s ≫ M.map (FinPointed.fold (.mk 2)))

namespace PreservesProductColimits

variable {K M} [∀ n, Quasicategory (M.obj n)]
  (hS : ∀ n : FinPointed.{u}, QCat.IsCategoricalEquivalence (X := ⟨M.obj n, inferInstance⟩)
    (Y := ⟨piObj fun _ : Fin n.len ↦ M.obj (.mk 1), inferInstance⟩)
      (ObjectProperty.homMk (piObj.lift fun i ↦ M.map (FinPointed.ρ i))))

variable (M) in
/-- The functors given by the inert projections at the elements of a fibre. -/
private abbrev fiberMaps {m n : FinPointed.{u}} (α : m ⟶ n) (l : Fin n.len)
    (i : FinPointed.Hom.Over α l) : M.obj m ⟶ M.obj (.mk 1) :=
  M.map (FinPointed.ρ i.val)

include hS

/-- The operation without variables. -/
private lemma isMultilinearOver_of_isEmpty {m : FinPointed.{u}} (γ : m ⟶ .mk 1)
    [hγ : IsEmpty (FinPointed.Hom.Over γ (0 : Fin 1))] :
    IsMultilinearOver K (fiberMaps M γ (0 : Fin 1)) (M.map γ) := by
  let z : m ⟶ .mk 0 := .mk (fun _ ↦ 0) rfl
  let z' : FinPointed.mk 0 ⟶ .mk 1 := .mk (fun _ ↦ 0) rfl
  have h : γ = z ≫ z' := by
    ext x
    by_contra hx
    have hx : γ.toFun x ≠ 0 := fun h ↦ hx (congrArg Fin.val h)
    obtain ⟨i, rfl⟩ := FinPointed.exists_eq_succ_of_toFun_ne_zero (g := γ) hx
    exact hγ.false ⟨i, Fin.eq_one_of_ne_zero _ hx⟩
  obtain ⟨G, hG, -⟩ := (hS (.mk 0)).exists_equivalentFunctors
  let t : (piObj fun _ : FinPointed.Hom.Over γ (0 : Fin 1) ↦ M.obj (.mk 1)) ⟶
      piObj fun _ : Fin 0 ↦ M.obj (.mk 1) := piObj.lift fun i ↦ i.elim0
  refine ⟨t ≫ G ≫ M.map z', fun k φ ⟨i, _⟩ ↦ hγ.elim i, ?_⟩
  have h₁ : piObj.lift (fiberMaps M γ (0 : Fin 1)) ≫ t =
      M.map z ≫ piObj.lift fun i : Fin 0 ↦ M.map (FinPointed.ρ (n := .mk 0) i) :=
    piObj.hom_ext fun i ↦ i.elim0
  refine EquivalentFunctors.trans (g := M.map z ≫ M.map z')
    (.of_eq ((congrArg M.map h).trans (M.map_comp _ _))) ?_
  rw [reassoc_of% h₁]
  exact ((hG.comp_right (M.map z')).comp_left (M.map z)).symm

/-- The swap of the two elements of `⟨2⟩`. -/
private def swap : FinPointed.mk.{u} 2 ⟶ .mk 2 := .mk ![0, 2, 1] rfl

omit hS in
private lemma exists_section_pair (h : PreservesProductColimits K M) (i : Fin 2)
    (a : (M.obj (.mk 1)) _⦋0⦌) : ∃ s : M.obj (.mk 1) ⟶ M.obj (.mk 2),
      EquivalentFunctors (s ≫ piObj.lift fun i : Fin 2 ↦ M.map (FinPointed.ρ (n := .mk 2) i))
        (piObj.lift fun j : Fin 2 ↦ if j = i then 𝟙 _ else const a) ∧
      PreservesColimitsOfShapes K (s ≫ M.map (FinPointed.fold (.mk 2))) := by
  obtain ⟨s, hs₀, hs₁, hs⟩ := h a
  obtain rfl | rfl := Fin.exists_fin_two.mp ⟨i, rfl⟩
  · have h₀ : swap ≫ FinPointed.ρ (n := .mk 2) (0 : Fin 2) =
        FinPointed.ρ (n := .mk 2) (1 : Fin 2) := by
      ext x
      rw [FinPointed.comp_toFun, FinPointed.ρ_toFun, FinPointed.ρ_toFun]
      fin_cases x <;> rfl
    have h₁ : swap ≫ FinPointed.ρ (n := .mk 2) (1 : Fin 2) =
        FinPointed.ρ (n := .mk 2) (0 : Fin 2) := by
      ext x
      rw [FinPointed.comp_toFun, FinPointed.ρ_toFun, FinPointed.ρ_toFun]
      fin_cases x <;> rfl
    have h₂ : swap ≫ FinPointed.fold (.mk 2) = FinPointed.fold (.mk 2) := by
      ext x
      rw [FinPointed.comp_toFun, FinPointed.fold_toFun, FinPointed.fold_toFun]
      fin_cases x <;> rfl
    refine ⟨s ≫ M.map swap, .piObjLift (f := fun i ↦ (s ≫ M.map swap) ≫ _) fun j ↦ ?_, ?_⟩
    · rw [Category.assoc, ← M.map_comp]
      obtain rfl | rfl := Fin.exists_fin_two.mp ⟨j, rfl⟩
      · rw [h₀]
        exact hs₁
      · rw [h₁]
        exact hs₀
    · rwa [Category.assoc, ← M.map_comp, h₂]
  · refine ⟨s, .piObjLift (f := fun i ↦ s ≫ _) fun j ↦ ?_, hs⟩
    obtain rfl | rfl := Fin.exists_fin_two.mp ⟨j, rfl⟩
    · exact hs₀
    · exact hs₁

/-- The product. -/
private lemma isMultilinearOver_two (h : PreservesProductColimits K M) :
    IsMultilinearOver K (fun i : Fin 2 ↦ M.map (FinPointed.ρ (n := .mk 2) i))
      (M.map (FinPointed.fold (.mk 2))) := by
  obtain ⟨G, hG, -⟩ := (hS (.mk 2)).exists_equivalentFunctors
  refine ⟨G ≫ M.map (FinPointed.fold _), ?_, ?_⟩
  · rintro k φ ⟨i, hi, hi'⟩
    obtain ⟨a, ha⟩ : ∃ a, ∀ j ≠ i, φ ≫ piObj.proj _ j = const a := by
      obtain ⟨a, ha⟩ := hi' (Fin.rev i) (by fin_cases i <;> decide)
      refine ⟨a, fun j hj ↦ ?_⟩
      obtain rfl : j = Fin.rev i := by revert hj; fin_cases i <;> fin_cases j <;> decide
      exact ha
    obtain ⟨s, hs, hs'⟩ := exists_section_pair h i a
    let l : M.obj (.mk 1) ⟶ piObj fun _ : Fin 2 ↦ M.obj (.mk 1) :=
      piObj.lift fun j ↦ if j = i then 𝟙 _ else const a
    have hl : PreservesColimitsOfShapes K (l ≫ G ≫ M.map (FinPointed.fold _)) :=
      (EquivalentFunctors.preservesColimitsOfShapes_iff K
        ((hs.symm.comp_right (G ≫ M.map (FinPointed.fold _))).trans
          ((hG.comp_right (M.map (FinPointed.fold _))).comp_left s))).2 hs'
    have hφ : φ = (φ ≫ piObj.proj _ i) ≫ l := by
      refine piObj.hom_ext fun j ↦ ?_
      by_cases hj : j = i
      · subst hj
        have h' : l ≫ piObj.proj _ j = 𝟙 _ := ite_eq_left rfl
        exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) h'.symm).trans
          (Category.assoc _ _ _).symm)
      · have h' : l ≫ piObj.proj _ j = const a := ite_eq_right hj
        exact (ha j hj).trans ((comp_const _ _).symm.trans ((congrArg (_ ≫ ·) h'.symm).trans
          (Category.assoc _ _ _).symm))
    have := hl k _ hi
    rw [← Category.assoc] at this
    rwa [hφ]
  · exact (hG.comp_right (M.map (FinPointed.fold _))).symm

omit hS [∀ n, Quasicategory (M.obj n)] in
private lemma comp_ρ_toFun_iff {m n : FinPointed.{u}} (β : m ⟶ n) (j : Fin n.len)
    (i : Fin m.len) : (β ≫ FinPointed.ρ j).toFun i.succ = (0 : Fin 1).succ ↔
      β.toFun i.succ = j.succ := by
  rw [FinPointed.comp_toFun, FinPointed.ρ_toFun]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' h⟩

omit hS in
/-- The components of an operation are its composites with the inert projections. -/
private lemma isMultilinearOver_of_comp_ρ {m n : FinPointed.{u}} (β : m ⟶ n) (j : Fin n.len)
    (h : IsMultilinearOver K (fiberMaps M (β ≫ FinPointed.ρ j) (0 : Fin 1))
      (M.map (β ≫ FinPointed.ρ j))) :
    IsMultilinearOver K (fiberMaps M β j) (M.map β ≫ M.map (FinPointed.ρ j)) := by
  rw [M.map_comp] at h
  exact h.reindex (e := fun i : FinPointed.Hom.Over β j ↦
    ⟨i.val, (comp_ρ_toFun_iff β j _).2 i.property⟩)
      ⟨fun i i' h ↦ Subtype.ext (Subtype.mk.inj h),
        fun i ↦ ⟨⟨i.val, (comp_ρ_toFun_iff β j _).1 i.property⟩, rfl⟩⟩

private lemma isMultilinearOver_one (h : PreservesProductColimits K M) (N : ℕ) :
    ∀ {m : FinPointed.{u}} (γ : m ⟶ .mk 1), Nat.card (FinPointed.Hom.Over γ (0 : Fin 1)) ≤ N →
    IsMultilinearOver K (fiberMaps M γ (0 : Fin 1)) (M.map γ) := by
  induction N with
  | zero =>
    intro m γ hγ
    have : IsEmpty (FinPointed.Hom.Over γ (0 : Fin 1)) :=
      (Nat.card_eq_zero.1 (Nat.le_zero.1 hγ)).resolve_right fun h ↦ h.not_finite inferInstance
    exact isMultilinearOver_of_isEmpty hS γ
  | succ N ih =>
    intro m γ hγ
    by_cases he : IsEmpty (FinPointed.Hom.Over γ (0 : Fin 1))
    · exact isMultilinearOver_of_isEmpty hS γ
    obtain ⟨i₀⟩ := not_isEmpty_iff.1 he
    -- We separate the variable `i₀` from the others.
    let β : m ⟶ .mk 2 := .mk
      (fun x ↦ if γ.toFun x = 0 then 0 else if x = i₀.val.succ then 1 else 2) (by simp)
    have hβx (x) : β.toFun x = if γ.toFun x = 0 then 0 else if x = i₀.val.succ then 1 else 2 := rfl
    have hi₀ : γ.toFun i₀.val.succ ≠ 0 := by rw [i₀.property]; exact Fin.succ_ne_zero _
    have hβ : γ = β ≫ FinPointed.fold (.mk 2) := by
      ext x
      rw [FinPointed.comp_toFun, FinPointed.fold_toFun, hβx]
      by_cases h₁ : γ.toFun x = 0
      · simp [h₁]
      · rw [ite_eq_right h₁, Fin.eq_one_of_ne_zero _ h₁]
        split_ifs with h₂ h₃ h₃
        · exact absurd h₃ (by decide)
        · rfl
        · exact absurd h₃ (by decide)
        · rfl
    have hβ₀ : β ≫ FinPointed.ρ (n := .mk 2) (0 : Fin 2) = FinPointed.ρ i₀.val := by
      ext x
      rw [FinPointed.comp_toFun, FinPointed.ρ_toFun, FinPointed.ρ_toFun, hβx]
      by_cases hx : x = i₀.val.succ
      · subst hx
        simp [hi₀]
      · simp only [hx, ite_false]
        split_ifs with h₁ h₂ h₂
        · exact absurd h₂ (by decide)
        · rfl
        · exact absurd h₂ (by decide)
        · rfl
    have h₂ := isMultilinearOver_two hS h
    have hγβ (i : Fin m.len) (j : Fin 2) (hi : β.toFun i.succ = j.succ) :
        γ.toFun i.succ = (0 : Fin 1).succ := by
      refine Fin.eq_one_of_ne_zero _ fun h ↦ Fin.succ_ne_zero j ?_
      rw [← hi, hβx, ite_eq_left h]
    have key := IsMultilinearOver.precomp (q' := fiberMaps M γ (0 : Fin 1))
      (R := fun j : Fin 2 ↦ FinPointed.Hom.Over β j)
      (fun j i ↦ ⟨i.val, hγβ _ _ i.property⟩) ?_ (M.map β) (fun j ↦ ?_) h₂
    · rwa [← M.map_comp, ← hβ] at key
    · refine ⟨fun ⟨j, i, hi⟩ ⟨j', i', hi'⟩ hij ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
      · obtain rfl : i = i' := congrArg Subtype.val hij
        obtain rfl : j = j' := Fin.succ_injective _ (hi.symm.trans hi')
        rfl
      · obtain ⟨j, hj⟩ := FinPointed.exists_eq_succ_of_toFun_ne_zero
          (g := FinPointed.fold (.mk 2)) (x := β.toFun i.succ) (by
            rw [← FinPointed.comp_toFun, ← hβ, hi]
            exact Fin.succ_ne_zero _)
        exact ⟨⟨j, i, hj⟩, rfl⟩
    · refine isMultilinearOver_of_comp_ρ β j ?_
      obtain rfl | rfl := Fin.exists_fin_two.mp ⟨j, rfl⟩
      · rw [hβ₀]
        exact isMultilinearOver_self K _ (MultilinearOperators.overρ i₀.val (0 : Fin 1))
      · refine ih _ (Nat.le_of_lt_succ (lt_of_lt_of_le ?_ hγ))
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have h₁ (i : Fin m.len) (hi : (β ≫ FinPointed.ρ (n := .mk 2) (1 : Fin 2)).toFun i.succ =
            (0 : Fin 1).succ) := (comp_ρ_toFun_iff β (1 : Fin 2) i).1 hi
        refine Fintype.card_lt_of_injective_of_notMem
          (fun i : FinPointed.Hom.Over (β ≫ FinPointed.ρ (n := .mk 2) (1 : Fin 2)) (0 : Fin 1) ↦
            (⟨i.val, hγβ _ _ (h₁ _ i.property)⟩ : FinPointed.Hom.Over γ (0 : Fin 1)))
          (fun i i' h ↦ Subtype.ext (Subtype.mk.inj h)) (b := i₀) ?_
        rintro ⟨⟨i, hi⟩, hi'⟩
        obtain rfl : i = i₀.val := congrArg Subtype.val hi'
        have := h₁ _ hi
        rw [hβx, ite_eq_right hi₀, ite_eq_left rfl] at this
        exact absurd this (by decide)

/-- **Operations of several variables.** If multiplication by each object preserves colimits,
the operations preserve them in each variable. -/
theorem isMultilinearMonoid (h : PreservesProductColimits K M) :
    IsMultilinearMonoid K (𝟙 (M.obj (.mk 1))) := fun _ _ β j ↦ by
  have key := isMultilinearOver_of_comp_ρ β j (isMultilinearOver_one hS h _ _ le_rfl)
  have h₁ : fiberProjections (𝟙 (M.obj (.mk 1))) β j = fiberMaps M β j :=
    funext fun i ↦ Category.comp_id _
  rwa [h₁, Category.comp_id]

end PreservesProductColimits

end SSet

end
