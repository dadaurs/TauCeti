/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Category.Pointed.FinSmash
public import TauCeti.CategoryTheory.Category.Pointed.Marked

/-!
# Maps out of `⟨2⟩` with the last element marked

The finite pointed set `⟨2⟩`, with the last element marked, is `linear (⟨1⟩, false)`. We identify
three maps from it to `⟨1⟩`: the two inert projections are the images under `linear` of the edges
from `(⟨1⟩, false)` to `(⟨1⟩, true)` and to `(⟨0⟩, false)`, and the fold map is the counit of the
adjunction `linear ⊣ unmark` at `mod ⟨0⟩`. We also show that `f ∧ ⟨1⟩` is `f`.

These maps compute the free module `A ⊗ M` on an object `M`.

## References

* J. Lurie, *Higher Algebra*, Corollary 4.2.4.8.
-/

public section

universe u

open CategoryTheory

namespace TauCeti

namespace FinPointed

lemma val_pair_one {m : ℕ} (i : Fin (m + 1)) : (pair i (1 : Fin (1 + 1))).val = i.val := by
  induction i using Fin.cases with
  | zero => exact congrArg Fin.val (pair_zero_left _)
  | succ i =>
    refine (congrArg Fin.val (pair_succ_succ i (0 : Fin 1))).trans ?_
    simp [finProdFinEquiv]

/-- The smash product with `⟨1⟩` does not change a map. -/
lemma smash_map_id_one_toFun_val {m m' : FinPointed.{u}} (f : m ⟶ m')
    (i : Fin (m.len + 1)) (x : Fin ((smash.obj (m, .mk 1)).len + 1)) (h : x.val = i.val) :
    ((smash.map (X := (m, .mk 1)) (Y := (m', .mk 1)) (f, 𝟙 _)).toFun x).val =
      (f.toFun i).val := by
  obtain rfl : x = pair i (1 : Fin (1 + 1)) := Fin.ext (h.trans (val_pair_one i).symm)
  exact (congrArg Fin.val (smash_map_toFun_pair (x := (m, .mk 1)) (y := (m', .mk 1)) (f, 𝟙 _) i
    (1 : Fin (1 + 1)))).trans (val_pair_one _)

end FinPointed

namespace MarkedFinPointed

/-- The map in the shape of the objects without action which forgets the marked element. -/
@[expose]
def toNull : ((.mk 1, .up false) : FinPointed.{u} × ULift.{u} Bool) ⟶ (.mk 1, .up true) :=
  (𝟙 _, homOfLE (Bool.false_le _))

/-- The map in the shape of the objects without action which forgets the unmarked element. -/
@[expose]
def toMod : ((.mk 1, .up false) : FinPointed.{u} × ULift.{u} Bool) ⟶ (.mk 0, .up false) :=
  (⟨fun _ ↦ 0, rfl⟩, 𝟙 _)

lemma isInert_toNull : (toNull.{u}).1.IsInert :=
  (FinPointed.inert_iff _).1 (FinPointed.inert.id_mem _)

lemma isInert_toMod : (toMod.{u}).1.IsInert := by
  rw [FinPointed.Hom.isInert_iff]
  exact fun j hj ↦ absurd (Subsingleton.elim (α := Fin 1) j 0) hj

private lemma smash_eq {b : MarkedFinPointed.{u}} (f : mod (.mk 1) ⟶ b)
    {g : FinPointed.mk.{u} 2 ⟶ FinPointed.smash.obj (b.carrier, .mk 1)}
    (h₁ : ((incl (.mk 1) false ≫ f.hom).toFun (1 : Fin (1 + 1))).val =
      (g.toFun (1 : Fin (2 + 1))).val)
    (h₂ : (g.toFun (2 : Fin (2 + 1))).val = b.mark.val) :
    FinPointed.smash.map (X := ((mod (.mk 1)).carrier, .mk 1)) (Y := (b.carrier, .mk 1))
      (f.hom, 𝟙 _) = g := by
  refine FinPointed.hom_ext fun i ↦ Fin.ext ?_
  refine (FinPointed.smash_map_id_one_toFun_val f.hom i i rfl).trans ?_
  have hi : ∀ j : Fin (2 + 1), j = 0 ∨ j = 1 ∨ j = 2 := by decide
  obtain h | h | h := hi i
  · obtain rfl : i = 0 := h
    exact (congrArg Fin.val f.hom.map_zero).trans (congrArg Fin.val g.map_zero).symm
  · obtain rfl : i = (1 : Fin (2 + 1)) := h
    have h' : (incl.{u} (.mk 1) false).toFun (1 : Fin (1 + 1)) = (1 : Fin (2 + 1)) :=
      incl_false_toFun _ _
    exact (congrArg (fun j ↦ (f.hom.toFun j).val) h'.symm).trans h₁
  · obtain rfl : i = (2 : Fin (2 + 1)) := h
    exact (congrArg Fin.val f.map_mark).trans h₂.symm

/-- The first inert projection of `⟨2⟩`. -/
lemma smash_linear_map_toNull : FinPointed.smash.map
    (X := ((linear.{u}.obj (.mk 1, .up false)).carrier, .mk 1))
    (Y := ((linear.{u}.obj (.mk 1, .up true)).carrier, .mk 1)) ((linear.map toNull).hom, 𝟙 _) =
      FinPointed.ρ (n := .mk 2) (0 : Fin 2) := by
  refine smash_eq (linear.map toNull) ?_ ?_
  · refine (congrArg (fun k ↦ (FinPointed.Hom.toFun k (1 : Fin (1 + 1))).val)
      (incl_linear_map toNull)).trans ?_
    refine (congrArg (fun k ↦ (FinPointed.Hom.toFun k (1 : Fin (1 + 1))).val)
      (incl_true (.mk 1))).trans (congrArg Fin.val ?_)
    exact (FinPointed.ρ_toFun (n := .mk 2) (0 : Fin 2) (1 : Fin (2 + 1))).symm
  · exact congrArg Fin.val (FinPointed.ρ_toFun (n := .mk 2) (0 : Fin 2) (2 : Fin (2 + 1)))

/-- The second inert projection of `⟨2⟩`. -/
lemma smash_linear_map_toMod : FinPointed.smash.map
    (X := ((linear.{u}.obj (.mk 1, .up false)).carrier, .mk 1))
    (Y := ((linear.{u}.obj (.mk 0, .up false)).carrier, .mk 1)) ((linear.map toMod).hom, 𝟙 _) =
      FinPointed.ρ (n := .mk 2) (1 : Fin 2) := by
  refine smash_eq (linear.map toMod) ?_ ?_
  · refine (congrArg (fun k ↦ (FinPointed.Hom.toFun k (1 : Fin (1 + 1))).val)
      (incl_linear_map toMod)).trans ?_
    refine (congrArg Fin.val (incl_false_toFun (.mk 0) 0)).trans (congrArg Fin.val ?_)
    exact (FinPointed.ρ_toFun (n := .mk 2) (1 : Fin 2) (1 : Fin (2 + 1))).symm
  · exact congrArg Fin.val (FinPointed.ρ_toFun (n := .mk 2) (1 : Fin 2) (2 : Fin (2 + 1)))

/-- The fold map of `⟨2⟩`. -/
lemma smash_linearAdjunction_counit : FinPointed.smash.map
    (X := ((linear.{u}.obj (.mk 1, .up false)).carrier, .mk 1))
    (Y := ((mod (.mk.{u} 0)).carrier, .mk 1))
      ((linearAdjunction.counit.app (mod (.mk 0))).hom, 𝟙 _) = FinPointed.fold (.mk 2) := by
  refine smash_eq (linearAdjunction.counit.app (mod (.mk 0))) ?_ ?_
  · refine (congrArg (fun k ↦ (FinPointed.Hom.toFun k (1 : Fin (1 + 1))).val)
      (incl_linearAdjunction_counit_app (mod (.mk 0)))).trans (congrArg Fin.val ?_)
    exact (FinPointed.fold_toFun (n := .mk 2) (1 : Fin (2 + 1))).symm
  · exact congrArg Fin.val (FinPointed.fold_toFun (n := .mk 2) (2 : Fin (2 + 1)))

end MarkedFinPointed

end TauCeti
