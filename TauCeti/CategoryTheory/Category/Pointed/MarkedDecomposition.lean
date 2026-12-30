/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Category.Pointed.FinSmash
public import TauCeti.CategoryTheory.Category.Pointed.Marked

/-!
# Decomposition of finite pointed sets with a marked point

The set `⟨n + 1⟩` marked at its last element is the union of `⟨n⟩`, marked at the basepoint, and of
`⟨1⟩`, marked at its last element. In terms of modules, `A^n × M` is the product of `A^n` and `M`.
The two inert maps from `mod n` to `null n` and `mod 0` are the values of a functor
`Fin_* × [1] × [1] ⥤ Fin_* × [1]` on the edges `(0, 0) ⟶ (1, 0)` and `(0, 0) ⟶ (0, 1)` of the
square.

## Main definitions

* `TauCeti.FinPointed.collapse`: the functor `(n, 0) ↦ ⟨n⟩` and `(n, 1) ↦ ⟨0⟩`.
* `TauCeti.MarkedFinPointed.square`: the functor `(n, a, b) ↦ (collapse (n, b), a)`.
* `TauCeti.MarkedFinPointed.split`: the two maps.

## Main results

* `TauCeti.MarkedFinPointed.isInert_linear_map_iff`: a map which only sends the marked point to the
  marked point is inert if and only if it is after removing the marked points.
* `TauCeti.MarkedFinPointed.isInert_split`,
  `TauCeti.MarkedFinPointed.existsUnique_split`: the decomposition, after a smash product
  with a further set.
-/

public section

universe u

open CategoryTheory

namespace TauCeti

namespace FinPointed

variable {m n : FinPointed.{u}}

lemma le_of_hom {b b' : ULift.{u} Bool} (f : b ⟶ b') : b.down ≤ b'.down :=
  (CategoryTheory.leOfHom f : b ≤ b')

/-- The value on objects of `collapse`. -/
@[expose]
def collapseObj (n : FinPointed.{u}) : Bool → FinPointed.{u}
  | false => n
  | true => mk 0

/-- The values on morphisms of `collapse`. -/
@[expose]
def collapseMap (f : m ⟶ n) : ∀ {b b' : Bool}, b ≤ b' → (collapseObj m b ⟶ collapseObj n b')
  | false, false, _ => f
  | _, true, _ => ⟨fun _ ↦ 0, rfl⟩
  | true, false, h => absurd (h rfl) Bool.false_ne_true

/-- The functor `Fin_* × {false < true} ⥤ Fin_*` which is the identity on `Fin_* × {false}` and
constant at `⟨0⟩` on `Fin_* × {true}`. -/
@[expose, simps]
def collapse : FinPointed.{u} × ULift.{u} Bool ⥤ FinPointed.{u} where
  obj x := collapseObj x.1 x.2.down
  map f := collapseMap f.1 (le_of_hom f.2)
  map_id := by
    rintro ⟨n, ⟨b⟩⟩
    cases b
    · rfl
    · exact hom_ext fun i ↦ Subsingleton.elim (α := Fin 1) _ _
  map_comp := by
    rintro ⟨n, ⟨b⟩⟩ ⟨n', ⟨b'⟩⟩ ⟨n'', ⟨b''⟩⟩ ⟨f, h⟩ ⟨g, h'⟩
    have h := le_of_hom h
    have h' := le_of_hom h'
    cases b'' with
    | true => exact hom_ext fun i ↦ Subsingleton.elim (α := Fin 1) _ _
    | false =>
      cases b' with
      | true => exact absurd (h' rfl) Bool.false_ne_true
      | false =>
        cases b with
        | true => exact absurd (h rfl) Bool.false_ne_true
        | false => rfl

lemma isInert_of_len_eq_zero (f : m ⟶ n) (h : n.len = 0) : f.IsInert := by
  rw [Hom.isInert_iff]
  intro j hj
  exact absurd (Fin.ext (by have := j.isLt; simp only [Fin.val_zero]; omega)) hj

/-- The functor `collapse` sends a morphism to an inert map if its first component is inert or if
its target is constant. -/
lemma isInert_collapse_map {x y : FinPointed.{u} × ULift.{u} Bool} (f : x ⟶ y)
    (h : f.1.IsInert ∨ y.2.down = true) : (collapse.map f).IsInert := by
  obtain ⟨n, ⟨b⟩⟩ := x
  obtain ⟨n', ⟨b'⟩⟩ := y
  cases b' with
  | true => exact isInert_of_len_eq_zero _ rfl
  | false =>
    cases b with
    | true => exact absurd (le_of_hom f.2 rfl) Bool.false_ne_true
    | false => exact h.resolve_right Bool.false_ne_true

end FinPointed

namespace MarkedFinPointed

/-- A map which only sends the marked point to the marked point is inert if and only if it is after
removing the marked points. -/
lemma isInert_linear_map_iff {x y : FinPointed.{u} × ULift.{u} Bool} (f : x ⟶ y) :
    (linear.map f).hom.IsInert ↔ f.1.IsInert := by
  refine ⟨fun h ↦ ?_, fun h ↦ isInert_ofBoolMap h _⟩
  have hi (i) : (linear.map f).hom.toFun ((incl x.1 x.2.down).toFun i) =
      (incl y.1 y.2.down).toFun (f.1.toFun i) :=
    congrArg (fun k ↦ FinPointed.Hom.toFun k i) (incl_linear_map f)
  rw [FinPointed.Hom.isInert_iff]
  intro j hj
  have hj' : (incl y.1 y.2.down).toFun j ≠ 0 := fun h' ↦
    hj (incl_injective _ _ (h'.trans (incl y.1 y.2.down).map_zero.symm))
  obtain ⟨i, hi', huniq⟩ := h.existsUnique hj'
  obtain ⟨i, rfl⟩ | rfl := exists_incl_or_eq_mark i
  · refine ⟨i, incl_injective _ _ ((hi i).symm.trans hi'), fun i' hi'' ↦ ?_⟩
    exact incl_injective _ _ (huniq _ ((hi i').trans (congrArg _ hi'')))
  · have h' : (incl y.1 y.2.down).toFun j = (ofBool y.1 y.2.down).mark :=
      hi'.symm.trans (linear.map f).map_mark
    exact absurd h' (incl_ne_mark (h' ▸ hj') j)

/-- The functor `(n, a, b) ↦ (collapse (n, b), a)`. -/
@[expose, simps]
def square : FinPointed.{u} × (ULift.{u} Bool × ULift.{u} Bool) ⥤
    FinPointed.{u} × ULift.{u} Bool where
  obj x := (FinPointed.collapse.obj (x.1, x.2.2), x.2.1)
  map f := (FinPointed.collapse.map (X := (_, _)) (Y := (_, _)) (f.1, f.2.2), f.2.1)
  map_id _ := Prod.ext (FinPointed.collapse.map_id _) rfl
  map_comp f g := Prod.ext (FinPointed.collapse.map_comp (X := (_, _)) (Y := (_, _)) (Z := (_, _))
    (f.1, f.2.2) (g.1, g.2.2)) rfl

/-- The vertices `(1, 0)` and `(0, 1)` of the square. -/
@[expose]
def corner (i : ULift.{u} Bool) : ULift.{u} Bool × ULift.{u} Bool := (i, .up !i.down)

lemma corner_injective : Function.Injective corner.{u} := fun _ _ h ↦ (Prod.mk.inj h).1

/-- The edges from `(0, 0)` to `(1, 0)` and `(0, 1)`. -/
def toCorner (i : ULift.{u} Bool) : ((.up false, .up false) : ULift.{u} Bool × ULift.{u} Bool) ⟶
    corner i :=
  (homOfLE (Bool.false_le i.down), homOfLE (Bool.false_le (!i.down)))

/-- The maps from `mod n ∧ m` to `null n ∧ m` and `mod 0 ∧ m`. -/
def split (n m : FinPointed.{u}) (i : ULift.{u} Bool) :
    FinPointed.smash.obj ((mod n).carrier, m) ⟶
      FinPointed.smash.obj ((linear.obj (square.obj (n, corner i))).carrier, m) :=
  FinPointed.smash.map (X := (_, _)) (Y := (_, _))
    ((linear.map (square.map (X := (n, _)) (Y := (n, corner i)) (𝟙 n, toCorner i))).hom, 𝟙 m)

lemma split_eq (n m : FinPointed.{u}) (i : ULift.{u} Bool) : split n m i =
    FinPointed.smash.map (X := (_, _)) (Y := (_, _))
      ((linear.map (square.map (X := (n, _)) (Y := (n, corner i)) (𝟙 n, toCorner i))).hom, 𝟙 m) :=
  (rfl)

lemma isInert_split (n m : FinPointed.{u}) (i : ULift.{u} Bool) : (split n m i).IsInert :=
  .smash_map ((isInert_linear_map_iff _).2 (FinPointed.isInert_collapse_map (x := (n, _))
    (y := (n, _)) (𝟙 n, _) (.inl ((FinPointed.inert_iff _).1 (FinPointed.inert.id_mem n)))))
    ((FinPointed.inert_iff _).1 (FinPointed.inert.id_mem m))

/-- For `n = 0`, the map from `mod 0 ∧ m` to itself is the identity. -/
lemma isIso_split_zero (m : FinPointed.{u}) : IsIso (split (.mk 0) m (.up false)) := by
  let f : ((.mk 0, .up false) : FinPointed.{u} × ULift.{u} Bool) ⟶ (.mk 0, .up false) :=
    square.map (X := (.mk 0, (.up false, .up false))) (Y := (.mk 0, corner (.up false)))
      (𝟙 _, toCorner (.up false))
  have hf : f = 𝟙 _ :=
    Prod.ext (FinPointed.hom_ext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim _ _)
  have : split (.mk 0) m (.up false) = 𝟙 _ := by
    refine (split_eq _ _ _).trans ?_
    refine Eq.trans ?_ (FinPointed.smash.map_id ((mod (.mk 0)).carrier, m))
    refine congrArg FinPointed.smash.map (Prod.ext ?_ rfl)
    exact congrArg Hom.hom ((congrArg linear.map hf).trans (linear.map_id _))
  exact this ▸ IsIso.id _

/-- Every element of `mod n ∧ m` other than the basepoint is sent to an element other than the
basepoint by exactly one of the two maps. -/
lemma existsUnique_split (n m : FinPointed.{u})
    (x : Fin (FinPointed.smash.obj ((mod n).carrier, m)).len) :
    ∃! i, (split n m i).toFun x.succ ≠ 0 := by
  obtain ⟨y, z, h⟩ := FinPointed.exists_pair_eq (Fin.succ_ne_zero x)
  let g (i : ULift.{u} Bool) := linear.map (square.map (X := (n, _)) (Y := (n, corner i))
    (𝟙 n, toCorner i))
  have h₁ (i) : (split n m i).toFun x.succ ≠ 0 ↔ (g i).hom.toFun y.succ ≠ 0 := by
    have h' : (split n m i).toFun x.succ = FinPointed.pair ((g i).hom.toFun y.succ) z.succ := by
      rw [← h, split_eq]
      exact FinPointed.smash_map_toFun_pair (x := (_, m)) (y := (_, m)) ((g i).hom, 𝟙 m) _ _
    rw [h']
    exact (not_congr FinPointed.pair_eq_zero_iff).trans
      (not_or.trans (and_iff_left (Fin.succ_ne_zero z)))
  simp only [h₁]
  have hy := Fin.succ_ne_zero y
  generalize y.succ = y at hy
  obtain ⟨w, rfl⟩ | rfl := exists_incl_or_eq_mark (n := n) (t := false) y
  · have hw : w ≠ 0 := by
      rintro rfl
      exact hy (incl n false).map_zero
    have hi (i) : (g i).hom.toFun ((incl n false).toFun w) =
        (incl _ i.down).toFun ((FinPointed.collapse.map (X := (n, _)) (Y := (n, _))
          (𝟙 n, (toCorner i).2)).toFun w) :=
      congrArg (fun k ↦ FinPointed.Hom.toFun k w) (incl_linear_map (square.map (X := (n, _))
        (Y := (n, corner i)) (𝟙 n, toCorner i)))
    refine ⟨.up true, ?_, ?_⟩
    · exact fun h ↦ hw (incl_injective n true (((hi _).symm.trans h).trans
        (incl n true).map_zero.symm))
    · rintro ⟨_ | _⟩ h
      · exact absurd ((hi _).trans (incl _ false).map_zero) h
      · rfl
  · refine ⟨.up false, ?_, ?_⟩
    · exact fun h ↦ Nat.succ_ne_zero _ (congrArg Fin.val ((g _).map_mark.symm.trans h))
    · rintro ⟨_ | _⟩ h
      · rfl
      · exact absurd (g _).map_mark h

end MarkedFinPointed

end TauCeti
