/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Category.Pointed.Fin
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.Order.ULift

/-!
# Finite pointed sets with a marked point

An object of `MarkedFinPointed` is a finite pointed set with a marked point, which may be the
basepoint, and a morphism is a pointed map preserving the marked point. Up to isomorphism the
objects are `null n`, the set `⟨n⟩` marked at the basepoint, and `mod n`, the set `⟨n + 1⟩` marked
at its last element. This category parametrizes modules over commutative algebras: a module `M` over
`A` gives the functor with `null n ↦ A^n` and `mod n ↦ A^n × M`, in which the maps from `mod n` to
`mod 0` contain the action of `A` on `M`.

The maps which send only the marked point to the marked point, if this is not the basepoint, contain
no action. They form the category `Fin_* × {false < true}`, with `(n, false)` and `(n, true)`
corresponding to `mod n` and `null n`. The functor `linear` from this category to
`MarkedFinPointed` has a right adjoint `unmark`, which forgets the marked point: it sends `mod n` to
the object `(n + 1, false)`, corresponding to `mod (n + 1)`. The associated comonad describes the
free modules `A ⊗ X`.

## Main definitions

* `TauCeti.MarkedFinPointed`: the category of finite pointed sets with a marked point.
* `TauCeti.MarkedFinPointed.linear`: the functor `Fin_* × {false < true} ⥤ MarkedFinPointed`.
* `TauCeti.MarkedFinPointed.unmark`: the functor forgetting the marked point.
* `TauCeti.MarkedFinPointed.linearAdjunction`: the adjunction `linear ⊣ unmark`.

## References

* J. Lurie, *Higher Algebra*, §§3.3.3 and 3.4.
-/

public section

universe u

open CategoryTheory

namespace TauCeti

/-- A finite pointed set with a marked point: either `⟨n⟩` marked at its basepoint, or `⟨n + 1⟩`
marked at its last element. -/
inductive MarkedFinPointed : Type u
  /-- The set `⟨n⟩` marked at its basepoint. -/
  | null (n : FinPointed.{u}) : MarkedFinPointed
  /-- The set `⟨n + 1⟩` marked at its last element. -/
  | mod (n : FinPointed.{u}) : MarkedFinPointed

namespace MarkedFinPointed

/-- The underlying finite pointed set. -/
@[expose]
def carrier : MarkedFinPointed.{u} → FinPointed.{u}
  | null n => n
  | mod n => .mk (n.len + 1)

/-- The marked point. -/
@[expose]
def mark : ∀ a : MarkedFinPointed.{u}, Fin (a.carrier.len + 1)
  | null _ => 0
  | mod n => Fin.last (n.len + 1)

/-- Whether the marked point is the basepoint. -/
@[expose]
def isNull : MarkedFinPointed.{u} → Bool
  | null _ => true
  | mod _ => false

/-- A morphism of `MarkedFinPointed` is a pointed map preserving the marked point. -/
@[ext]
structure Hom (a b : MarkedFinPointed.{u}) : Type u where
  /-- The underlying pointed map. -/
  hom : a.carrier ⟶ b.carrier
  map_mark : hom.toFun a.mark = b.mark

attribute [simp] Hom.map_mark

instance : SmallCategory MarkedFinPointed.{u} where
  Hom := Hom
  id a := ⟨𝟙 a.carrier, rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, by simp⟩

variable {a b c : MarkedFinPointed.{u}}

@[ext]
lemma hom_ext {f g : a ⟶ b} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
lemma id_hom : Hom.hom (𝟙 a) = 𝟙 a.carrier := rfl

@[simp]
lemma comp_hom (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- The functor forgetting the marked point. -/
@[expose, simps]
def forget : MarkedFinPointed.{u} ⥤ FinPointed.{u} where
  obj a := a.carrier
  map f := f.hom

/-- There are no maps from a set marked at the basepoint to a set marked at another element. -/
lemma isNull_le (f : a ⟶ b) : a.isNull ≤ b.isNull := by
  cases a with
  | mod n => exact Bool.false_le _
  | null n =>
    cases b with
    | null m => exact le_rfl
    | mod m =>
      have h : f.hom.toFun 0 = Fin.last (m.len + 1) := f.map_mark
      rw [f.hom.map_zero] at h
      exact absurd (congrArg Fin.val h) (Nat.succ_ne_zero _).symm

/-- The functor forgetting the marked point and remembering only whether it is the basepoint. -/
@[expose, simps]
def unmark : MarkedFinPointed.{u} ⥤ FinPointed.{u} × ULift.{u} Bool where
  obj a := (a.carrier, .up a.isNull)
  map f := (f.hom, homOfLE (isNull_le f))

/-- The object of `MarkedFinPointed` given by a finite pointed set, to which a marked point is added
if the second entry is `false`. -/
@[expose]
def ofBool (n : FinPointed.{u}) : Bool → MarkedFinPointed.{u}
  | true => null n
  | false => mod n

@[simp]
lemma isNull_ofBool (n : FinPointed.{u}) (t : Bool) : (ofBool n t).isNull = t := by
  cases t <;> rfl

/-- The inclusion of `⟨n⟩` in the underlying set of `ofBool n t`. -/
def incl (n : FinPointed.{u}) : ∀ t : Bool, n ⟶ (ofBool n t).carrier
  | true => 𝟙 n
  | false => ⟨Fin.castSucc, rfl⟩

lemma incl_true (n : FinPointed.{u}) : incl n true = 𝟙 n := (rfl)

lemma incl_false_toFun (n : FinPointed.{u}) (i : Fin (n.len + 1)) :
    (incl n false).toFun i = i.castSucc := (rfl)

/-- An element of `ofBool n t` is an element of `⟨n⟩` or the marked point. -/
lemma exists_incl_or_eq_mark {n : FinPointed.{u}} {t : Bool}
    (x : Fin ((ofBool n t).carrier.len + 1)) :
    (∃ i, (incl n t).toFun i = x) ∨ x = (ofBool n t).mark := by
  cases t with
  | true => exact .inl ⟨x, rfl⟩
  | false =>
    induction x using Fin.lastCases with
    | last => exact .inr rfl
    | cast i => exact .inl ⟨i, rfl⟩

/-- A morphism out of `ofBool n t` is determined by its restriction to `⟨n⟩`. -/
lemma ofBool_hom_ext {n : FinPointed.{u}} {t : Bool} {f g : ofBool n t ⟶ b}
    (h : incl n t ≫ f.hom = incl n t ≫ g.hom) : f = g := by
  ext x
  obtain ⟨i, rfl⟩ | rfl := exists_incl_or_eq_mark x
  · exact congrArg Fin.val (congrArg (fun k ↦ FinPointed.Hom.toFun k i) h)
  · rw [f.map_mark, g.map_mark]

/-- The morphism out of `ofBool n t` with given restriction to `⟨n⟩`. It exists if the target is
marked at its basepoint, or if the source is not. -/
def desc {n : FinPointed.{u}} : ∀ {t : Bool} (_ : t ≤ b.isNull) (_ : n ⟶ b.carrier),
    (ofBool n t ⟶ b)
  | true, h, f => ⟨f, by
      cases b with
      | null m => exact f.map_zero
      | mod m => exact absurd (h rfl) Bool.false_ne_true⟩
  | false, _, f => ⟨⟨Fin.lastCases b.mark f.toFun, by
      exact (Fin.lastCases_castSucc (motive := fun _ ↦ Fin (b.carrier.len + 1))
        (last := b.mark) (cast := f.toFun) 0).trans f.map_zero⟩, Fin.lastCases_last⟩

@[reassoc (attr := simp)]
lemma incl_desc {n : FinPointed.{u}} {t : Bool} (h : t ≤ b.isNull) (f : n ⟶ b.carrier) :
    incl n t ≫ (desc h f).hom = f := by
  cases t with
  | true => rfl
  | false =>
    ext i
    exact congrArg Fin.val
      (Fin.lastCases_castSucc (motive := fun _ ↦ Fin (b.carrier.len + 1)) i)

/-- The morphism `ofBool m s ⟶ ofBool n t` which is `f` on `⟨m⟩`. -/
def ofBoolMap {m n : FinPointed.{u}} {s t : Bool} (f : m ⟶ n) (h : s ≤ t) :
    ofBool m s ⟶ ofBool n t :=
  desc (h.trans_eq (isNull_ofBool n t).symm) (f ≫ incl n t)

@[reassoc (attr := simp)]
lemma incl_ofBoolMap {m n : FinPointed.{u}} {s t : Bool} (f : m ⟶ n) (h : s ≤ t) :
    incl m s ≫ (ofBoolMap f h).hom = f ≫ incl n t :=
  incl_desc _ _

lemma incl_injective (n : FinPointed.{u}) (t : Bool) : Function.Injective (incl n t).toFun := by
  cases t with
  | true => exact fun _ _ h ↦ h
  | false => exact Fin.castSucc_injective _

/-- The inclusion of `⟨n⟩` avoids the marked point, unless this is the basepoint. -/
lemma incl_ne_mark {n : FinPointed.{u}} {t : Bool} (h : (ofBool n t).mark ≠ 0)
    (i : Fin (n.len + 1)) : (incl n t).toFun i ≠ (ofBool n t).mark := by
  cases t with
  | true => exact absurd rfl h
  | false => exact (Fin.castSucc_lt_last i).ne

/-- Adding a marked point preserves inert maps. -/
lemma isInert_ofBoolMap {m n : FinPointed.{u}} {s t : Bool} {f : m ⟶ n} (hf : f.IsInert)
    (h : s ≤ t) : (ofBoolMap f h).hom.IsInert := by
  have hi (i) : (ofBoolMap f h).hom.toFun ((incl m s).toFun i) = (incl n t).toFun (f.toFun i) :=
    congrArg (fun k ↦ FinPointed.Hom.toFun k i) (incl_ofBoolMap f h)
  rw [FinPointed.Hom.isInert_iff]
  intro j hj
  obtain ⟨j, rfl⟩ | rfl := exists_incl_or_eq_mark j
  · have hj' : j ≠ 0 := by
      rintro rfl
      exact hj (incl n t).map_zero
    obtain ⟨i, rfl, huniq⟩ := hf.existsUnique hj'
    refine ⟨(incl m s).toFun i, hi i, fun x hx ↦ ?_⟩
    obtain ⟨i', rfl⟩ | rfl := exists_incl_or_eq_mark x
    · rw [huniq i' (incl_injective _ _ ((hi i').symm.trans hx))]
    · rw [(ofBoolMap f h).map_mark] at hx
      exact absurd hx.symm (incl_ne_mark (hx ▸ hj) _)
  · refine ⟨_, (ofBoolMap f h).map_mark, fun x hx ↦ ?_⟩
    obtain ⟨i', rfl⟩ | rfl := exists_incl_or_eq_mark x
    · exact absurd ((hi i').symm.trans hx) (incl_ne_mark hj _)
    · rfl

/-- The functor adding a marked point if the second entry is `false`. Its image consists of the maps
which send only the marked point to the marked point, if the latter is not the basepoint. -/
@[expose]
def linear : FinPointed.{u} × ULift.{u} Bool ⥤ MarkedFinPointed.{u} where
  obj x := ofBool x.1 x.2.down
  map f := ofBoolMap f.1 (ULift.down_le.2 (leOfHom f.2))
  map_id x := ofBool_hom_ext ((incl_ofBoolMap _ _).trans (Category.id_comp _))
  map_comp {x y z} f g := ofBool_hom_ext (by
    refine (incl_ofBoolMap _ _).trans ?_
    rw [comp_hom, incl_ofBoolMap_assoc, incl_ofBoolMap]
    exact Category.assoc _ _ _)

lemma linear_obj (x : FinPointed.{u} × ULift.{u} Bool) : linear.obj x = ofBool x.1 x.2.down :=
  (rfl)

@[reassoc]
lemma incl_linear_map {x y : FinPointed.{u} × ULift.{u} Bool} (f : x ⟶ y) :
    incl x.1 x.2.down ≫ (linear.map f).hom = f.1 ≫ incl y.1 y.2.down :=
  incl_desc _ _

instance : linear.{u}.Faithful where
  map_injective {x y f g} h := by
    refine Prod.ext (FinPointed.hom_ext fun i ↦ incl_injective y.1 y.2.down ?_)
      (Subsingleton.elim _ _)
    have h' := (incl_linear_map f).symm.trans
      ((congrArg (fun k ↦ incl x.1 x.2.down ≫ Hom.hom k) h).trans (incl_linear_map g))
    exact congrArg (fun k ↦ FinPointed.Hom.toFun k i) h'

lemma linear_obj_injective : Function.Injective linear.{u}.obj := by
  rintro ⟨m, ⟨_ | _⟩⟩ ⟨n, ⟨_ | _⟩⟩ h
  · obtain rfl := mod.inj h
    rfl
  · cases h
  · cases h
  · obtain rfl := null.inj h
    rfl

/-- **The adjunction between adding a marked point and forgetting it.** -/
def linearAdjunction : linear.{u} ⊣ unmark.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv x b :=
        { toFun f := (incl _ _ ≫ f.hom, homOfLE (ULift.down_le.1
            ((isNull_ofBool x.1 x.2.down).symm.trans_le (isNull_le f))))
          invFun g := desc (ULift.down_le.2 (leOfHom g.2)) g.1
          left_inv f := ofBool_hom_ext (incl_desc _ _)
          right_inv g := Prod.ext (incl_desc _ _) (Subsingleton.elim _ _) }
      homEquiv_naturality_left_symm f g := ofBool_hom_ext (by
        exact (incl_desc _ _).trans ((incl_linear_map_assoc f _).trans
          (congrArg (f.1 ≫ ·) (incl_desc _ _))).symm)
      homEquiv_naturality_right f g := Prod.ext (Category.assoc _ _ _).symm
        (Subsingleton.elim _ _) }

/-- On an object marked at the basepoint the unit is the identity, and in general it is the
inclusion of `⟨n⟩`. -/
lemma linearAdjunction_unit_app_fst (x : FinPointed.{u} × ULift.{u} Bool) :
    (linearAdjunction.unit.app x).1 = incl x.1 x.2.down := by
  rw [linearAdjunction, Adjunction.mkOfHomEquiv_unit_app]
  exact Category.comp_id _

/-- The counit is the identity on the underlying set of `b`, and sends the additional marked point
to the marked point. -/
lemma incl_linearAdjunction_counit_app (b : MarkedFinPointed.{u}) :
    incl b.carrier b.isNull ≫ (linearAdjunction.counit.app b).hom = 𝟙 b.carrier := by
  rw [linearAdjunction, Adjunction.mkOfHomEquiv_counit_app]
  exact incl_desc _ _

/-- The inclusion of the sets marked at the basepoint. -/
@[expose, simps]
def nullShape : FinPointed.{u} ⥤ FinPointed.{u} × ULift.{u} Bool where
  obj n := (n, .up true)
  map f := (f, 𝟙 _)

instance : nullShape.{u}.Faithful where
  map_injective h := (Prod.mk.inj h).1

lemma nullShape_obj_injective : Function.Injective nullShape.{u}.obj :=
  fun _ _ h ↦ (Prod.mk.inj h).1

lemma nullShape_comp_linear_comp_unmark :
    nullShape.{u} ⋙ linear ⋙ unmark = nullShape :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ Prod.ext (by
    refine .trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact incl_linear_map (nullShape.map f)) (Subsingleton.elim _ _)

/-- The unit of the adjunction is the identity on sets marked at the basepoint. -/
lemma linearAdjunction_unit_app_nullShape (n : FinPointed.{u}) :
    linearAdjunction.unit.app (nullShape.obj n) =
      eqToHom (Functor.congr_obj nullShape_comp_linear_comp_unmark n).symm :=
  Prod.ext (linearAdjunction_unit_app_fst _) (Subsingleton.elim _ _)

/-- The counit of the adjunction is the identity on sets marked at the basepoint. -/
lemma linearAdjunction_counit_app_nullShape (n : FinPointed.{u}) :
    linearAdjunction.counit.app (linear.obj (nullShape.obj n)) =
      eqToHom (congrArg linear.obj (Functor.congr_obj nullShape_comp_linear_comp_unmark n)) :=
  hom_ext (incl_linearAdjunction_counit_app (null n))

end MarkedFinPointed

end TauCeti
