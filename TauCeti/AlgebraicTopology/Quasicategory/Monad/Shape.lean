/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Order.Monotone.Basic

/-!
# The categories which index monads and their algebras

A monad on a category `C` is a strict monoidal functor from the category of finite ordinals and
monotone maps to the category of endofunctors of `C`, and an algebra over the monad is encoded by
a functor to `C` out of the category of finite ordinals with a top element and monotone maps
preserving the top element, on which the finite ordinals act by ordinal sum. Riehl and Verity,
*Homotopy coherent adjunctions and the formal theory of monads*, §§3-6, use these two categories
in order to define monads on quasicategories and their quasicategories of algebras.

We use models of the two categories for which the ordinal sum is strictly associative. The
objects are the natural numbers. In `SSet.AlgebraShape` the object `a` is the ordinal with `a`
elements and an additional top element, and a morphism `a ⟶ b` is a monotone function
`f : ℕ → ℕ` with `f (a + i) = b + i` for all `i`; so `f` restricts to a monotone map
`{0, …, a} → {0, …, b}` that preserves the top element. In `SSet.MonadShape` the object `a` is the
ordinal `{0, …, a - 1}`, and a morphism is a function as before with `f i < b` for `i < a`.

## Main definitions and results

* `SSet.MonadShape`, `SSet.AlgebraShape`: the two categories, and `SSet.MonadShape.toAlgebraShape`,
  the functor that adds a top element.
* `SSet.MonadShape.sum`, `SSet.AlgebraShape.act`: the ordinal sum of diagrams.
* `SSet.AlgebraShape.exists_act_eq`, `SSet.AlgebraShape.eq_and_eq_of_act_eq`: a diagram indexed by
  a category with a terminal object `l` is in a unique way an ordinal sum of two diagrams with
  given values at `l`. This says that the simplices of the nerves are free, as a monoid and as a
  module.
-/

@[expose] public section

universe v u u'

open CategoryTheory Limits

namespace SSet

/-- The objects of the category that indexes a monad: the finite ordinals. -/
@[ext]
structure MonadShape : Type u where
  /-- The number of elements. -/
  card : ℕ

/-- The objects of the category that indexes an algebra: the finite ordinals with an additional
top element. -/
@[ext]
structure AlgebraShape : Type u where
  /-- The number of elements different from the top element. -/
  card : ℕ

/-- The morphisms of `SSet.AlgebraShape`: monotone maps `{0, …, a} → {0, …, b}` which preserve the
top element, extended to `ℕ` by a translation. -/
@[ext]
structure AlgebraShape.Hom (a b : AlgebraShape.{u}) : Type u where
  /-- The underlying function. -/
  fn : ℕ → ℕ
  monotone : Monotone fn
  fn_add (i : ℕ) : fn (a.card + i) = b.card + i

/-- The morphisms of `SSet.MonadShape`: monotone maps `{0, …, a - 1} → {0, …, b - 1}`, extended to
`ℕ` by a translation. -/
@[ext]
structure MonadShape.Hom (a b : MonadShape.{u}) : Type u where
  /-- The underlying function. -/
  fn : ℕ → ℕ
  monotone : Monotone fn
  fn_add (i : ℕ) : fn (a.card + i) = b.card + i
  fn_lt (i : ℕ) (hi : i < a.card) : fn i < b.card

instance : SmallCategory AlgebraShape.{u} where
  Hom := AlgebraShape.Hom
  id a := ⟨id, monotone_id, fun _ ↦ rfl⟩
  comp f g := ⟨g.fn ∘ f.fn, g.monotone.comp f.monotone, fun i ↦ by simp [f.fn_add, g.fn_add]⟩

instance : SmallCategory MonadShape.{u} where
  Hom := MonadShape.Hom
  id a := ⟨id, monotone_id, fun _ ↦ rfl, fun _ ↦ id⟩
  comp f g := ⟨g.fn ∘ f.fn, g.monotone.comp f.monotone, fun i ↦ by simp [f.fn_add, g.fn_add],
    fun i hi ↦ g.fn_lt _ (f.fn_lt i hi)⟩

namespace AlgebraShape

@[ext]
lemma hom_ext {a b : AlgebraShape.{u}} {f g : a ⟶ b} (h : ∀ i, f.fn i = g.fn i) : f = g :=
  AlgebraShape.Hom.ext (funext h)

@[simp]
lemma id_fn (a : AlgebraShape.{u}) (i : ℕ) : Hom.fn (𝟙 a) i = i := rfl

@[simp]
lemma comp_fn {a b c : AlgebraShape.{u}} (f : a ⟶ b) (g : b ⟶ c) (i : ℕ) :
    (f ≫ g).fn i = g.fn (f.fn i) := rfl

lemma fn_card {a b : AlgebraShape.{u}} (f : a ⟶ b) : f.fn a.card = b.card := by
  simpa using f.fn_add 0

lemma fn_of_le {a b : AlgebraShape.{u}} (f : a ⟶ b) {i : ℕ} (h : a.card ≤ i) :
    f.fn i = b.card + (i - a.card) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [f.fn_add, Nat.add_sub_cancel_left]

lemma fn_le {a b : AlgebraShape.{u}} (f : a ⟶ b) {i : ℕ} (h : i ≤ a.card) :
    f.fn i ≤ b.card := (f.monotone h).trans (fn_card f).le

end AlgebraShape

namespace MonadShape

@[ext]
lemma hom_ext {a b : MonadShape.{u}} {f g : a ⟶ b} (h : ∀ i, f.fn i = g.fn i) : f = g :=
  MonadShape.Hom.ext (funext h)

@[simp]
lemma id_fn (a : MonadShape.{u}) (i : ℕ) : Hom.fn (𝟙 a) i = i := rfl

@[simp]
lemma comp_fn {a b c : MonadShape.{u}} (f : a ⟶ b) (g : b ⟶ c) (i : ℕ) :
    (f ≫ g).fn i = g.fn (f.fn i) := rfl

/-- The functor which adds a top element to a finite ordinal. -/
@[simps]
def toAlgebraShape : MonadShape.{u} ⥤ AlgebraShape.{u} where
  obj a := ⟨a.card⟩
  map f := ⟨f.fn, f.monotone, f.fn_add⟩

lemma fn_card {a b : MonadShape.{u}} (f : a ⟶ b) : f.fn a.card = b.card := by
  simpa using f.fn_add 0

lemma fn_of_le {a b : MonadShape.{u}} (f : a ⟶ b) {i : ℕ} (h : a.card ≤ i) :
    f.fn i = b.card + (i - a.card) :=
  AlgebraShape.fn_of_le (toAlgebraShape.map f) h

/-- The ordinal sum of two functions, the first of which is defined on an ordinal with `a` elements
with values in an ordinal with `b` elements. -/
def sumFn (a b : ℕ) (f g : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < a then f i else b + g (i - a)

lemma sumFn_of_lt {a b : ℕ} {f g : ℕ → ℕ} {i : ℕ} (h : i < a) : sumFn a b f g i = f i :=
  ite_eq_left h

lemma sumFn_of_le {a b : ℕ} {f g : ℕ → ℕ} {i : ℕ} (h : a ≤ i) :
    sumFn a b f g i = b + g (i - a) :=
  ite_eq_right h.not_gt

lemma monotone_sumFn {a b : ℕ} {f g : ℕ → ℕ} (hf : Monotone f) (hg : Monotone g)
    (h : ∀ i < a, f i ≤ b) : Monotone (sumFn a b f g) := by
  intro i j hij
  by_cases hj : j < a
  · rw [sumFn_of_lt hj, sumFn_of_lt (by lia)]
    exact hf hij
  · rw [sumFn_of_le (not_lt.1 hj)]
    by_cases hi : i < a
    · rw [sumFn_of_lt hi]
      exact (h i hi).trans (by lia)
    · rw [sumFn_of_le (not_lt.1 hi)]
      have := hg (show i - a ≤ j - a by lia)
      lia

lemma sumFn_comp {a b c : ℕ} {f f' g g' : ℕ → ℕ} (h : ∀ i < a, f i < b) (i : ℕ) :
    sumFn a c (f' ∘ f) (g' ∘ g) i = sumFn b c f' g' (sumFn a b f g i) := by
  by_cases hi : i < a
  · rw [sumFn_of_lt hi, sumFn_of_lt hi, sumFn_of_lt (h i hi), Function.comp_apply]
  · rw [sumFn_of_le (not_lt.1 hi), sumFn_of_le (not_lt.1 hi), sumFn_of_le (by lia),
      Nat.add_sub_cancel_left, Function.comp_apply]

lemma sumFn_assoc {a a' b b' : ℕ} {f g h : ℕ → ℕ} (i : ℕ) :
    sumFn (a + a') (b + b') (sumFn a b f g) h i = sumFn a b f (sumFn a' b' g h) i := by
  by_cases hi : i < a
  · rw [sumFn_of_lt hi, sumFn_of_lt (by lia), sumFn_of_lt hi]
  · by_cases hi' : i < a + a'
    · rw [sumFn_of_lt hi', sumFn_of_le (not_lt.1 hi), sumFn_of_le (not_lt.1 hi),
        sumFn_of_lt (by lia)]
    · rw [sumFn_of_le (not_lt.1 hi'), sumFn_of_le (not_lt.1 hi), sumFn_of_le (by lia),
        Nat.sub_add_eq, add_assoc]

end MonadShape

section

variable {J : Type u'} [Category.{v} J]

namespace AlgebraShape

private lemma hom_heq {a a' b b' : AlgebraShape.{u}} {f : a ⟶ b} {f' : a' ⟶ b'}
    (ha : a = a') (hb : b = b') (h : ∀ i, f.fn i = f'.fn i) : f ≍ f' := by
  subst ha hb
  exact heq_of_eq (hom_ext h)

/-- Diagrams in `SSet.AlgebraShape` are determined by the cardinalities and the underlying
functions. -/
lemma functor_ext {F G : J ⥤ AlgebraShape.{u}} (h : ∀ j, (F.obj j).card = (G.obj j).card)
    (h' : ∀ ⦃i j : J⦄ (f : i ⟶ j) (x : ℕ), (F.map f).fn x = (G.map f).fn x) : F = G :=
  Functor.hext (fun j ↦ AlgebraShape.ext (h j)) fun _ _ f ↦
    hom_heq (AlgebraShape.ext (h _)) (AlgebraShape.ext (h _)) (h' f)

lemma fn_congr {F G : J ⥤ AlgebraShape.{u}} (h : F = G) {i j : J} (f : i ⟶ j) (x : ℕ) :
    (F.map f).fn x = (G.map f).fn x := by
  rw [h]

/-- The ordinal sum of a diagram in `SSet.MonadShape` and a diagram in `SSet.AlgebraShape`. -/
@[simps]
def act (F : J ⥤ MonadShape.{u}) (G : J ⥤ AlgebraShape.{u}) : J ⥤ AlgebraShape.{u} where
  obj j := ⟨(F.obj j).card + (G.obj j).card⟩
  map {i j} f := ⟨MonadShape.sumFn (F.obj i).card (F.obj j).card (F.map f).fn (G.map f).fn,
    MonadShape.monotone_sumFn (F.map f).monotone (G.map f).monotone
      fun x hx ↦ ((F.map f).fn_lt x hx).le, fun x ↦ by
      rw [MonadShape.sumFn_of_le (by lia), add_assoc, Nat.add_sub_cancel_left, (G.map f).fn_add,
        add_assoc]⟩
  map_id j := by
    ext x
    by_cases hx : x < (F.obj j).card
    · simp [MonadShape.sumFn_of_lt hx]
    · simp only [Functor.map_id, id_fn, MonadShape.sumFn_of_le (not_lt.1 hx)]
      lia
  map_comp {i j k} f g := by
    ext x
    simp only [Functor.map_comp]
    exact MonadShape.sumFn_comp (f' := (F.map g).fn) (g := (G.map f).fn) (g' := (G.map g).fn)
      (F.map f).fn_lt x

end AlgebraShape

namespace MonadShape

/-- Diagrams in `SSet.MonadShape` are determined by the cardinalities and the underlying
functions. -/
lemma functor_ext {F G : J ⥤ MonadShape.{u}} (h : ∀ j, (F.obj j).card = (G.obj j).card)
    (h' : ∀ ⦃i j : J⦄ (f : i ⟶ j) (x : ℕ), (F.map f).fn x = (G.map f).fn x) : F = G := by
  refine Functor.hext (fun j ↦ MonadShape.ext (h j)) fun i j f ↦ ?_
  have key {a a' b b' : MonadShape.{u}} {f : a ⟶ b} {f' : a' ⟶ b'}
      (ha : a = a') (hb : b = b') (h : ∀ i, f.fn i = f'.fn i) : f ≍ f' := by
    subst ha hb
    exact heq_of_eq (hom_ext h)
  exact key (MonadShape.ext (h _)) (MonadShape.ext (h _)) (h' f)

lemma toAlgebraShape_injective {F G : J ⥤ MonadShape.{u}}
    (h : F ⋙ toAlgebraShape = G ⋙ toAlgebraShape) : F = G :=
  functor_ext (fun j ↦ congrArg AlgebraShape.card (Functor.congr_obj h j))
    fun _ _ f ↦ AlgebraShape.fn_congr h f

variable (J) in
/-- The empty diagram, which is the unit for the ordinal sum. -/
@[simps]
def zero : J ⥤ MonadShape.{u} where
  obj _ := ⟨0⟩
  map _ := 𝟙 _

variable (J) in
/-- The constant diagram at the ordinal with one element. -/
@[simps]
def one : J ⥤ MonadShape.{u} where
  obj _ := ⟨1⟩
  map _ := 𝟙 _

/-- The ordinal sum of two diagrams in `SSet.MonadShape`. -/
@[simps]
def sum (F G : J ⥤ MonadShape.{u}) : J ⥤ MonadShape.{u} where
  obj j := ⟨(F.obj j).card + (G.obj j).card⟩
  map {i j} f := ⟨sumFn (F.obj i).card (F.obj j).card (F.map f).fn (G.map f).fn,
    monotone_sumFn (F.map f).monotone (G.map f).monotone
      fun x hx ↦ ((F.map f).fn_lt x hx).le, fun x ↦ by
      rw [sumFn_of_le (by lia), add_assoc, Nat.add_sub_cancel_left, (G.map f).fn_add, add_assoc],
    fun x hx ↦ by
      by_cases hx' : x < (F.obj i).card
      · rw [sumFn_of_lt hx']
        have := (F.map f).fn_lt x hx'
        lia
      · rw [sumFn_of_le (not_lt.1 hx')]
        have := (G.map f).fn_lt (x - (F.obj i).card) (by dsimp at hx; lia)
        lia⟩
  map_id j := by
    ext x
    by_cases hx : x < (F.obj j).card
    · simp [sumFn_of_lt hx]
    · simp only [Functor.map_id, id_fn, sumFn_of_le (not_lt.1 hx)]
      lia
  map_comp {i j k} f g := by
    ext x
    simp only [Functor.map_comp]
    exact sumFn_comp (f' := (F.map g).fn) (g := (G.map f).fn) (g' := (G.map g).fn)
      (F.map f).fn_lt x

lemma sum_comp_toAlgebraShape (F G : J ⥤ MonadShape.{u}) :
    sum F G ⋙ toAlgebraShape = AlgebraShape.act F (G ⋙ toAlgebraShape) := rfl

lemma sum_assoc (F G H : J ⥤ MonadShape.{u}) : sum (sum F G) H = sum F (sum G H) :=
  functor_ext (fun _ ↦ add_assoc _ _ _) fun _ _ _ x ↦ sumFn_assoc x

@[simp]
lemma zero_sum (F : J ⥤ MonadShape.{u}) : sum (zero J) F = F :=
  functor_ext (fun _ ↦ zero_add _) fun i j f x ↦ by simp [sumFn]

@[simp]
lemma sum_zero (F : J ⥤ MonadShape.{u}) : sum F (zero J) = F :=
  functor_ext (fun _ ↦ add_zero _) fun i j f x ↦ by
    by_cases hx : x < (F.obj i).card
    · simp [sumFn_of_lt hx]
    · simp [sumFn_of_le (not_lt.1 hx), fn_of_le _ (not_lt.1 hx)]

/-- A diagram with the value `0` at a terminal object is the empty diagram. -/
lemma eq_zero_of_card_eq_zero {l : J} (hl : IsTerminal l) {F : J ⥤ MonadShape.{u}}
    (h : (F.obj l).card = 0) : F = zero J := by
  have h₀ (j : J) : (F.obj j).card = 0 := by
    by_contra hj
    have := (F.map (hl.from j)).fn_lt 0 (Nat.pos_of_ne_zero hj)
    lia
  refine functor_ext h₀ fun i j f x ↦ ?_
  rw [fn_of_le _ (by rw [h₀]; lia), h₀, h₀]
  simp

end MonadShape

namespace AlgebraShape

open MonadShape

lemma act_act (F F' : J ⥤ MonadShape.{u}) (G : J ⥤ AlgebraShape.{u}) :
    act F (act F' G) = act (sum F F') G :=
  functor_ext (fun _ ↦ (add_assoc _ _ _).symm) fun _ _ _ x ↦ (sumFn_assoc x).symm

@[simp]
lemma zero_act (G : J ⥤ AlgebraShape.{u}) : act (zero J) G = G :=
  functor_ext (fun _ ↦ zero_add _) fun i j f x ↦ by simp [sumFn]

variable (J) in
/-- The constant diagram at the ordinal which consists of a top element only. -/
@[simps]
def zero : J ⥤ AlgebraShape.{u} where
  obj _ := ⟨0⟩
  map _ := 𝟙 _

@[simp]
lemma act_zero (F : J ⥤ MonadShape.{u}) : act F (zero J) = F ⋙ toAlgebraShape := by
  change act F (MonadShape.zero J ⋙ toAlgebraShape) = _
  rw [← sum_comp_toAlgebraShape, sum_zero]

/-! ### Decomposition of diagrams as ordinal sums -/

/-- The number of elements which `f` maps to elements smaller than `k`. -/
noncomputable def cut {a b : AlgebraShape.{u}} (f : a ⟶ b) (k : ℕ) : ℕ :=
  Nat.find (p := fun x ↦ k ≤ f.fn x) ⟨a.card + k, by rw [f.fn_add]; lia⟩

lemma lt_cut_iff {a b : AlgebraShape.{u}} (f : a ⟶ b) (k x : ℕ) : x < cut f k ↔ f.fn x < k := by
  rw [cut, Nat.lt_find_iff]
  refine ⟨fun h ↦ not_le.1 (h x le_rfl), fun h y hy ↦ ?_⟩
  exact not_le.2 ((f.monotone hy).trans_lt h)

lemma cut_le {a b : AlgebraShape.{u}} (f : a ⟶ b) {k : ℕ} (hk : k ≤ b.card) :
    cut f k ≤ a.card := by
  by_contra! h
  rw [lt_cut_iff, fn_card] at h
  lia

lemma eq_cut_of_forall {a b : AlgebraShape.{u}} (f : a ⟶ b) {k c : ℕ}
    (h : ∀ x, x < c ↔ f.fn x < k) : c = cut f k := by
  refine eq_of_forall_lt_iff fun x ↦ ?_
  rw [h, lt_cut_iff]

section

variable (G : J ⥤ AlgebraShape.{u}) {l : J} (hl : IsTerminal l) {k : ℕ}

lemma lt_cut_map_iff {i j : J} (f : i ⟶ j) (x : ℕ) :
    (G.map f).fn x < cut (G.map (hl.from j)) k ↔ x < cut (G.map (hl.from i)) k := by
  rw [lt_cut_iff, lt_cut_iff, ← comp_fn, ← Functor.map_comp, hl.hom_ext (f ≫ _) (hl.from i)]

/-- The part of a diagram over the first `k` elements of the value at a terminal object. -/
@[simps]
noncomputable def lower (k : ℕ) : J ⥤ MonadShape.{u} where
  obj j := ⟨cut (G.map (hl.from j)) k⟩
  map {i j} f := ⟨sumFn (cut (G.map (hl.from i)) k) (cut (G.map (hl.from j)) k) (G.map f).fn id,
    monotone_sumFn (G.map f).monotone monotone_id
      fun x hx ↦ ((lt_cut_map_iff G hl f x).2 hx).le,
    fun x ↦ by rw [sumFn_of_le (by lia)]; simp,
    fun x hx ↦ by rw [sumFn_of_lt hx]; exact (lt_cut_map_iff G hl f x).2 hx⟩
  map_id j := by
    ext x
    by_cases hx : x < cut (G.map (hl.from j)) k
    · simp [sumFn_of_lt hx]
    · simp only [sumFn_of_le (not_lt.1 hx), id, MonadShape.id_fn]
      lia
  map_comp {i j m} f g := by
    ext x
    simp only [Functor.map_comp]
    exact sumFn_comp (f' := (G.map g).fn) (g := id) (g' := id)
      (fun x hx ↦ (lt_cut_map_iff G hl f x).2 hx) x

/-- The part of a diagram over the elements other than the first `k` elements of the value at a
terminal object. -/
@[simps]
noncomputable def upper (hk : k ≤ (G.obj l).card) : J ⥤ AlgebraShape.{u} where
  obj j := ⟨(G.obj j).card - cut (G.map (hl.from j)) k⟩
  map {i j} f := ⟨fun x ↦ (G.map f).fn (cut (G.map (hl.from i)) k + x) - cut (G.map (hl.from j)) k,
    fun x y hxy ↦ Nat.sub_le_sub_right ((G.map f).monotone (by lia)) _, fun x ↦ by
      have h₁ := cut_le (G.map (hl.from i)) hk
      have h₂ := cut_le (G.map (hl.from j)) hk
      rw [← add_assoc, Nat.add_sub_cancel' h₁, (G.map f).fn_add]
      lia⟩
  map_id j := by
    ext x
    simp
  map_comp {i j m} f g := by
    ext x
    have h := (lt_cut_map_iff (k := k) G hl f (cut (G.map (hl.from i)) k + x)).not.2 (by lia)
    simp only [Functor.map_comp, comp_fn]
    rw [Nat.add_sub_cancel' (not_lt.1 h)]

lemma act_lower_upper (hk : k ≤ (G.obj l).card) :
    act (lower G hl k) (upper G hl hk) = G := by
  refine functor_ext (fun j ↦ Nat.add_sub_cancel' (cut_le _ hk)) fun i j f x ↦ ?_
  by_cases hx : x < cut (G.map (hl.from i)) k
  · simp [sumFn_of_lt hx]
  · have h := (lt_cut_map_iff (k := k) G hl f x).not.2 hx
    simp only [act_map_fn, lower_obj_card, upper_map_fn, sumFn_of_le (not_lt.1 hx),
      Nat.add_sub_cancel' (not_lt.1 hx), Nat.add_sub_cancel' (not_lt.1 h)]

lemma lower_obj_card_self : ((lower G hl k).obj l).card = k := by
  refine (eq_cut_of_forall _ fun x ↦ ?_).symm
  rw [hl.hom_ext (hl.from l) (𝟙 l), Functor.map_id, id_fn]

include hl in
/-- Every diagram is an ordinal sum of two diagrams with prescribed values at a terminal
object. -/
lemma exists_act_eq (hk : k ≤ (G.obj l).card) :
    ∃ (F : J ⥤ MonadShape.{u}) (H : J ⥤ AlgebraShape.{u}), act F H = G ∧ (F.obj l).card = k :=
  ⟨lower G hl k, upper G hl hk, act_lower_upper G hl hk, lower_obj_card_self G hl⟩

end

/-- The decomposition of a diagram as an ordinal sum of two diagrams with prescribed values at a
terminal object is unique. -/
lemma eq_and_eq_of_act_eq {l : J} (hl : IsTerminal l) {F F' : J ⥤ MonadShape.{u}}
    {G G' : J ⥤ AlgebraShape.{u}} (h : act F G = act F' G')
    (hF : (F.obj l).card = (F'.obj l).card) : F = F' ∧ G = G' := by
  have key (F : J ⥤ MonadShape.{u}) (G : J ⥤ AlgebraShape.{u}) (j : J) (x : ℕ) :
      x < (F.obj j).card ↔ ((act F G).map (hl.from j)).fn x < (F.obj l).card := by
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rw [act_map_fn, sumFn_of_lt hx]
      exact (F.map _).fn_lt x hx
    · by_contra! hx'
      rw [act_map_fn, sumFn_of_le hx'] at hx
      lia
  have h₁ (j : J) : (F.obj j).card = (F'.obj j).card :=
    eq_of_forall_lt_iff fun x ↦ by rw [key F G, key F' G', h, hF]
  have h₂ (j : J) : (G.obj j).card = (G'.obj j).card := by
    have := congrArg card (Functor.congr_obj h j)
    simp only [act_obj_card, h₁] at this
    lia
  refine ⟨MonadShape.functor_ext h₁ fun i j f x ↦ ?_, functor_ext h₂ fun i j f x ↦ ?_⟩
  · by_cases hx : x < (F.obj i).card
    · have := fn_congr h f x
      rwa [act_map_fn, act_map_fn, sumFn_of_lt hx, sumFn_of_lt (by rwa [← h₁])] at this
    · rw [MonadShape.fn_of_le _ (not_lt.1 hx), MonadShape.fn_of_le _ (by rw [← h₁]; lia), h₁, h₁]
  · have := fn_congr h f ((F.obj i).card + x)
    rw [act_map_fn, act_map_fn, sumFn_of_le (by lia), sumFn_of_le (by rw [← h₁]; lia),
      ← h₁, ← h₁, Nat.add_sub_cancel_left] at this
    exact Nat.add_left_cancel this

end AlgebraShape

namespace MonadShape

open AlgebraShape

/-- Every diagram in `SSet.MonadShape` is an ordinal sum of two diagrams with prescribed values at
a terminal object. -/
lemma exists_sum_eq (G : J ⥤ MonadShape.{u}) {l : J} (hl : IsTerminal l) {k : ℕ}
    (hk : k ≤ (G.obj l).card) :
    ∃ F H : J ⥤ MonadShape.{u}, sum F H = G ∧ (F.obj l).card = k := by
  obtain ⟨F, H, h, hF⟩ := AlgebraShape.exists_act_eq (G ⋙ toAlgebraShape) hl hk
  -- The second summand lies in `MonadShape`.
  have hlt {i j : J} (f : i ⟶ j) (x : ℕ) (hx : x < (H.obj i).card) :
      (H.map f).fn x < (H.obj j).card := by
    have h₁ (j : J) : (F.obj j).card + (H.obj j).card = (G.obj j).card :=
      congrArg AlgebraShape.card (Functor.congr_obj h j)
    have h₂ := fn_congr h f ((F.obj i).card + x)
    rw [act_map_fn, sumFn_of_le (by lia), Nat.add_sub_cancel_left] at h₂
    have h₃ := (G.map f).fn_lt ((F.obj i).card + x) (by rw [← h₁]; lia)
    rw [← h₁] at h₃
    change _ = (G.map f).fn _ at h₂
    lia
  let H' : J ⥤ MonadShape.{u} :=
    { obj j := ⟨(H.obj j).card⟩
      map f := ⟨(H.map f).fn, (H.map f).monotone, (H.map f).fn_add, hlt f⟩
      map_id j := by ext x; simp
      map_comp f g := by ext x; simp }
  exact ⟨F, H', toAlgebraShape_injective h, hF⟩

/-- The decomposition of a diagram in `SSet.MonadShape` as an ordinal sum of two diagrams with
prescribed values at a terminal object is unique. -/
lemma eq_and_eq_of_sum_eq {l : J} (hl : IsTerminal l) {F F' G G' : J ⥤ MonadShape.{u}}
    (h : sum F G = sum F' G') (hF : (F.obj l).card = (F'.obj l).card) : F = F' ∧ G = G' := by
  have := AlgebraShape.eq_and_eq_of_act_eq hl (F := F) (F' := F') (G := G ⋙ toAlgebraShape)
    (G' := G' ⋙ toAlgebraShape) (congrArg (· ⋙ toAlgebraShape) h) hF
  exact ⟨this.1, toAlgebraShape_injective this.2⟩

end MonadShape

end

end SSet
