/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.Order.Interval.Set.Basic

/-!
# The telescope of a homotopy coherent diagram

A homotopy coherent diagram of simplicial sets indexed by a linear order `J` consists of simplicial
sets `X i` and of associative and unital actions `X i × N(P(i, j)) ⟶ X j`, where `P(i, j)` is the
poset of subsets of `[i, j]` that contain both endpoints. Its *telescope* is the homotopy colimit
given by the quotient of `∐ i, X i × N(P(i))`, where `P(i)` is the poset of subsets of `[i, ∞)` that
contain `i`, by the relations `(x · p, r) ∼ (x, p ∪ r)`.

The telescope is strictly functorial in `J`, and when `J` has a greatest element `k`, then `X k` is
a deformation retract of the telescope. So the telescopes of the simplices of a homotopy coherent
nerve are strict models of their last vertices.

## Main definitions

* `SSet.PathChain i j n`, `SSet.RayChain i n`: chains of paths, and of rays.
* `SSet.CoherentAction J`: homotopy coherent diagrams of simplicial sets.
* `SSet.CoherentAction.telescope`: the telescope, with
  `SSet.CoherentAction.slice` and `SSet.CoherentAction.incl` the maps from the simplicial sets of
  the diagram,
  `SSet.CoherentAction.telescopeMap` the functoriality in the linear order,
  `SSet.CoherentAction.retraction` the retraction to the last object and
  `SSet.CoherentAction.homotopy` the homotopy between the identity and this retraction.

## References

* J. Lurie, *Higher Topos Theory*, §§4.2.4 and A.3.
-/

public section

open CategoryTheory Opposite Simplicial MonoidalCategory

universe w

namespace SSet

variable {J J' : Type w} [LinearOrder J] [LinearOrder J']

/-- A chain of paths from `i` to `j`, that is of subsets of `[i, j]` that contain both endpoints. -/
@[expose]
def PathChain (i j : J) (n : SimplexCategory) : Type w :=
  {p : Fin (n.len + 1) →o Set J // ∀ a, i ∈ p a ∧ j ∈ p a ∧ p a ⊆ Set.Icc i j}

/-- A chain of rays from `i`, that is of subsets of `[i, ∞)` that contain `i`. -/
@[expose]
def RayChain (i : J) (n : SimplexCategory) : Type w :=
  {r : Fin (n.len + 1) →o Set J // ∀ a, i ∈ r a ∧ r a ⊆ Set.Ici i}

namespace PathChain

variable {i j k : J} {n m : SimplexCategory}

lemma ext {p q : PathChain i j n} (h : ∀ a, p.val a = q.val a) : p = q :=
  Subtype.ext (OrderHom.ext _ _ (funext h))

/-- The constant chain at the identity path. -/
@[expose]
def refl (i : J) (n : SimplexCategory) : PathChain i i n :=
  ⟨OrderHom.const _ {i}, fun _ ↦ ⟨rfl, rfl, by simp⟩⟩

/-- The concatenation of chains of paths. -/
@[expose]
def trans (p : PathChain i j n) (q : PathChain j k n) : PathChain i k n :=
  ⟨⟨fun a ↦ p.val a ∪ q.val a, fun _ _ h ↦
    Set.union_subset_union (p.val.monotone h) (q.val.monotone h)⟩, fun a ↦ by
    have hij := ((p.property a).2.2 (p.property a).1).2
    have hjk := ((q.property a).2.2 (q.property a).1).2
    exact ⟨.inl (p.property a).1, .inr (q.property a).2.1, Set.union_subset
      ((p.property a).2.2.trans (Set.Icc_subset_Icc_right hjk))
      ((q.property a).2.2.trans (Set.Icc_subset_Icc_left hij))⟩⟩

/-- The restriction of a chain of paths along a simplicial operator. -/
@[expose]
def restrict (p : PathChain i j n) (f : m ⟶ n) : PathChain i j m :=
  ⟨p.val.comp f.toOrderHom, fun a ↦ p.property (f.toOrderHom a)⟩

/-- The image of a chain of paths under a monotone map. -/
@[expose]
def image (θ : J' →o J) {i j : J'} (p : PathChain i j n) : PathChain (θ i) (θ j) n :=
  ⟨⟨fun a ↦ θ '' p.val a, fun _ _ h ↦ Set.image_mono (p.val.monotone h)⟩, fun a ↦
    ⟨Set.mem_image_of_mem _ (p.property a).1, Set.mem_image_of_mem _ (p.property a).2.1, by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨θ.monotone ((p.property a).2.2 hx).1, θ.monotone ((p.property a).2.2 hx).2⟩⟩⟩

lemma image_refl (θ : J' →o J) (i : J') : image θ (refl i n) = refl (θ i) n :=
  ext fun _ ↦ Set.image_singleton

lemma image_trans (θ : J' →o J) {i j k : J'} (p : PathChain i j n) (q : PathChain j k n) :
    image θ (p.trans q) = (image θ p).trans (image θ q) :=
  ext fun _ ↦ Set.image_union _ _ _

end PathChain

namespace RayChain

variable {i j k : J} {n m : SimplexCategory}

lemma ext {p q : RayChain i n} (h : ∀ a, p.val a = q.val a) : p = q :=
  Subtype.ext (OrderHom.ext _ _ (funext h))

/-- The constant chain at the ray that consists of one element. -/
@[expose]
def refl (i : J) (n : SimplexCategory) : RayChain i n :=
  ⟨OrderHom.const _ {i}, fun _ ↦ ⟨rfl, by simp⟩⟩

/-- The concatenation of a chain of paths and a chain of rays. -/
@[expose]
def cons (p : PathChain i j n) (r : RayChain j n) : RayChain i n :=
  ⟨⟨fun a ↦ p.val a ∪ r.val a, fun _ _ h ↦
    Set.union_subset_union (p.val.monotone h) (r.val.monotone h)⟩, fun a ↦ by
    have hij := ((p.property a).2.2 (p.property a).1).2
    exact ⟨.inl (p.property a).1, Set.union_subset
      ((p.property a).2.2.trans Set.Icc_subset_Ici_self)
      ((r.property a).2.trans (Set.Ici_subset_Ici.2 hij))⟩⟩

lemma cons_trans (p : PathChain i j n) (q : PathChain j k n) (r : RayChain k n) :
    cons (p.trans q) r = cons p (cons q r) :=
  ext fun _ ↦ Set.union_assoc _ _ _

/-- The restriction of a chain of rays along a simplicial operator. -/
@[expose]
def restrict (r : RayChain i n) (f : m ⟶ n) : RayChain i m :=
  ⟨r.val.comp f.toOrderHom, fun a ↦ r.property (f.toOrderHom a)⟩

/-- The image of a chain of rays under a monotone map. -/
@[expose]
def image (θ : J' →o J) {i : J'} (r : RayChain i n) : RayChain (θ i) n :=
  ⟨⟨fun a ↦ θ '' r.val a, fun _ _ h ↦ Set.image_mono (r.val.monotone h)⟩, fun a ↦
    ⟨Set.mem_image_of_mem _ (r.property a).1, by
      rintro _ ⟨x, hx, rfl⟩
      exact θ.monotone ((r.property a).2 hx)⟩⟩

lemma image_cons (θ : J' →o J) {i j : J'} (p : PathChain i j n) (r : RayChain j n) :
    image θ (cons p r) = cons (p.image θ) (image θ r) :=
  ext fun _ ↦ Set.image_union _ _ _

/-- The chain of paths to a greatest element `k` given by a chain of rays. -/
@[expose]
def toPath (hk : IsTop k) (r : RayChain i n) : PathChain i k n :=
  ⟨⟨fun a ↦ r.val a ∪ {k}, fun _ _ h ↦ Set.union_subset_union_left _ (r.val.monotone h)⟩, fun a ↦
    ⟨.inl (r.property a).1, .inr rfl, by
      rintro x (hx | rfl)
      · exact ⟨(r.property a).2 hx, hk x⟩
      · exact ⟨hk i, le_rfl⟩⟩⟩

lemma toPath_cons (hk : IsTop k) (p : PathChain i j n) (r : RayChain j n) :
    toPath hk (cons p r) = p.trans (toPath hk r) :=
  PathChain.ext fun _ ↦ Set.union_assoc _ _ _

lemma toPath_refl (hk : IsTop k) : toPath hk (refl k n) = PathChain.refl k n :=
  PathChain.ext fun _ ↦ Set.union_self _

/-- The chain of rays that adds a greatest element `k` at the positions which a simplex of `Δ[1]`
sends to `1`. -/
@[expose]
def addTop (hk : IsTop k) (r : RayChain i n) (t : Fin (n.len + 1) →o Fin 2) : RayChain i n :=
  ⟨⟨fun a ↦ r.val a ∪ {x | x = k ∧ t a = 1}, fun a b h ↦
      Set.union_subset_union (r.val.monotone h) fun x hx ↦
        ⟨hx.1, le_antisymm (Fin.le_last _) (hx.2 ▸ t.monotone h)⟩⟩, fun a ↦
    ⟨.inl (r.property a).1, by
      rintro x (hx | hx)
      · exact (r.property a).2 hx
      · rw [hx.1]
        exact hk i⟩⟩

lemma addTop_cons (hk : IsTop k) (p : PathChain i j n) (r : RayChain j n)
    (t : Fin (n.len + 1) →o Fin 2) : addTop hk (cons p r) t = cons p (addTop hk r t) :=
  ext fun _ ↦ Set.union_assoc _ _ _

lemma addTop_zero (hk : IsTop k) (r : RayChain i n) (t : Fin (n.len + 1) →o Fin 2)
    (ht : ∀ a, t a = 0) : addTop hk r t = r :=
  ext fun a ↦ by
    change r.val a ∪ {x | x = k ∧ t a = 1} = _
    simp [ht]

lemma addTop_one (hk : IsTop k) (r : RayChain i n) (t : Fin (n.len + 1) →o Fin 2)
    (ht : ∀ a, t a = 1) : addTop hk r t = cons (toPath hk r) (refl k n) :=
  ext fun a ↦ by
    change r.val a ∪ {x | x = k ∧ t a = 1} = (r.val a ∪ {k}) ∪ {k}
    ext
    simp [ht, Set.mem_insert_iff]

end RayChain

variable (J) in
/-- A homotopy coherent diagram of simplicial sets indexed by a linear order. -/
structure CoherentAction where
  /-- The simplicial sets of the diagram. -/
  obj : J → SSet.{w}
  /-- The action of the chains of paths. -/
  act {i j : J} {n : SimplexCategory} (x : (obj i).obj (op n)) (p : PathChain i j n) :
    (obj j).obj (op n)
  map_act {i j : J} {n m : SimplexCategory} (f : m ⟶ n) (x : (obj i).obj (op n))
    (p : PathChain i j n) : (obj j).map f.op (act x p) = act ((obj i).map f.op x) (p.restrict f)
  act_refl {i : J} {n : SimplexCategory} (x : (obj i).obj (op n)) :
    act x (PathChain.refl i n) = x
  act_trans {i j k : J} {n : SimplexCategory} (x : (obj i).obj (op n)) (p : PathChain i j n)
    (q : PathChain j k n) : act x (p.trans q) = act (act x p) q

namespace CoherentAction

variable (A : CoherentAction J)

/-- The simplices of the coproduct of which the telescope is a quotient. -/
@[ext]
structure Pre (n : SimplexCategory) where
  /-- The index. -/
  index : J
  /-- The simplex. -/
  simplex : (A.obj index).obj (op n)
  /-- The chain of rays. -/
  ray : RayChain index n

/-- The relations of the telescope. -/
inductive Rel {n : SimplexCategory} : A.Pre n → A.Pre n → Prop
  | mk {i j : J} (x : (A.obj i).obj (op n)) (p : PathChain i j n) (r : RayChain j n) :
    Rel ⟨j, A.act x p, r⟩ ⟨i, x, RayChain.cons p r⟩

/-- The simplicial operators on the coproduct. -/
@[expose]
def Pre.restrict {A : CoherentAction J} {n m : SimplexCategory} (f : m ⟶ n) (x : A.Pre n) :
    A.Pre m :=
  ⟨x.index, (A.obj x.index).map f.op x.simplex, x.ray.restrict f⟩

lemma Rel.restrict {A : CoherentAction J} {n m : SimplexCategory} (f : m ⟶ n) {x y : A.Pre n}
    (h : A.Rel x y) : A.Rel (x.restrict f) (y.restrict f) := by
  obtain ⟨x, p, r⟩ := h
  have := Rel.mk (A := A) ((A.obj _).map f.op x) (p.restrict f) (r.restrict f)
  rwa [← A.map_act] at this

/-- The telescope of a homotopy coherent diagram. -/
@[expose]
def telescope : SSet.{w} where
  obj n := Quot (A.Rel (n := n.unop))
  map f := ↾Quot.map (Pre.restrict f.unop) fun _ _ ↦ Rel.restrict f.unop
  map_id n := ConcreteCategory.hom_ext _ _ (by
    rintro ⟨x⟩
    exact congrArg (Quot.mk _) (congrArg (fun s ↦ Pre.mk x.index s x.ray)
      ((A.obj _).map_id_apply _ _)))
  map_comp f g := ConcreteCategory.hom_ext _ _ (by
    rintro ⟨x⟩
    exact congrArg (Quot.mk _) (congrArg
      (fun s ↦ Pre.mk x.index s (x.ray.restrict (g.unop ≫ f.unop)))
        ((A.obj _).map_comp_apply f g _)))

/-- The simplex of the telescope given by a simplex and a chain of rays. -/
@[expose]
def simplexMk {n : SimplexCategory} {i : J} (x : (A.obj i).obj (op n)) (r : RayChain i n) :
    A.telescope.obj (op n) :=
  Quot.mk _ ⟨i, x, r⟩

lemma simplexMk_act {n : SimplexCategory} {i j : J} (x : (A.obj i).obj (op n))
    (p : PathChain i j n) (r : RayChain j n) :
    A.simplexMk (A.act x p) r = A.simplexMk x (RayChain.cons p r) :=
  Quot.sound (.mk x p r)

lemma simplexMk_surjective {n : SimplexCategory} (y : A.telescope.obj (op n)) :
    ∃ (i : J) (x : (A.obj i).obj (op n)) (r : RayChain i n), A.simplexMk x r = y := by
  obtain ⟨⟨i, x, r⟩, rfl⟩ := Quot.exists_rep y
  exact ⟨i, x, r, rfl⟩

/-- Maps out of the telescope are determined by their values on the simplices given by simplices
and rays. -/
lemma telescope_hom_ext {Y : SSet.{w}} {g g' : A.telescope ⟶ Y}
    (h : ∀ {n : SimplexCategory} {i : J} (x : (A.obj i).obj (op n)) (r : RayChain i n),
      g.app _ (A.simplexMk x r) = g'.app _ (A.simplexMk x r)) : g = g' :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ (Quot.ind fun x ↦ h x.simplex x.ray))

/-- Maps out of the telescope. -/
@[expose]
def desc {Y : SSet.{w}}
    (g : ∀ {n : SimplexCategory} {i : J}, (A.obj i).obj (op n) → RayChain i n → Y.obj (op n))
    (hg : ∀ {n m : SimplexCategory} (f : m ⟶ n) {i : J} (x : (A.obj i).obj (op n))
      (r : RayChain i n), Y.map f.op (g x r) = g ((A.obj i).map f.op x) (r.restrict f))
    (hg' : ∀ {n : SimplexCategory} {i j : J} (x : (A.obj i).obj (op n)) (p : PathChain i j n)
      (r : RayChain j n), g (A.act x p) r = g x (RayChain.cons p r)) : A.telescope ⟶ Y where
  app n := ↾Quot.lift (fun x : A.Pre n.unop ↦ g x.simplex x.ray) (by
    rintro _ _ ⟨x, p, r⟩
    exact hg' x p r)
  naturality _ _ f := ConcreteCategory.hom_ext _ _
    (Quot.ind fun x ↦ (hg f.unop x.simplex x.ray).symm)

/-- The map from a simplicial set of the diagram to the telescope given by a ray. -/
@[expose]
def slice {i : J} (r : RayChain i ⦋0⦌) : A.obj i ⟶ A.telescope where
  app n := ↾fun x ↦ A.simplexMk x (r.restrict (SimplexCategory.const n.unop ⦋0⦌ 0))
  naturality _ _ _ := rfl

lemma slice_app_apply {i : J} (r : RayChain i ⦋0⦌) {n : SimplexCategory}
    (x : (A.obj i).obj (op n)) :
    (A.slice r).app _ x = A.simplexMk x (r.restrict (SimplexCategory.const n ⦋0⦌ 0)) := (rfl)

/-- The inclusion of a simplicial set of the diagram into the telescope. -/
@[expose]
def incl (k : J) : A.obj k ⟶ A.telescope :=
  A.slice (.refl k _)

section top

variable {k : J} (hk : IsTop k)

/-- The retraction of the telescope to the last object of the diagram. -/
@[expose]
def retraction : A.telescope ⟶ A.obj k :=
  A.desc (fun x r ↦ A.act x (r.toPath hk)) (fun f _ x r ↦ A.map_act f x (r.toPath hk))
    fun x p r ↦ by rw [RayChain.toPath_cons, A.act_trans]

lemma retraction_app_simplexMk {n : SimplexCategory} {i : J} (x : (A.obj i).obj (op n))
    (r : RayChain i n) : (A.retraction hk).app _ (A.simplexMk x r) = A.act x (r.toPath hk) := (rfl)

@[reassoc (attr := simp)]
lemma incl_retraction : A.incl k ≫ A.retraction hk = 𝟙 _ :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    (congrArg (A.act x) (RayChain.toPath_refl hk)).trans (A.act_refl x))

/-- The homotopy between the identity of the telescope and its retraction to the last object. -/
@[expose]
def homotopy : A.telescope ⊗ Δ[1] ⟶ A.telescope where
  app n := ↾fun y ↦ Quot.map (fun x : A.Pre n.unop ↦
      Pre.mk x.index x.simplex (x.ray.addTop hk (stdSimplex.objEquiv y.2).toOrderHom)) (by
    rintro _ _ ⟨x, p, r⟩
    dsimp only
    rw [RayChain.addTop_cons]
    exact .mk x p _) y.1
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun ⟨y, t⟩ ↦ by
    induction y using Quot.ind
    rfl

lemma homotopy_app_simplexMk {n : SimplexCategory} {i : J} (x : (A.obj i).obj (op n))
    (r : RayChain i n) (t : (Δ[1] : SSet.{w}).obj (op n)) :
    (A.homotopy hk).app _ (A.simplexMk x r, t) =
      A.simplexMk x (r.addTop hk (stdSimplex.objEquiv t).toOrderHom) := (rfl)

@[reassoc]
lemma ι₀_homotopy : ι₀ ≫ A.homotopy hk = 𝟙 _ :=
  A.telescope_hom_ext fun x r ↦ congrArg (A.simplexMk x) (RayChain.addTop_zero hk r _ fun _ ↦ rfl)

@[reassoc]
lemma ι₁_homotopy : ι₁ ≫ A.homotopy hk = A.retraction hk ≫ A.incl k :=
  A.telescope_hom_ext fun x r ↦
    (congrArg (A.simplexMk x) (RayChain.addTop_one hk r _ fun _ ↦ rfl)).trans
      (A.simplexMk_act x _ _).symm

end top

/-- The restriction of a homotopy coherent diagram along a monotone map. -/
@[expose, simps]
def comap (θ : J' →o J) : CoherentAction J' where
  obj i := A.obj (θ i)
  act x p := A.act x (p.image θ)
  map_act f x p := A.map_act f x (p.image θ)
  act_refl x := (congrArg (A.act x) (PathChain.image_refl θ _)).trans (A.act_refl x)
  act_trans x p q := (congrArg (A.act x) (PathChain.image_trans θ p q)).trans (A.act_trans x _ _)

/-- The functoriality of the telescope in the linear order. -/
@[expose]
def telescopeMap (θ : J' →o J) : (A.comap θ).telescope ⟶ A.telescope :=
  (A.comap θ).desc (fun x r ↦ A.simplexMk x (r.image θ)) (fun _ _ _ _ ↦ rfl) fun x p r ↦ by
    rw [RayChain.image_cons]
    exact A.simplexMk_act x _ _

lemma telescopeMap_app_simplexMk (θ : J' →o J) {n : SimplexCategory} {i : J'}
    (x : (A.obj (θ i)).obj (op n)) (r : RayChain i n) :
    (A.telescopeMap θ).app _ ((A.comap θ).simplexMk x r) = A.simplexMk x (r.image θ) := (rfl)

@[reassoc]
lemma slice_telescopeMap (θ : J' →o J) {i : J'} (r : RayChain i ⦋0⦌) :
    (A.comap θ).slice r ≫ A.telescopeMap θ = A.slice (r.image θ) := rfl

@[reassoc]
lemma incl_telescopeMap (θ : J' →o J) (k : J') :
    (A.comap θ).incl k ≫ A.telescopeMap θ = A.incl (θ k) :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    congrArg (A.simplexMk x) (RayChain.ext fun _ ↦ Set.image_singleton))

end CoherentAction

end SSet
