/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Category.Pointed.Fin
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Finite tuples of objects of an ∞-category

For a simplicial set `C`, the simplicial set `SSet.tuple C` lies over the nerve of the opposite
of the category `Fin_*` of finite pointed sets. A vertex over `⟨n⟩` is a tuple `(X₁, …, Xₙ)` of
vertices of `C`. An edge from `(X₁, …, Xₘ)` to `(Y₁, …, Yₙ)` over a pointed map
`α : ⟨n⟩ ⟶ ⟨m⟩` consists of an edge `X_{α(j)} ⟶ Yⱼ` of `C` for every `j` which `α` does not send
to the basepoint. It is the opposite of the simplicial set `(Cᵒᵖ)^⊔` of Lurie. For a geometric
setup `(C, E)`, the correspondences in `tuple C` whose right legs lie over identities and are
componentwise in `E` form the ∞-operad `Corr(C, E)^⊗` of Heyer and Mann.

The construction is a pushforward along a universal family. For a map `b : K ⟶ N(Fin_*ᵒᵖ)`, a
simplex of `SSet.elements b` is a simplex `s` of `K` with a compatible choice of an element
other than the basepoint in the pointed set at every vertex of `s`. A map `K ⟶ tuple C` is the
same as a map `b` together with a map `elements b ⟶ C` (`SSet.tuple.mk`, `SSet.tuple.eval`).

An element other than the basepoint of `⟨n⟩` is recorded as a natural number between `1` and `n`,
so that the choice of elements does not depend on the simplex.

## References

* J. Lurie, *Higher Algebra*, Construction 2.4.3.1.
* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Definition 2.3.2.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial

namespace TauCeti.FinPointed

variable {m n k : FinPointed.{u}}

/-- The action of a pointed map on natural numbers: a number `a ≤ m` stands for an element of
`⟨m⟩`, and the numbers which are out of range are sent to the basepoint `0`. -/
def Hom.act (f : m ⟶ n) (a : ℕ) : ℕ :=
  if h : a < m.len + 1 then (f.toFun ⟨a, h⟩ : ℕ) else 0

lemma Hom.act_of_lt (f : m ⟶ n) {a : ℕ} (h : a < m.len + 1) :
    f.act a = (f.toFun ⟨a, h⟩ : ℕ) := dite_eq_left h

@[simp]
lemma Hom.act_val (f : m ⟶ n) (a : Fin (m.len + 1)) : f.act a = (f.toFun a : ℕ) :=
  f.act_of_lt a.isLt

@[simp]
lemma Hom.act_zero (f : m ⟶ n) : f.act 0 = 0 := by
  rw [f.act_of_lt (Nat.succ_pos _)]
  exact congrArg Fin.val f.map_zero

lemma Hom.act_lt (f : m ⟶ n) (a : ℕ) : f.act a < n.len + 1 := by
  unfold act
  split
  · exact Fin.isLt _
  · exact Nat.succ_pos _

lemma act_comp (f : m ⟶ n) (g : n ⟶ k) (a : ℕ) : (f ≫ g).act a = g.act (f.act a) := by
  by_cases h : a < m.len + 1
  · rw [Hom.act_of_lt _ h, Hom.act_of_lt _ h, Hom.act_val, comp_toFun]
  · have h' (l : FinPointed.{u}) (f : m ⟶ l) : f.act a = 0 := dite_eq_right h
    rw [h', h', Hom.act_zero]

lemma act_id_of_lt {a : ℕ} (h : a < m.len + 1) : Hom.act (𝟙 m) a = a := by
  rw [Hom.act_of_lt _ h, id_toFun]

lemma act_id_ne_zero_iff {a : ℕ} : Hom.act (𝟙 m) a ≠ 0 ↔ a ≠ 0 ∧ a < m.len + 1 := by
  by_cases h : a < m.len + 1
  · simp [act_id_of_lt h, h]
  · simp [Hom.act, h]

end TauCeti.FinPointed

open TauCeti

namespace SSet

/-! ### Elements of a family of finite pointed sets -/

/-- The nerve of the opposite of the category of finite pointed sets. -/
abbrev finPointedOp : SSet.{u} := nerve FinPointed.{u}ᵒᵖ

/-- The map of pointed sets attached to two vertices of a simplex of `finPointedOp`. -/
abbrev finPointedOp.transition {n : SimplexCategoryᵒᵖ} (t : finPointedOp.{u}.obj n)
    {i j : Fin (n.unop.len + 1)} (h : i ≤ j) :
    ((show Fin (n.unop.len + 1) ⥤ FinPointed.{u}ᵒᵖ from t).obj j).unop ⟶
      ((show Fin (n.unop.len + 1) ⥤ FinPointed.{u}ᵒᵖ from t).obj i).unop :=
  ((show Fin (n.unop.len + 1) ⥤ FinPointed.{u}ᵒᵖ from t).map (homOfLE h)).unop

/-- The action of `finPointedOp.transition` on natural numbers. -/
def finPointedOp.act {n : SimplexCategoryᵒᵖ} (t : finPointedOp.{u}.obj n)
    {i j : Fin (n.unop.len + 1)} (h : i ≤ j) (a : ℕ) : ℕ :=
  FinPointed.Hom.act (finPointedOp.transition t h) a

lemma finPointedOp.act_act {n : SimplexCategoryᵒᵖ} (t : finPointedOp.{u}.obj n)
    {i j k : Fin (n.unop.len + 1)} (h : i ≤ j) (h' : j ≤ k) (a : ℕ) :
    act t h (act t h' a) = act t (h.trans h') a := by
  refine (FinPointed.act_comp _ _ a).symm.trans (congrArg (FinPointed.Hom.act · a) ?_)
  exact congrArg Quiver.Hom.unop
    ((show Fin (n.unop.len + 1) ⥤ FinPointed.{u}ᵒᵖ from t).map_comp _ _).symm

@[simp]
lemma finPointedOp.act_zero {n : SimplexCategoryᵒᵖ} (t : finPointedOp.{u}.obj n)
    {i j : Fin (n.unop.len + 1)} (h : i ≤ j) : act t h 0 = 0 :=
  FinPointed.Hom.act_zero _

/-- A compatible choice of elements other than the basepoint in the pointed sets of a simplex. -/
def IsSection {n : SimplexCategoryᵒᵖ} (t : finPointedOp.{u}.obj n)
    (x : Fin (n.unop.len + 1) → ℕ) : Prop :=
  ∀ ⦃i j : Fin (n.unop.len + 1)⦄ (h : i ≤ j),
    finPointedOp.act t h (x j) = x i ∧ x i ≠ 0

lemma IsSection.map {n m : SimplexCategoryᵒᵖ} {t : finPointedOp.{u}.obj n}
    {x : Fin (n.unop.len + 1) → ℕ} (h : IsSection t x) (θ : n ⟶ m) :
    IsSection (finPointedOp.map θ t) (x ∘ θ.unop.toOrderHom) :=
  fun _ _ hij ↦ h (θ.unop.toOrderHom.monotone hij)

variable {K L M : SSet.{u}}

/-- The simplices of `K` with a compatible choice of elements other than the basepoint in the
pointed sets given by `b : K ⟶ finPointedOp`. -/
def elements (b : K ⟶ finPointedOp.{u}) : SSet.{u} where
  obj n := {s : K.obj n × (Fin (n.unop.len + 1) → ℕ) // IsSection (b.app n s.fst) s.snd}
  map θ := ↾fun s ↦ ⟨(K.map θ s.val.fst, s.val.snd ∘ θ.unop.toOrderHom), by
    have h := s.property.map θ
    rwa [← ConcreteCategory.comp_apply, ← b.naturality, ConcreteCategory.comp_apply] at h⟩
  map_id n := by
    ext s
    · exact ConcreteCategory.congr_hom (K.map_id n) s.val.fst
    · rfl
  map_comp θ η := by
    ext s
    · exact ConcreteCategory.congr_hom (K.map_comp θ η) s.val.fst
    · rfl

namespace elements

variable (b : K ⟶ finPointedOp.{u})

/-- The projection to the base of a family. -/
def π : elements b ⟶ K where
  app _ := ↾fun s ↦ s.val.fst

/-- Base change of families of elements. -/
def map (f : L ⟶ K) : elements (f ≫ b) ⟶ elements b where
  app _ := ↾fun s ↦ ⟨(f.app _ s.val.fst, s.val.snd), s.property⟩
  naturality _ _ θ := by
    ext s
    refine Subtype.ext (Prod.ext ?_ rfl)
    exact ConcreteCategory.congr_hom (f.naturality θ) s.val.fst

@[simp]
lemma map_id : map b (𝟙 K) = 𝟙 _ := rfl

lemma map_comp (f : L ⟶ K) (g : M ⟶ L) : map b (g ≫ f) = map (f ≫ b) g ≫ map b f := rfl

end elements

/-! ### Tuples -/

variable (C : SSet.{u})

/-- A family of finite pointed sets over `K` with a map from its elements to `C`. -/
abbrev Family (K C : SSet.{u}) : Type u := Σ b : K ⟶ finPointedOp.{u}, (elements b ⟶ C)

variable {C} in
/-- Restriction of a family along a map. -/
abbrev Family.pull (f : L ⟶ K) (s : Family K C) : Family L C :=
  ⟨f ≫ s.fst, elements.map s.fst f ≫ s.snd⟩

/-- The simplicial set of finite tuples of vertices of `C`, over the nerve of the opposite of
the category of finite pointed sets. -/
def tuple : SSet.{u} where
  obj n := Family (stdSimplex.obj n.unop) C
  map θ := ↾Family.pull (stdSimplex.map θ.unop)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro s
    change s.pull (stdSimplex.map (𝟙 n.unop)) = s
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp θ η := by
    apply ConcreteCategory.hom_ext
    intro s
    change s.pull (stdSimplex.map (η.unop ≫ θ.unop)) = _
    rw [CategoryTheory.Functor.map_comp]
    rfl

namespace tuple

/-- The projection of a tuple to its indexing set. -/
def proj : tuple C ⟶ finPointedOp.{u} where
  app _ := ↾fun s ↦ yonedaEquiv s.fst
  naturality _ _ θ := by
    ext s
    exact yonedaEquiv.symm.injective
      ((Equiv.symm_apply_apply _ _).trans ((stdSimplex.map θ.unop ≫= (yonedaEquiv.symm_apply_apply
        s.fst).symm).trans (yonedaEquiv_symm_map θ.unop _).symm))

variable {C}

/-- The value of a simplex of tuples at a compatible choice of indices. -/
def ev {n : SimplexCategoryᵒᵖ} (s : (tuple C).obj n) (x : Fin (n.unop.len + 1) → ℕ)
    (h : IsSection ((proj C).app n s) x) : C.obj n :=
  s.snd.app n ⟨(stdSimplex.objEquiv.symm (𝟙 _), x), h⟩

lemma ev_congr {n : SimplexCategoryᵒᵖ} {s t : (tuple C).obj n} (hst : s = t)
    {x : Fin (n.unop.len + 1) → ℕ} (h : IsSection ((proj C).app n s) x) :
    ev s x h = ev t x (hst ▸ h) := by
  subst hst
  rfl

lemma ev_map {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (s : (tuple C).obj n)
    (x : Fin (n.unop.len + 1) → ℕ) (h : IsSection ((proj C).app n s) x)
    (h' : IsSection ((proj C).app m ((tuple C).map θ s)) (x ∘ θ.unop.toOrderHom)) :
    ev ((tuple C).map θ s) (x ∘ θ.unop.toOrderHom) h' = C.map θ (ev s x h) := by
  exact ConcreteCategory.congr_hom (s.snd.naturality θ)
    ⟨(stdSimplex.objEquiv.symm (𝟙 _), x), h⟩

/-- The map to `tuple C` given by a family of finite pointed sets and a map from its elements. -/
def mk (b : K ⟶ finPointedOp.{u}) (f : elements b ⟶ C) : K ⟶ tuple C where
  app _ := ↾fun s ↦ Family.pull (yonedaEquiv.symm s) ⟨b, f⟩
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    intro s
    have h : yonedaEquiv.symm (K.map θ s) = stdSimplex.map θ.unop ≫ yonedaEquiv.symm s :=
      yonedaEquiv_symm_map θ.unop s
    change Family.pull (yonedaEquiv.symm (K.map θ s)) ⟨b, f⟩ = _
    rw [h]
    rfl

@[reassoc (attr := simp)]
lemma mk_proj (b : K ⟶ finPointedOp.{u}) (f : elements b ⟶ C) : mk b f ≫ proj C = b := by
  ext n s
  change yonedaEquiv (yonedaEquiv.symm s ≫ b) = _
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- Equal families have the same elements. -/
def mapOfEq {b b' : K ⟶ finPointedOp.{u}} (h : b' = b) : elements b ⟶ elements b' where
  app n := ↾fun s ↦ ⟨s.val, h ▸ s.property⟩

/-- The map from the elements of a family attached to a map to `tuple C`. -/
def eval (g : K ⟶ tuple C) : elements (g ≫ proj C) ⟶ C where
  app n := ↾fun s ↦ ev (g.app n s.val.fst) s.val.snd s.property
  naturality n m θ := by
    ext s
    have h : g.app m (K.map θ s.val.fst) = (tuple C).map θ (g.app n s.val.fst) :=
      ConcreteCategory.congr_hom (g.naturality θ) s.val.fst
    exact (ev_congr h _).trans (ev_map θ _ _ _ _)

@[simp]
lemma ev_mk (b : K ⟶ finPointedOp.{u}) (f : elements b ⟶ C) {n : SimplexCategoryᵒᵖ}
    (s : K.obj n) (x : Fin (n.unop.len + 1) → ℕ)
    (h : IsSection ((proj C).app n ((mk b f).app n s)) x) (h' : IsSection (b.app n s) x) :
    ev ((mk b f).app n s) x h = f.app n ⟨(s, x), h'⟩ := by
  refine congrArg (f.app n) (Subtype.ext (Prod.ext ?_ rfl))
  exact yonedaEquiv.apply_symm_apply s

/-- The value of the map underlying a simplex of tuples is the value of one of its faces or
degeneracies. -/
lemma snd_app_eq_ev {n m : SimplexCategoryᵒᵖ} (s : (tuple C).obj n) (θ : n ⟶ m)
    (x : Fin (m.unop.len + 1) → ℕ)
    (h : IsSection (s.fst.app m (stdSimplex.objEquiv.symm θ.unop)) x)
    (h' : IsSection ((proj C).app m ((tuple C).map θ s)) x) :
    s.snd.app m ⟨(stdSimplex.objEquiv.symm θ.unop, x), h⟩ = ev ((tuple C).map θ s) x h' := by
  refine congrArg (s.snd.app m) (Subtype.ext (Prod.ext ?_ rfl))
  exact stdSimplex.objEquiv.injective (Category.id_comp θ.unop).symm

/-- A simplex of tuples is determined by its projection and by its values on all of its faces and
degeneracies. -/
lemma ext {n : SimplexCategoryᵒᵖ} {s t : (tuple C).obj n}
    (h : (proj C).app n s = (proj C).app n t)
    (h' : ∀ ⦃m : SimplexCategoryᵒᵖ⦄ (θ : n ⟶ m) (x : Fin (m.unop.len + 1) → ℕ)
      (hs : IsSection ((proj C).app m ((tuple C).map θ s)) x)
      (ht : IsSection ((proj C).app m ((tuple C).map θ t)) x),
      ev ((tuple C).map θ s) x hs = ev ((tuple C).map θ t) x ht) : s = t := by
  obtain ⟨b, f⟩ := s
  obtain ⟨b', f'⟩ := t
  obtain rfl : b = b' := yonedaEquiv.injective h
  congr 1
  ext m y
  obtain ⟨⟨a, x⟩, hx⟩ := y
  obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective a
  have hx' : IsSection ((proj C).app m ((tuple C).map θ.op ⟨b, f⟩)) x := by
    convert hx using 2
    exact congrArg (b.app m) (stdSimplex.objEquiv.injective (Category.id_comp θ))
  exact (snd_app_eq_ev ⟨b, f⟩ θ.op x hx hx').trans
    ((h' θ.op x hx' hx').trans (snd_app_eq_ev ⟨b, f'⟩ θ.op x hx hx').symm)

/-- Maps to `tuple C` agree if they have the same projection and the same values. -/
lemma hom_ext {g g' : K ⟶ tuple C} (h : g ≫ proj C = g' ≫ proj C)
    (h' : ∀ ⦃n : SimplexCategoryᵒᵖ⦄ (s : K.obj n) (x : Fin (n.unop.len + 1) → ℕ)
      (hs : IsSection ((proj C).app n (g.app n s)) x)
      (hs' : IsSection ((proj C).app n (g'.app n s)) x),
      ev (g.app n s) x hs = ev (g'.app n s) x hs') : g = g' := by
  ext n s
  refine ext (ConcreteCategory.congr_hom (NatTrans.congr_app h n) s) fun m θ x hs ht ↦ ?_
  have e (k : K ⟶ tuple C) : (tuple C).map θ (k.app n s) = k.app m (K.map θ s) :=
    (ConcreteCategory.congr_hom (k.naturality θ) s).symm
  exact (ev_congr (e g) hs).trans ((h' (K.map θ s) x (e g ▸ hs) (e g' ▸ ht)).trans
    (ev_congr (e g') ht).symm)

@[simp]
lemma mk_eval (g : K ⟶ tuple C) : mk (g ≫ proj C) (eval g) = g :=
  hom_ext (mk_proj _ _) fun _ s x hs hs' ↦ ev_mk _ _ s x hs hs'

/-- The map from the elements of a family attached to a map to `tuple C` over this family. -/
def evalOver (g : K ⟶ tuple C) {b : K ⟶ finPointedOp.{u}} (h : g ≫ proj C = b) :
    elements b ⟶ C :=
  mapOfEq h ≫ eval g

lemma evalOver_app (g : K ⟶ tuple C) {b : K ⟶ finPointedOp.{u}} (h : g ≫ proj C = b)
    {n : SimplexCategoryᵒᵖ} (s : (elements b).obj n)
    (hs : IsSection ((proj C).app n (g.app n s.val.fst)) s.val.snd) :
    (evalOver g h).app n s = ev (g.app n s.val.fst) s.val.snd hs := rfl

@[simp]
lemma evalOver_mk (b : K ⟶ finPointedOp.{u}) (f : elements b ⟶ C) :
    evalOver (mk b f) (mk_proj b f) = f := by
  ext n s
  exact ev_mk b f s.val.fst s.val.snd _ s.property

@[simp]
lemma mk_evalOver (g : K ⟶ tuple C) {b : K ⟶ finPointedOp.{u}} (h : g ≫ proj C = b) :
    mk b (evalOver g h) = g := by
  subst h
  exact mk_eval g

@[reassoc]
lemma map_evalOver (f : L ⟶ K) (g : K ⟶ tuple C) {b : K ⟶ finPointedOp.{u}}
    (h : g ≫ proj C = b) :
    elements.map b f ≫ evalOver g h =
      evalOver (f ≫ g) (b := f ≫ b) (by rw [Category.assoc, h]) := by
  subst h
  rfl

/-- Extending a map to `tuple C` with a prescribed projection amounts to extending the map from
the elements of the family. -/
lemma mk_extension {A : K.Subcomplex} (g : (A : SSet) ⟶ tuple C) (b : K ⟶ finPointedOp.{u})
    (hb : A.ι ≫ b = g ≫ proj C) (f : elements b ⟶ C)
    (hf : ∀ ⦃n : SimplexCategoryᵒᵖ⦄ (s : (A : SSet).obj n) (x : Fin (n.unop.len + 1) → ℕ)
      (h : IsSection (b.app n s.val) x) (h' : IsSection ((proj C).app n (g.app n s)) x),
      f.app n ⟨(s.val, x), h⟩ = ev (g.app n s) x h') :
    A.ι ≫ mk b f = g := by
  refine hom_ext (by rw [Category.assoc, mk_proj, hb]) fun n s x hs hs' ↦ ?_
  have h : IsSection (b.app n s.val) x := by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app hb n) s
    exact this ▸ hs'
  exact (ev_mk b f s.val x hs h).trans (hf s x h hs')

end tuple

end SSet
