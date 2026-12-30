/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.CategoryTheory.Category.Pointed.FinWedge
public import TauCeti.CategoryTheory.Category.Pointed.MarkedDecomposition

/-!
# The two summands of a wedge sum

A pair `(⟨m⟩, ⟨n⟩)` of finite pointed sets has the two quotients `(⟨m⟩, ⟨0⟩)` and `(⟨0⟩, ⟨n⟩)`. We
organize these quotients as the values of a functor `wedgeSquare` on `Fin_* × Fin_* × [1] × [1]` at
the vertices `corner i` of the square. The maps `⟨m⟩ ∨ ⟨n⟩ ⟶ ⟨m⟩` and `⟨m⟩ ∨ ⟨n⟩ ⟶ ⟨n⟩` which they
induce are inert, and every element other than the basepoint survives in exactly one of the
quotients. Hence functors on `Fin_* × Fin_*` satisfying a Segal condition are determined by their
restrictions along the two functors `wedgeLeg i : Fin_* ⥤ Fin_* × Fin_*`.

## Main definitions

* `TauCeti.FinPointed.wedgeSquare`: the functor on `Fin_* × Fin_* × [1] × [1]`.
* `TauCeti.FinPointed.wedgeLeg`: the functors `n ↦ (⟨n⟩, ⟨0⟩)` and `n ↦ (⟨0⟩, ⟨n⟩)`.
* `TauCeti.FinPointed.wedgeSplit`: the two inert maps out of a wedge sum.

## Main results

* `TauCeti.FinPointed.wedgeLeg_comp_wedge`: the wedge sum with `⟨0⟩` is the identity.
* `TauCeti.FinPointed.isInert_wedgeSplit`, `TauCeti.FinPointed.existsUnique_wedgeSplit`.

## References

* J. Lurie, *Higher Algebra*, Propositions 2.4.3.9 and 3.2.4.7.
-/

public section

universe u

open CategoryTheory TauCeti.MarkedFinPointed

namespace TauCeti.FinPointed

/-- The functor `((m, n), (a, b)) ↦ (m, n)` in which the first entry is replaced by `⟨0⟩` if `a` is
`true`, and the second one if `b` is `true`. -/
@[expose, simps]
def wedgeSquare : (FinPointed.{u} × FinPointed.{u}) × (ULift.{u} Bool × ULift.{u} Bool) ⥤
    FinPointed.{u} × FinPointed.{u} where
  obj x := (collapse.obj (x.1.1, x.2.1), collapse.obj (x.1.2, x.2.2))
  map f := (collapse.map (X := (_, _)) (Y := (_, _)) (f.1.1, f.2.1),
    collapse.map (X := (_, _)) (Y := (_, _)) (f.1.2, f.2.2))
  map_id _ := Prod.ext (collapse.map_id _) (collapse.map_id _)
  map_comp f g := Prod.ext
    (collapse.map_comp (X := (_, _)) (Y := (_, _)) (Z := (_, _)) (f.1.1, f.2.1) (g.1.1, g.2.1))
    (collapse.map_comp (X := (_, _)) (Y := (_, _)) (Z := (_, _)) (f.1.2, f.2.2) (g.1.2, g.2.2))

/-- The functors `n ↦ (⟨n⟩, ⟨0⟩)`, for `i = false`, and `n ↦ (⟨0⟩, ⟨n⟩)`, for `i = true`. -/
@[expose]
def wedgeLeg (i : ULift.{u} Bool) : FinPointed.{u} ⥤ FinPointed.{u} × FinPointed.{u} :=
  Functor.prod' (Functor.diag _) ((Functor.const _).obj (corner i)) ⋙ wedgeSquare

/-- The factor of `Fin_* × Fin_*` on which `wedgeLeg i` is the identity. -/
@[expose]
def wedgeProj (i : ULift.{u} Bool) : FinPointed.{u} × FinPointed.{u} ⥤ FinPointed.{u} :=
  bif i.down then CategoryTheory.Prod.snd _ _ else CategoryTheory.Prod.fst _ _

lemma wedgeLeg_comp_wedgeProj (i : ULift.{u} Bool) : wedgeLeg i ⋙ wedgeProj i = 𝟭 _ := by
  obtain ⟨_ | _⟩ := i <;> rfl

/-- The value of `wedgeSquare` at a corner only depends on one factor. -/
lemma sectL_corner_comp_wedgeSquare (i : ULift.{u} Bool) :
    CategoryTheory.Prod.sectL _ (corner i) ⋙ wedgeSquare = wedgeProj i ⋙ wedgeLeg i := by
  obtain ⟨_ | _⟩ := i
  · exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ (Category.id_comp _).symm
  · exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ (Category.id_comp _).symm

private lemma heq_wedgeSquare_map (i : ULift.{u} Bool) {m n : FinPointed.{u}} (f : m ⟶ n)
    {a b : ULift.{u} Bool × ULift.{u} Bool} (g : a ⟶ b) (ha : Nonempty (a ⟶ corner i))
    (hb : Nonempty (b ⟶ corner i)) :
    (wedgeSquare.obj ((wedgeLeg i).obj m, a) = (wedgeLeg i).obj m) ∧
    HEq (wedgeSquare.map (X := ((wedgeLeg i).obj m, a)) (Y := ((wedgeLeg i).obj n, b))
      ((wedgeLeg i).map f, g)) ((wedgeLeg i).map f) := by
  have h₀ : ∀ {k : FinPointed.{u}} (x y : k ⟶ mk 0), x = y :=
    fun x y ↦ hom_ext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨ha⟩ := ha
  obtain ⟨hb⟩ := hb
  have ha₁ := leOfHom ha.1
  have ha₂ := leOfHom ha.2
  have hb₁ := leOfHom hb.1
  have hb₂ := leOfHom hb.2
  obtain ⟨⟨_ | _⟩, ⟨_ | _⟩⟩ := a <;> obtain ⟨⟨_ | _⟩, ⟨_ | _⟩⟩ := b <;> obtain ⟨_ | _⟩ := i <;>
    first
    | exact absurd (ha₁ rfl) Bool.false_ne_true
    | exact absurd (ha₂ rfl) Bool.false_ne_true
    | exact absurd (hb₁ rfl) Bool.false_ne_true
    | exact absurd (hb₂ rfl) Bool.false_ne_true
    | exact absurd (leOfHom g.1 rfl) Bool.false_ne_true
    | exact absurd (leOfHom g.2 rfl) Bool.false_ne_true
    | exact ⟨rfl, heq_of_eq (Prod.ext rfl (h₀ _ _))⟩
    | exact ⟨rfl, heq_of_eq (Prod.ext (h₀ _ _) rfl)⟩

/-- `wedgeSquare` does not change `wedgeLeg i` below the vertex `corner i`. -/
lemma prod'_wedgeLeg_comp_wedgeSquare {J : Type*} [Category* J] (i : ULift.{u} Bool)
    (x : J ⥤ FinPointed.{u}) (c : J ⥤ ULift.{u} Bool × ULift.{u} Bool)
    (hc : ∀ j, Nonempty (c.obj j ⟶ corner i)) :
    (x ⋙ wedgeLeg i).prod' c ⋙ wedgeSquare = x ⋙ wedgeLeg i :=
  CategoryTheory.Functor.hext
    (fun j ↦ (heq_wedgeSquare_map i (𝟙 (x.obj j)) (𝟙 (c.obj j)) (hc j) (hc j)).1)
    fun _ _ f ↦ (heq_wedgeSquare_map i (x.map f) (c.map f) (hc _) (hc _)).2

/-- `wedgeSquare` preserves pairs of inert maps. -/
lemma isInert_wedgeSquare_map {x y : (FinPointed.{u} × FinPointed.{u}) ×
    (ULift.{u} Bool × ULift.{u} Bool)} (f : x ⟶ y) (h₁ : f.1.1.IsInert) (h₂ : f.1.2.IsInert) :
    (wedgeSquare.map f).1.IsInert ∧ (wedgeSquare.map f).2.IsInert :=
  ⟨isInert_collapse_map _ (.inl h₁), isInert_collapse_map _ (.inl h₂)⟩

private lemma val_eqToHom_toFun {m n : FinPointed.{u}} (h : m = n) (i : Fin (m.len + 1)) :
    (Hom.toFun (eqToHom h) i).val = i.val := by
  subst h
  rfl

private lemma val_wedgeInr_zero (n : FinPointed.{u}) (i : Fin (n.len + 1)) :
    ((wedgeInr (.mk 0) n).toFun i).val = i.val := by
  induction i using Fin.cases with
  | zero => exact congrArg Fin.val (Hom.map_zero _)
  | succ i => simp [val_wedgeInr_toFun_succ]

private lemma eq_eqToHom_comp {m m' n n' : FinPointed.{u}} (hm : m' = m) (hn : n = n')
    {f : m ⟶ n} {g : m' ⟶ n'} (h : ∀ i j, i.val = j.val → (g.toFun i).val = (f.toFun j).val) :
    g = eqToHom hm ≫ f ≫ eqToHom hn := by
  refine hom_ext fun i ↦ Fin.ext ((h i _ (val_eqToHom_toFun hm i).symm).trans ?_)
  exact (val_eqToHom_toFun hn _).symm

private lemma wedgeLeg_obj_wedge (i : ULift.{u} Bool) (n : FinPointed.{u}) :
    wedge.obj ((wedgeLeg i).obj n) = n := by
  obtain ⟨_ | _⟩ := i
  · rfl
  · exact congrArg FinPointed.mk (Nat.zero_add n.len)

/-- The wedge sum of `⟨n⟩` and `⟨0⟩` is `⟨n⟩`. -/
lemma wedgeLeg_comp_wedge (i : ULift.{u} Bool) : wedgeLeg i ⋙ wedge = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (wedgeLeg_obj_wedge i) fun m n f ↦
    eq_eqToHom_comp _ _ fun x y hxy ↦ ?_
  obtain ⟨_ | _⟩ := i
  · obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := exists_wedgeInl_or_wedgeInr (m := m) (n := .mk 0) x
    · obtain rfl : a = y := Fin.ext ((val_wedgeInl_toFun _).symm.trans hxy)
      refine (congrArg (fun k ↦ (Hom.toFun k a).val)
        (wedgeInl_wedge_map ((wedgeLeg (.up false)).map f))).trans ?_
      exact val_wedgeInl_toFun (m := n) (n := .mk 0) _
    · obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
      have h₀ : (wedgeInr m (.mk 0)).toFun 0 = 0 := Hom.map_zero _
      rw [h₀] at hxy ⊢
      obtain rfl : y = 0 := Fin.ext hxy.symm
      exact (congrArg Fin.val (Hom.map_zero (wedge.map ((wedgeLeg (.up false)).map f)))).trans
        (congrArg Fin.val f.map_zero).symm
  · obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := exists_wedgeInl_or_wedgeInr (m := .mk 0) (n := m) x
    · obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
      have h₀ : (wedgeInl (.mk 0) m).toFun 0 = 0 := Hom.map_zero _
      rw [h₀] at hxy ⊢
      obtain rfl : y = 0 := Fin.ext hxy.symm
      exact (congrArg Fin.val (Hom.map_zero (wedge.map ((wedgeLeg (.up true)).map f)))).trans
        (congrArg Fin.val f.map_zero).symm
    · obtain rfl : a = y := Fin.ext ((val_wedgeInr_zero _ _).symm.trans hxy)
      refine (congrArg (fun k ↦ (Hom.toFun k a).val)
        (wedgeInr_wedge_map ((wedgeLeg (.up true)).map f))).trans ?_
      exact val_wedgeInr_zero n _

/-- The two projections of a wedge sum to its summands. -/
@[expose]
def wedgeSplit (x : FinPointed.{u} × FinPointed.{u}) (i : ULift.{u} Bool) :
    wedge.obj x ⟶ wedge.obj (wedgeSquare.obj (x, corner i)) :=
  wedge.map (wedgeSquare.map (X := (x, (.up false, .up false))) (Y := (x, corner i))
    (𝟙 x, toCorner i))

lemma isInert_wedgeSplit (x : FinPointed.{u} × FinPointed.{u}) (i : ULift.{u} Bool) :
    (wedgeSplit x i).IsInert :=
  have h := isInert_wedgeSquare_map (x := (x, (.up false, .up false))) (y := (x, corner i))
    (𝟙 x, toCorner i) ((inert_iff _).1 (inert.id_mem _)) ((inert_iff _).1 (inert.id_mem _))
  h.1.wedge_map h.2

/-- Every element of a wedge sum other than the basepoint lies in exactly one of the summands. -/
lemma existsUnique_wedgeSplit (x : FinPointed.{u} × FinPointed.{u})
    (k : Fin (wedge.obj x).len) : ∃! i, (wedgeSplit x i).toFun k.succ ≠ 0 := by
  have hl (i) (a : Fin (x.1.len + 1)) : (wedgeSplit x i).toFun ((wedgeInl x.1 x.2).toFun a) =
      (wedgeInl _ _).toFun ((wedgeSquare.map (X := (x, (.up false, .up false)))
        (Y := (x, corner i)) (𝟙 x, toCorner i)).1.toFun a) :=
    congrArg (fun k ↦ Hom.toFun k a) (wedgeInl_wedge_map (wedgeSquare.map
      (X := (x, (.up false, .up false))) (Y := (x, corner i)) (𝟙 x, toCorner i)))
  have hr (i) (a : Fin (x.2.len + 1)) : (wedgeSplit x i).toFun ((wedgeInr x.1 x.2).toFun a) =
      (wedgeInr _ _).toFun ((wedgeSquare.map (X := (x, (.up false, .up false)))
        (Y := (x, corner i)) (𝟙 x, toCorner i)).2.toFun a) :=
    congrArg (fun k ↦ Hom.toFun k a) (wedgeInr_wedge_map (wedgeSquare.map
      (X := (x, (.up false, .up false))) (Y := (x, corner i)) (𝟙 x, toCorner i)))
  have hk := Fin.succ_ne_zero k
  obtain ⟨a, ha⟩ | ⟨a, ha⟩ := exists_wedgeInl_or_wedgeInr (m := x.1) (n := x.2) k.succ
  · refine ⟨.up false, ?_, ?_⟩
    · intro h
      rw [← ha, hl] at h
      refine hk (ha.symm.trans ?_)
      exact (congrArg _ (wedgeInl_injective _ _ (h.trans (Hom.map_zero _).symm))).trans
        (Hom.map_zero _)
    · rintro ⟨_ | _⟩ h
      · rfl
      · rw [← ha, hl] at h
        exact absurd (Hom.map_zero _) h
  · refine ⟨.up true, ?_, ?_⟩
    · intro h
      rw [← ha, hr] at h
      refine hk (ha.symm.trans ?_)
      exact (congrArg _ (wedgeInr_injective _ _ (h.trans (Hom.map_zero _).symm))).trans
        (Hom.map_zero _)
    · rintro ⟨_ | _⟩ h
      · rw [← ha, hr] at h
        exact absurd (Hom.map_zero _) h
      · rfl

end TauCeti.FinPointed
