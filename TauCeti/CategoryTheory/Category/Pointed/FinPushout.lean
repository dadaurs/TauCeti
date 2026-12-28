/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Category.Pointed.Fin
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Basic.Finite.Sum

/-!
# Pushouts of finite pointed sets

The category `Fin_*` of finite pointed sets has pushouts: the pushout of `f : ⟨k⟩ ⟶ ⟨m⟩` and
`g : ⟨k⟩ ⟶ ⟨n⟩` is the quotient of the disjoint union of `⟨m⟩` and `⟨n⟩` which identifies `f i`
with `g i`. Correspondingly `Fin_*ᵒᵖ` has pullbacks. These are the index sets of the pullbacks of
finite tuples of objects.

## References

* J. Lurie, *Higher Algebra*, Notation 2.0.0.2.
-/

public section

universe u

open CategoryTheory Limits

namespace TauCeti.FinPointed

variable {k m n : FinPointed.{u}} (f : k ⟶ m) (g : k ⟶ n)

/-- Every span of finite pointed sets is part of a pushout square. -/
theorem exists_isPushout :
    ∃ (l : FinPointed.{u}) (i : m ⟶ l) (j : n ⟶ l), IsPushout f g i j := by
  let r (a b : Fin (m.len + 1) ⊕ Fin (n.len + 1)) : Prop :=
    ∃ t, a = .inl (f.toFun t) ∧ b = .inr (g.toFun t)
  have h₀ : Quot.mk r (.inl 0) = Quot.mk r (.inr 0) :=
    Quot.sound ⟨0, by rw [f.map_zero], by rw [g.map_zero]⟩
  have : Finite (Pointed.of (Quot.mk r (.inl 0))).X :=
    Finite.of_surjective (Quot.mk r) Quot.mk_surjective
  obtain ⟨l, ⟨e⟩⟩ := Pointed.exists_iso_finPointed (Pointed.of (Quot.mk r (.inl 0)))
  have he : (e.hom.toFun (Quot.mk r (.inl 0))).down = 0 := congrArg ULift.down e.hom.map_point
  have he' (x : Quot r) : e.inv.toFun (e.hom.toFun x) = x :=
    congrFun (congrArg Pointed.Hom.toFun e.hom_inv_id) x
  have he'' (x) : e.hom.toFun (e.inv.toFun x) = x :=
    congrFun (congrArg Pointed.Hom.toFun e.inv_hom_id) x
  let i : m ⟶ FinPointed.mk.{u} l.len := ⟨fun a ↦ (e.hom.toFun (Quot.mk r (.inl a))).down, he⟩
  let j : n ⟶ FinPointed.mk.{u} l.len := ⟨fun a ↦ (e.hom.toFun (Quot.mk r (.inr a))).down,
    (congrArg (fun x ↦ (e.hom.toFun x).down) h₀.symm).trans he⟩
  refine ⟨_, i, j, ⟨⟨?_⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ ⟨fun x ↦ Quot.lift (Sum.elim s.inl.toFun s.inr.toFun) ?_
      (e.inv.toFun ⟨x⟩), ?_⟩) ?_ ?_ ?_⟩⟩⟩
  · ext t : 1
    exact congrArg (fun x ↦ (e.hom.toFun x).down) (Quot.sound ⟨t, rfl, rfl⟩)
  · rintro _ _ ⟨t, rfl, rfl⟩
    exact congrArg (fun h ↦ Hom.toFun h t) s.condition
  · have h : e.inv.toFun ⟨0⟩ = Quot.mk r (.inl 0) := e.inv.map_point
    rw [h]
    exact s.inl.map_zero
  · intro s
    ext a : 1
    exact congrArg (Quot.lift _ _) (he' (Quot.mk r (.inl a)))
  · intro s
    ext a : 1
    exact congrArg (Quot.lift _ _) (he' (Quot.mk r (.inr a)))
  · intro s t h₁ h₂
    ext x : 1
    obtain ⟨y, rfl⟩ : ∃ y, x = (e.hom.toFun y).down :=
      ⟨e.inv.toFun ⟨x⟩, (congrArg ULift.down (he'' ⟨x⟩)).symm⟩
    refine .trans ?_ (congrArg (Quot.lift _ _) (he' y)).symm
    induction y using Quot.ind with | _ y
    obtain a | a := y
    · exact congrArg (fun h ↦ Hom.toFun h a) h₁
    · exact congrArg (fun h ↦ Hom.toFun h a) h₂

instance : HasPushouts FinPointed.{u} :=
  have {k m n : FinPointed.{u}} {f : k ⟶ m} {g : k ⟶ n} : HasColimit (span f g) :=
    let ⟨_, _, _, h⟩ := exists_isPushout f g
    h.hasPushout
  hasPushouts_of_hasColimit_span _

end TauCeti.FinPointed
