/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Category.Pointed.Marked
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.Basic.Countable.Defs
import Mathlib.Basic.Countable.Basic
import Mathlib.Basic.Countable.Small
import Mathlib.Basic.Finite.Prod

/-!
# Countability of the categories of finite pointed sets

The skeletal categories `TauCeti.FinPointed` and `TauCeti.MarkedFinPointed` have countably many
objects and finitely many maps between two objects. So they are small in every universe.
-/

public section

universe w u

open CategoryTheory

namespace TauCeti

instance : Countable FinPointed.{u} :=
  Function.Injective.countable (f := FinPointed.len) fun m n h ↦ by
    rw [← FinPointed.mk_len m, h, FinPointed.mk_len]

instance (m n : FinPointed.{u}) : Finite (m ⟶ n) :=
  Finite.of_injective (fun f : m ⟶ n ↦ f.toFun) fun _ _ h ↦ FinPointed.hom_ext (congrFun h)

instance : LocallySmall.{w} FinPointed.{u} := ⟨fun _ _ ↦ inferInstance⟩

namespace MarkedFinPointed

instance : Countable MarkedFinPointed.{u} :=
  Function.Injective.countable (f := fun a : MarkedFinPointed.{u} ↦ (a.carrier, a.isNull)) (by
    rintro (⟨⟨m⟩⟩ | ⟨⟨m⟩⟩) (⟨⟨n⟩⟩ | ⟨⟨n⟩⟩) h <;> simp_all [carrier, isNull])

instance (a b : MarkedFinPointed.{u}) : Finite (a ⟶ b) :=
  Finite.of_injective (fun f : a ⟶ b ↦ f.hom) fun _ _ ↦ hom_ext

instance : LocallySmall.{w} MarkedFinPointed.{u} := ⟨fun _ _ ↦ inferInstance⟩

end MarkedFinPointed

end TauCeti
