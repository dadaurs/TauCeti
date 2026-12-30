/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.StrictModel.HoFunctor
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Nerve
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalHom
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness

/-!
# The homotopy category over a base category

A map `q : X ⟶ N(C)` of simplicial sets induces a functor from the homotopy category of `X` to `C`.
An edge of `X` over a morphism `f` of `C` gives a lift of `f`, and a `q`-coCartesian edge gives a
strongly coCartesian lift. Hence calculations with morphisms over given morphisms of `C` can be done
in an ordinary category over `C`.

## Main definitions

* `SSet.HomotopyCategory.toBase q`: the functor from the homotopy category of `X` to `C`.

## Main results

* `SSet.HomotopyCategory.isHomLift_homMk_iff`: when an edge is a lift of `f`.
* `SSet.Edge.IsCoCartesian.isStronglyCocartesian_homMk`: coCartesian edges are strongly coCartesian
  in the homotopy category.
-/

public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

variable {C : Type u} [Category.{u} C] {X : SSet.{u}} (q : X ⟶ nerve C)

namespace HomotopyCategory

/-- The functor from the homotopy category of `X` to `C` given by a map `X ⟶ N(C)`. -/
@[expose]
noncomputable def toBase : X.HomotopyCategory ⥤ C :=
  Truncated.HomotopyCategory.descOfTruncation ((truncation 2).map q)

lemma toBase_obj_mk (x : X _⦋0⦌) :
    (toBase q).obj (mk x) = nerveEquiv (q.app _ x) := (rfl)

/-- The value of the functor to the base on the class of an edge. -/
lemma toBase_map_homMk {x y : X _⦋0⦌} (e : Edge x y) : (toBase q).map (homMk e) =
    eqToHom (toBase_obj_mk q x) ≫ nerve.homEquiv (e.map q) ≫ eqToHom (toBase_obj_mk q y).symm := by
  refine (Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {q}

/-- The classes of two edges have the same image in the base if and only if the edges do. -/
lemma toBase_map_homMk_eq_iff {x y : X _⦋0⦌} {e e' : Edge x y} :
    (toBase q).map (homMk e) = (toBase q).map (homMk e') ↔ (e.map q).edge = (e'.map q).edge := by
  rw [toBase_map_homMk, toBase_map_homMk, cancel_epi, cancel_mono]
  exact ⟨fun h ↦ congrArg Edge.edge (nerve.homEquiv.injective h),
    fun h ↦ congrArg nerve.homEquiv (Edge.ext h)⟩

/-- The class of an edge is a lift of `f` if the edge lies over the edge of `f`. -/
lemma isHomLift_homMk_iff {x y : X _⦋0⦌} {e : Edge x y} {a b : C} {f : a ⟶ b} :
    (toBase q).IsHomLift f (homMk e) ↔ (e.map q).edge = (nerve.edgeMk f).edge := by
  have key {a b : C} (f : a ⟶ b) (ha : q.app _ x = nerveEquiv.symm a)
      (hb : q.app _ y = nerveEquiv.symm b) :
      (toBase q).IsHomLift f (homMk e) ↔ (e.map q).edge = (nerve.edgeMk f).edge := by
    obtain rfl : nerveEquiv (q.app _ x) = a := by rw [ha, Equiv.apply_symm_apply]
    obtain rfl : nerveEquiv (q.app _ y) = b := by rw [hb, Equiv.apply_symm_apply]
    have h : (toBase q).map (homMk e) = nerve.homEquiv (e.map q) :=
      Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _
    have he : (e.map q).edge = (nerve.edgeMk (nerve.homEquiv (e.map q))).edge :=
      congrArg Edge.edge (nerve.homEquiv.symm_apply_apply (e.map q)).symm
    refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
    · have : (toBase q).IsHomLift (R := (toBase q).obj (mk x)) (S := (toBase q).obj (mk y)) f
        (homMk e) := hf
      have := IsHomLift.eq_of_isHomLift (p := toBase q) (a := mk x) (b := mk y) f (homMk e)
      rw [this, h]
      exact he
    · have : f = nerve.homEquiv (e.map q) := by
        have h' : e.map q = nerve.homEquiv.symm f := Edge.ext hf
        rw [h', Equiv.apply_symm_apply]
      rw [this, ← h]
      exact .map _
  refine ⟨fun h ↦ (key f ?_ ?_).1 h, fun h ↦ (key f ?_ ?_).2 h⟩
  · exact nerveEquiv.injective ((IsHomLift.domain_eq (toBase q) f (homMk e)).trans
      (Equiv.apply_symm_apply _ _).symm)
  · exact nerveEquiv.injective ((IsHomLift.codomain_eq (toBase q) f (homMk e)).trans
      (Equiv.apply_symm_apply _ _).symm)
  · exact (e.map q).src_eq.symm.trans ((congrArg _ h).trans (nerve.edgeMk f).src_eq)
  · exact (e.map q).tgt_eq.symm.trans ((congrArg _ h).trans (nerve.edgeMk f).tgt_eq)

/-- The functor on homotopy categories given by a map `Φ : N(D) ⟶ X` over `F : D ⥤ C` lifts `F`. -/
lemma isHomLift_nerveHoFunctor_map {D : Type u} [Category.{u} D] {Φ : nerve D ⟶ X} {F : D ⥤ C}
    (h : Φ ≫ q = nerveMap F) {x y : D} (f : x ⟶ y) :
    (toBase q).IsHomLift (F.map f) ((nerveHoFunctor Φ).map f) := by
  refine isHomLift_homMk_iff.2 ?_
  exact (congrArg (fun g ↦ g.app (op ⦋1⦌) (nerve.edgeMk f).edge) h).trans (nerveMap_app_mk₁ F f)

end HomotopyCategory

open HomotopyCategory

variable {q}

/-- **CoCartesian edges in the homotopy category.** The class of a coCartesian edge is a strongly
coCartesian morphism over the base category. -/
theorem Edge.IsCoCartesian.isStronglyCocartesian_homMk [X.Quasicategory] {x y : X _⦋0⦌}
    {e : Edge x y} (he : e.IsCoCartesian q) {a b : C} {f : a ⟶ b}
    (hf : (e.map q).edge = (nerve.edgeMk f).edge) :
    (toBase q).IsStronglyCocartesian f (homMk e) := by
  have h₀ : (toBase q).IsHomLift f (homMk e) := isHomLift_homMk_iff.2 hf
  refine ⟨fun {z} g φ hφ ↦ ?_⟩
  induction z with
  | mk z =>
  obtain ⟨k, rfl⟩ := homMk_surjective φ
  have hk := isHomLift_homMk_iff.1 hφ
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
  obtain ⟨m, c, hc⟩ := exists_compStruct_of_exists_lift_horn_zero q t.simplex e k
    (t.d₂.trans hf.symm) (t.d₁.trans hk.symm)
    fun σ₀ hσ₀ hτ ↦ he.exists_lift_horn_zero σ₀ hσ₀ _ hτ
  have hm : (m.map q).edge = (nerve.edgeMk g).edge := by
    refine Eq.trans ?_ t.d₀
    rw [← hc, ← δ_naturality_apply, c.d₀]
    rfl
  refine ⟨homMk m, ⟨isHomLift_homMk_iff.2 hm, homMk_comp_homMk c⟩, fun ψ hψ ↦ ?_⟩
  obtain ⟨m', rfl⟩ := homMk_surjective ψ
  exact he.homMk_eq_of_comp_eq ((isHomLift_homMk_iff.1 hψ.1).trans hm.symm)
    (hψ.2.trans (homMk_comp_homMk c).symm)

end SSet
