/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.SmallModel
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.HomotopySequence
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.SmallModel

/-!
# Small models of the fibres of a Kan fibration

Let `p : E ⟶ B` be a Kan fibration of Kan complexes. If `E` and `B` have the homotopy types of
small Kan complexes then so do the fibres of `p`
(`TauCeti.HasSmallSpaceModel.fiber`). By the long exact sequence of homotopy groups the classes in
`π n F` with a given image in `π n E` form a quotient of a subset of `π (n + 1) B`. Conversely `E`
has a small model if `B` and all fibres of `p` have small models
(`TauCeti.HasSmallSpaceModel.of_fiber`).

## References

* J. Lurie, *Higher Topos Theory*, §5.4.1.
-/

public section

open CategoryTheory Simplicial Opposite HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

universe w u v

namespace TauCeti

open SSet KanComplex

/-- A type mapping to a small type with small fibres is small. -/
private lemma small_of_small_fibers {X : Type u} {Y : Type v} [Small.{w} Y] (f : X → Y)
    (_h : ∀ y, Small.{w} {x | f x = y}) : Small.{w} X :=
  have (y : Y) : Small.{w} {x // f x = y} := _h y
  small_map (Equiv.sigmaFiberEquiv f).symm

/-- The only idempotent of the group `π (n + 1) X x` is the class of the constant simplex. -/
private lemma eq_one_of_mul_self {X : SSet.{u}} [KanComplex X] {x : X _⦋0⦌} {n : ℕ}
    {a : π (n + 1) X x} (ha : a * a = a) : a = π.instOne.one := by
  have h : π.mk (.const : X.PtSimplex (n + 1) x) * π.mk .const = π.mk .const :=
    π.mul_mk_eq_iff.2 ⟨PtSimplex.MulStruct.oneMul _ _⟩
  exact ((mul_eq_left.1 ha).trans (mul_eq_left.1 h).symm).trans π.one_def.symm

/-- The fibres of a Kan fibration between Kan complexes with small models have small models. -/
theorem HasSmallSpaceModel.fiber {E B : SSet.{u}} [KanComplex B] {p : E ⟶ B} [Fibration p]
    (hE : HasSmallSpaceModel.{w} E) (hB : HasSmallSpaceModel.{w} B) (b : B _⦋0⦌) :
    HasSmallSpaceModel.{w} (SSet.fiber p b : SSet.{u}) := by
  have : KanComplex E := isFibrant_of_fibration p
  have hp (z : (SSet.fiber p b : SSet.{u}) _⦋0⦌) : p.app _ z.val = b := by
    simpa only [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply] using
      (mem_fiber_iff p b z.val).1 z.property
  have := hE.small_π₀
  have hπB (n : ℕ) := hB.small_π n b
  refine hasSmallSpaceModel_iff_small_π.2 ⟨?_, fun z n ↦ ?_⟩
  · refine small_of_small_fibers (mapπ₀ (SSet.fiber p b).ι) fun c ↦ ?_
    by_cases hc : ∃ z : (SSet.fiber p b : SSet.{u}) _⦋0⦌, π₀.mk z.val = c
    · obtain ⟨z, rfl⟩ := hc
      -- The components with the image of `z` are in the image of the connecting map at `z`.
      refine small_subset (s := Set.range fun a ↦
        π.zeroEquiv _ _ (HomotopySequence.δ p (hp z) 0 a)) fun x hx ↦ ?_
      obtain ⟨y, rfl⟩ := (π.zeroEquiv _ (fiber.basePoint p (hp z))).surjective x
      obtain ⟨a, rfl⟩ := (HomotopySequence.map_fiber_ι_eq_one_iff y).1
        ((π.zeroEquiv _ _).injective (by
          rw [π.zeroEquiv_map, π.zeroEquiv_one]
          exact hx))
      exact ⟨a, rfl⟩
    · have : IsEmpty {x | mapπ₀ (SSet.fiber p b).ι x = c} := ⟨fun ⟨x, hx⟩ ↦ by
        obtain ⟨z, rfl⟩ := π₀.mk_surjective x
        exact hc ⟨z, hx⟩⟩
      infer_instance
  · obtain ⟨e, he, rfl⟩ : ∃ (e : E _⦋0⦌) (he : p.app _ e = b), z = fiber.basePoint p he :=
      ⟨z.val, hp z, Subtype.ext (fiber.coe_basePoint p (hp z)).symm⟩
    have := hE.small_π n e
    refine small_of_small_fibers
      (π.map (n := n + 1) (SSet.fiber p b).ι (fiber.ι_app_basePoint p he)) fun c ↦ ?_
    by_cases hc : ∃ y, π.map (n := n + 1) (SSet.fiber p b).ι (fiber.ι_app_basePoint p he) y = c
    · obtain ⟨y, rfl⟩ := hc
      -- The classes with the image of `y` are the translates by `y` of the kernel.
      refine small_subset (s := Set.range fun a ↦
        HomotopySequence.δ p he (n + 1) a * y) fun x hx ↦ ?_
      obtain ⟨a, ha⟩ := (HomotopySequence.map_fiber_ι_eq_one_iff (x * y⁻¹)).1 (by
        rw [π.map_mul, show π.map _ _ x = π.map _ _ y from hx, ← π.map_mul, mul_inv_cancel]
        exact eq_one_of_mul_self (by rw [← π.map_mul, _root_.mul_one]))
      exact ⟨a, by simp [ha]⟩
    · have : IsEmpty {x | π.map (n := n + 1) (SSet.fiber p b).ι
          (fiber.ι_app_basePoint p he) x = c} := ⟨fun ⟨x, hx⟩ ↦ hc ⟨x, hx⟩⟩
      infer_instance

/-- The source of a Kan fibration has a small model if the target and all fibres have small
models. -/
theorem HasSmallSpaceModel.of_fiber {E B : SSet.{u}} [KanComplex B] {p : E ⟶ B} [Fibration p]
    (hB : HasSmallSpaceModel.{w} B)
    (hp : ∀ b, HasSmallSpaceModel.{w} (SSet.fiber p b : SSet.{u})) :
    HasSmallSpaceModel.{w} E := by
  have : KanComplex E := isFibrant_of_fibration p
  have := hB.small_π₀
  refine hasSmallSpaceModel_iff_small_π.2 ⟨?_, fun e n ↦ ?_⟩
  · refine small_of_small_fibers (mapπ₀ p) fun c ↦ ?_
    by_cases hc : ∃ e : E _⦋0⦌, mapπ₀ p (π₀.mk e) = c
    · obtain ⟨e, rfl⟩ := hc
      have := (hp (p.app _ e)).small_π₀
      refine small_subset (s := Set.range (mapπ₀ (SSet.fiber p (p.app _ e)).ι)) fun x hx ↦ ?_
      obtain ⟨a, rfl⟩ := (π.zeroEquiv _ e).surjective x
      obtain ⟨y, rfl⟩ := (HomotopySequence.map_eq_one_iff (p := p) (he := rfl) a).1
        ((π.zeroEquiv _ _).injective (by
          rw [π.zeroEquiv_map, π.zeroEquiv_one]
          exact hx))
      exact ⟨π.zeroEquiv _ _ y, (π.zeroEquiv_map _ _ _).symm⟩
    · have : IsEmpty {x | mapπ₀ p x = c} := ⟨fun ⟨x, hx⟩ ↦ by
        obtain ⟨z, rfl⟩ := π₀.mk_surjective x
        exact hc ⟨z, hx⟩⟩
      infer_instance
  · have := hB.small_π n (p.app _ e)
    have := (hp (p.app _ e)).small_π n (fiber.basePoint p rfl)
    refine small_of_small_fibers (π.map (n := n + 1) p (rfl : p.app _ e = _)) fun c ↦ ?_
    by_cases hc : ∃ y, π.map (n := n + 1) p (rfl : p.app _ e = _) y = c
    · obtain ⟨y, rfl⟩ := hc
      refine small_subset (s := Set.range fun a ↦
        π.map (SSet.fiber p (p.app _ e)).ι (fiber.ι_app_basePoint p rfl) a * y) fun x hx ↦ ?_
      obtain ⟨a, ha⟩ := (HomotopySequence.map_eq_one_iff (p := p) (he := rfl) (x * y⁻¹)).1 (by
        rw [π.map_mul, show π.map _ _ x = π.map _ _ y from hx, ← π.map_mul, mul_inv_cancel]
        exact eq_one_of_mul_self (by rw [← π.map_mul, _root_.mul_one]))
      exact ⟨a, by simp [ha]⟩
    · have : IsEmpty {x | π.map (n := n + 1) p (rfl : p.app _ e = _) x = c} :=
        ⟨fun ⟨x, hx⟩ ↦ hc ⟨x, hx⟩⟩
      infer_instance

end TauCeti
