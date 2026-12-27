/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.LatticeAxis
public import TauCeti.NumberTheory.Padics.AxisDifference
public import Mathlib.RepresentationTheory.Rep.Res
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Integer translations on functions on the p-adic lattice

Right translation makes the continuous functions on the p-adic lattice
a representation of the integer lattice. Pullback by the coordinate
projection identifies the smaller representation with axis invariants.
-/

public noncomputable section

namespace TauCeti.IntegerLattice

open CategoryTheory Multiplicative

variable (p : ℕ) [Fact p.Prime] (d : ℕ) (M : Type) [AddCommGroup M] [TopologicalSpace M]
  [DiscreteTopology M]

local notation "L[" n "]" => Multiplicative (Fin n → ℤ)
local notation "V[" n "]" => Fin n → ℤ_[p]

/-- The integer lattice acting on continuous functions by translation. -/
abbrev translation : Rep ℤ L[d] :=
  Rep.of (X := C(V[d], M))
    { toFun := fun g =>
        { toFun := fun f ↦ ⟨fun x ↦ f (fun i ↦ x i + g.toAdd i), f.continuous.comp
            (continuous_pi fun i ↦ (continuous_apply i).add continuous_const)⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_one' := by
        apply LinearMap.ext
        intro f
        apply ContinuousMap.ext
        intro x
        change f (fun i ↦ x i + (↑((1 : L[d]).toAdd i) : ℤ_[p])) = f x
        simp
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro f
        apply ContinuousMap.ext
        intro x
        change f (fun i ↦ x i + (↑((g * h).toAdd i) : ℤ_[p])) =
          f (fun i ↦ x i + (g.toAdd i : ℤ_[p]) + h.toAdd i)
        simp [add_assoc] }

/-- Pullback by deletion of the first coordinate. -/
def tailMap : Rep.res (dropFirst d) (translation p d M) ⟶ translation p (d + 1) M :=
  Rep.ofHom
    { toLinearMap :=
        { toFun := fun f ↦ ⟨fun x ↦ f (Fin.tail x), f.continuous.comp
            (continuous_pi fun i ↦ continuous_apply i.succ)⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      isIntertwining' := fun _ ↦ rfl }

theorem tailMap_injective : Function.Injective (tailMap p d M).hom := by
  intro f g h
  apply ContinuousMap.ext
  intro y
  let z : V[d + 1] := Fin.cons 0 y
  have e : f (Fin.tail z) = g (Fin.tail z) := DFunLike.congr_fun h z
  simpa [z] using e

theorem translation_axis (f : C(V[d + 1], M)) (x : ℤ_[p]) (y : V[d]) :
    ((translation p (d + 1) M).ρ (axis d (ofAdd 1)) f) (Fin.cons x y) =
      f (Fin.cons (x + 1) y) := by
  apply congrArg f
  funext i
  cases i using Fin.cases <;> simp [axis]

theorem translation_difference_surjective (hp : ∀ m : M, ∃ e : ℕ, p ^ e • m = 0) :
    Function.Surjective ((translation p (d + 1) M).ρ (axis d (ofAdd 1)) - LinearMap.id :
      C(V[d + 1], M) →ₗ[ℤ] C(V[d + 1], M)) := by
  intro f
  obtain ⟨g, hg⟩ := PadicInt.exists_axis_difference hp f
  refine ⟨g, ContinuousMap.ext fun z ↦ ?_⟩
  rw [← Fin.cons_self_tail z]
  exact (congrArg (· - g (Fin.cons (z 0) (Fin.tail z)))
    (translation_axis p d M g (z 0) (Fin.tail z))).trans (hg _ _)

theorem tailMap_range :
    LinearMap.range (tailMap p d M).hom.toLinearMap =
      Representation.invariants ((translation p (d + 1) M).ρ.comp (dropFirst d).ker.subtype) := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    intro s
    have e := Rep.hom_comm_apply (tailMap p d M) s.val g
    have hs : dropFirst d s.val = 1 := s.property
    change (tailMap p d M).hom ((translation p d M).ρ (dropFirst d s.val) g) = _ at e
    rw [hs, map_one, one_apply_eq_self] at e
    exact e.symm
  · intro hf
    have hs : axis d (ofAdd 1) ∈ (dropFirst d).ker := by
      rw [← range_axis]
      exact ⟨_, rfl⟩
    have h : (translation p (d + 1) M).ρ (axis d (ofAdd 1)) f = f := hf ⟨_, hs⟩
    obtain ⟨g, hg⟩ := PadicInt.exists_tail_of_invariant f fun x y ↦
      (translation_axis p d M f x y).symm.trans (DFunLike.congr_fun h _)
    exact ⟨g, ContinuousMap.ext hg⟩

end TauCeti.IntegerLattice
