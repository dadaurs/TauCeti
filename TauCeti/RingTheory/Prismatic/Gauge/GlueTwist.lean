/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.GlueShift

/-!
# Twists of algebraic Frobenius gluings

Reindexing preserves the universal properties of both ends. Thus the
derived formula of Bhatt, *Prismatic F-gauges*, Remark 4.3.5 has an
ordinary counterpart on the difference maps themselves.
-/

public noncomputable section

universe u v

namespace TauCeti.Prismatic.Gauge.Diagram

variable {W : Type u} [CommRing W] {p : ℕ} {D : Diagram.{u, v} W p}
  {T U : Type v} [AddCommGroup T] [Module W T] [AddCommGroup U] [Module W U]

/-- The t-end is unchanged by the twist. -/
def TEnd.twist (E : D.TEnd T) (i : ℤ) : (D.twist i).TEnd T where
  ι j := E.ι (i + j)
  step j x := by
    change E.ι (i + j) (D.t _ (D.shiftSucc i j x)) = _
    exact (E.step _ _).trans (D.map_shiftSucc E.ι i j x)
  universal Z _ _ g hg := by
    have h : ∀ j x, D.unshift i g j (D.t j x) = D.unshift i g (j + 1) x := by
      intro j
      obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
      intro x
      rw [← D.map_shiftSucc_symm (D.unshift i g) i k x, D.unshift_apply, D.unshift_apply]
      have he := hg k ((D.shiftSucc i k).symm x)
      change g k (D.t _ (D.shiftSucc i k ((D.shiftSucc i k).symm x))) = _ at he
      rwa [LinearEquiv.apply_symm_apply] at he
    obtain ⟨f, hf, hu⟩ := E.universal Z (D.unshift i g) h
    refine ⟨f, fun j x ↦ ?_, fun f' hf' ↦ hu f' ?_⟩
    · have h' := hf (i + j) x
      rwa [D.unshift_apply] at h'
    · intro j
      obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
      intro x
      rw [D.unshift_apply]
      exact hf' k x

/-- The u-end is unchanged by the twist. -/
def UEnd.twist (E : D.UEnd U) (i : ℤ) : (D.twist i).UEnd U where
  ι j := E.ι (i + j)
  step j x := by
    change E.ι (i + (j + 1)) ((D.shiftSucc i j).symm (D.u _ x)) = _
    exact (D.map_shiftSucc_symm E.ι i j _).trans (E.step _ x)
  universal Z _ _ g hg := by
    have h : ∀ j x, D.unshift i g (j + 1) (D.u j x) = D.unshift i g j x := by
      intro j
      obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
      intro x
      rw [← D.map_shiftSucc_symm (D.unshift i g) i k, D.unshift_apply, D.unshift_apply]
      exact hg k x
    obtain ⟨f, hf, hu⟩ := E.universal Z (D.unshift i g) h
    refine ⟨f, fun j x ↦ ?_, fun f' hf' ↦ hu f' ?_⟩
    · have h' := hf (i + j) x
      rwa [D.unshift_apply] at h'
    · intro j
      obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
      intro x
      rw [D.unshift_apply]
      exact hf' k x

namespace Gluing

variable {σ : W ≃+* W} (G : D.Gluing σ T U)

/-- Breuil–Kisin twist with its original semilinear identification of the two ends. -/
def twist (i : ℤ) : (D.twist i).Gluing σ T U where
  tEnd := G.tEnd.twist i
  uEnd := G.uEnd.twist i
  τ := G.τ

theorem difference_twist (i j : ℤ) (x : D.M (i + j)) :
    (G.twist i).difference j x = G.difference (i + j) x := by
  exact ((G.twist i).difference_apply j x).trans (G.difference_apply (i + j) x).symm

/-- The degree-zero difference for the i-th twist uses the original i-th piece. -/
theorem difference_twist_zero (i : ℤ) (x : D.M i) :
    (G.twist i).difference 0 (LinearEquiv.cast (M := D.M) (R := W) (add_zero i).symm x) =
      G.difference i x := by
  rw [difference_twist]
  have h (j : ℤ) (e : i = j) :
      G.difference j (LinearEquiv.cast (M := D.M) (R := W) e x) = G.difference i x := by
    subst j
    rfl
  exact h _ _

end Gluing

end TauCeti.Prismatic.Gauge.Diagram
