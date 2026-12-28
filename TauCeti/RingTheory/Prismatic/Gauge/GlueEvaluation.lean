/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.GlueHom
public import TauCeti.RingTheory.Prismatic.Gauge.GlueRankOne

/-!
# Mapping out of a Breuil–Kisin line

An algebraic gauge map out of a shifted line is determined by one value.
For the Breuil–Kisin gluing, the descent condition on this map is exactly
the equalizer equation on that value.
-/

public section

universe u

namespace TauCeti.Prismatic.Gauge.line

variable {W : Type u} [CommRing W] {p : ℕ} {s : ℤ} {D : Diagram.{u, u} W p}

/-- A map from the line is determined by its value at the generator. -/
theorem hom_ext {f g : Diagram.Hom (line W p s) D}
    (h : f.map s 1 = g.map s 1) : f = g := by
  apply Diagram.Hom.ext
  funext i
  apply LinearMap.ext
  change ∀ x : W, f.map i x = g.map i x
  induction i using Int.inductionOn' _ s with
  | zero =>
    intro x
    have he := congrArg (fun y ↦ x • y) h
    change x • f.map s 1 = x • g.map s 1 at he
    rwa [← map_smul, ← map_smul, smul_eq_mul, mul_one] at he
  | succ i hi ih =>
    intro x
    have hf := f.up i x
    have hg := g.up i x
    rw [u_apply, ite_eq_right (not_lt.mpr hi)] at hf hg
    rw [hf, hg, ih]
  | pred i hi ih =>
    intro x
    have hf := f.down (i - 1) x
    have hg := g.down (i - 1) x
    have he : f.map (i - 1 + 1) x = g.map (i - 1 + 1) x := by
      rw [sub_add_cancel]
      exact ih x
    rw [t_apply, ite_eq_left (by omega)] at hf hg
    rw [hf, hg, he]

variable {T U : Type u} [AddCommGroup T] [Module W T] [AddCommGroup U] [Module W U]
  {σ : W ≃+* W} (G : D.Gluing σ T U) (f : Diagram.Hom (line W p s) D)

local notation "L" => gluing p s σ 1

theorem mapT_apply (x : W) :
    f.mapT (L).tEnd G.tEnd x = x • G.tEnd.ι s (f.map s 1) := by
  have h := f.mapT_ι (L).tEnd G.tEnd s 1
  rw [gluing_tEnd_ι, sub_self, Int.toNat_zero, pow_zero, one_mul] at h
  rw [← h, ← map_smul, smul_eq_mul, mul_one]

theorem mapU_apply (x : W) :
    f.mapU (L).uEnd G.uEnd x = x • G.uEnd.ι s (f.map s 1) := by
  have h := f.mapU_ι (L).uEnd G.uEnd s 1
  rw [gluing_uEnd_ι, sub_self, Int.toNat_zero, pow_zero, one_mul] at h
  rw [← h, ← map_smul, smul_eq_mul, mul_one]

/-- Descent from the line with generator in index s is the weight-s equation. -/
theorem respects_iff_mem_ker :
    f.Respects L G ↔ f.map s 1 ∈ (G.difference s).ker := by
  rw [G.mem_ker_difference_iff]
  constructor
  · intro h
    have he := h 1
    rwa [gluing_apply, Units.val_one, map_one, one_mul, mapT_apply, mapU_apply,
      one_smul, one_smul] at he
  · intro h x
    rw [gluing_apply, Units.val_one, one_mul, mapT_apply, mapU_apply, h, map_smulₛₗ]
    rfl

end TauCeti.Prismatic.Gauge.line
