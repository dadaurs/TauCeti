/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.GlueRepresentable
public import TauCeti.RingTheory.Prismatic.Gauge.GlueLineHom
public import TauCeti.RingTheory.Prismatic.Gauge.GlueInjective

/-!
# Maps between Frobenius gauge lines

In the ordinary diagram model, maps between two lines are the solutions
of a difference equation. Over a perfect coefficient ring, distinct
weights give only the zero map. Endomorphisms are Frobenius-fixed scalars.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge.line

section Lines

variable {W : Type*} [CommRing W] (p : ℕ) (s r : ℤ) (σ : W ≃+* W) (a b : Wˣ)

/-- Maps of algebraic F-gauge lines expressed by a single scalar equation. -/
def homEquivLine :
    {f : Diagram.Hom (line W p s) (line W p r) //
      f.Respects (gluing p s σ a) (gluing p r σ b)} ≃
      ((gluing p r σ (a⁻¹ * b)).difference s).ker :=
  (homEquivPiece (line W p r) s).subtypeEquiv fun f ↦ by
    rw [homEquivPiece_apply, AddMonoidHom.mem_ker, respects_iff]

/-- The Frobenius scalar of a line cancels out for endomorphisms. -/
def endEquivFixed :
    {f : Diagram.Hom (line W p s) (line W p s) //
      f.Respects (gluing p s σ a) (gluing p s σ a)} ≃ {x : W // σ x = x} :=
  (homEquivPiece (line W p s) s).subtypeEquiv fun f ↦ by
    rw [homEquivPiece_apply, respects_iff, inv_mul_cancel, difference_same, Units.val_one,
      one_mul, sub_eq_zero, eq_comm]

theorem endEquivFixed_apply
    (f : {f : Diagram.Hom (line W p s) (line W p s) //
      f.Respects (gluing p s σ a) (gluing p s σ a)}) :
    (endEquivFixed p s σ a f).val = f.val.map s 1 :=
  homEquivPiece_apply _ _ _

end Lines

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]
  {s r : ℤ} (a b : (WittVector p k)ˣ)

local notation "φ" => WittVector.frobeniusEquiv p k

/-- Every morphism of Witt lines of distinct weights vanishes in every degree. -/
theorem witt_map_eq_zero (hne : s ≠ r)
    (f : Diagram.Hom (line (WittVector p k) p s) (line (WittVector p k) p r))
    (hf : f.Respects (gluing p s φ a) (gluing p r φ b)) (i : ℤ) (x : WittVector p k) :
    f.map i x = 0 := by
  let z : Diagram.Hom (line (WittVector p k) p s) (line (WittVector p k) p r) :=
    ⟨fun _ ↦ 0, by intros; simp, by intros; simp⟩
  have hz : f = z := by
    apply hom_ext
    change f.map s 1 = 0
    apply witt_difference_injective p k (a⁻¹ * b) hne
    rw [map_zero, witt_difference]
    rw [respects_iff, difference_apply] at hf
    exact hf
  rw [hz]
  rfl

end TauCeti.Prismatic.Gauge.line
