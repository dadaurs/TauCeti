/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.Action
public import TauCeti.RingTheory.Prismatic.Gauge.RingMonomial

/-!
# Morphisms of gauges and the associated linear maps

Both homogeneous operators must commute with a map of gauges. The
resulting linear map of direct sums is linear over the entire Rees ring.
-/

public noncomputable section

open DirectSum

namespace TauCeti.Prismatic.Gauge.Diagram

variable {W : Type*} [CommRing W] {p : ℕ}

/-- Degree-preserving maps compatible with both gauge operators. -/
@[ext]
structure Hom (D E : Diagram W p) where
  /-- The linear map on the summand of filtration level i. -/
  map (i : ℤ) : D.M i →ₗ[W] E.M i
  down (i : ℤ) (x : D.M (i + 1)) : map i (D.t i x) = E.t i (map (i + 1) x)
  up (i : ℤ) (x : D.M i) : map (i + 1) (D.u i x) = E.u i (map i x)

namespace Hom

variable {D E H : Diagram W p} (f : Hom D E)

/-- The identity gauge morphism. -/
def id (D : Diagram W p) : Hom D D where
  map _ := LinearMap.id
  down _ _ := rfl
  up _ _ := rfl

/-- Composition of morphisms of gauges. -/
def comp (g : Hom E H) (f : Hom D E) : Hom D H where
  map i := (g.map i).comp (f.map i)
  down i x := by simp only [LinearMap.comp_apply, f.down, g.down]
  up i x := by simp only [LinearMap.comp_apply, f.up, g.up]

/-- The map on finite sums. -/
def total : D.Total →ₗ[W] E.Total :=
  DirectSum.toModule W ℤ _ fun i ↦ (E.incl i).comp (f.map i)

@[simp]
theorem total_incl (i : ℤ) (x : D.M i) :
    f.total (D.incl i x) = E.incl i (f.map i x) := by
  rw [total, incl, DirectSum.toModule_lof]
  rfl

theorem down_total (x : D.Total) : f.total (D.down x) = E.down (f.total x) := by
  have he : f.total.comp D.down = E.down.comp f.total := by
    apply D.total_ext
    intro i
    obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j + 1 := ⟨i - 1, by simp⟩
    intro y
    simp only [LinearMap.comp_apply, down_incl, total_incl, f.down]
  exact DFunLike.congr_fun he x

theorem up_total (x : D.Total) : f.total (D.up x) = E.up (f.total x) := by
  have he : f.total.comp D.up = E.up.comp f.total := by
    apply D.total_ext
    intro i y
    simp only [LinearMap.comp_apply, up_incl, total_incl, f.up]
  exact DFunLike.congr_fun he x

theorem total_action (a : ReesRing W p) (x : D.Total) :
    f.total (D.action a x) = E.action a (f.total x) := by
  induction a using rees_induction generalizing x with
  | constant a =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact map_smul f.total a x
  | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, map_add, ha, hb]; rfl
  | mul_t a ha =>
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, action_t, action_t,
      ha, down_total]
  | mul_u a ha =>
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, action_u, action_u,
      ha, up_total]

attribute [local instance] reesModule

/-- The induced map over the quotient polynomial algebra. -/
def toRees : D.Total →ₗ[ReesRing W p] E.Total where
  toFun := f.total
  map_add' := map_add _
  map_smul' a x := by
    rw [RingHom.id_apply, D.smul_action, E.smul_action, total_action]

theorem toRees_apply (x : D.Total) : f.toRees x = f.total x := by rfl

theorem toRees_incl (i : ℤ) (x : D.M i) :
    f.toRees (D.incl i x) = E.incl i (f.map i x) :=
  f.total_incl i x

end Hom

end TauCeti.Prismatic.Gauge.Diagram
