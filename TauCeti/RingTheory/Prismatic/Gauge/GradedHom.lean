/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.Hom

/-!
# Grade-preserving maps over the Rees ring

A Rees-linear map preserving the summands automatically respects both
adjacent arrows. The correspondence is a bijection, without flatness.
-/

public noncomputable section

open DirectSum

namespace TauCeti.Prismatic.Gauge.Diagram

attribute [local instance] reesModule

variable {W : Type*} [CommRing W] {p : ℕ} {D E : Diagram W p}

/-- Homogeneous Rees-linear maps of degree zero. -/
abbrev GradedHom (D E : Diagram W p) :=
  {f : D.Total →ₗ[ReesRing W p] E.Total //
    ∀ i x, f (D.incl i x) ∈ LinearMap.range (E.incl i)}

namespace GradedHom

variable (f : GradedHom D E)

/-- Restrict scalars on a Rees-linear map. -/
def baseMap : D.Total →ₗ[W] E.Total where
  toFun := f.val
  map_add' := map_add _
  map_smul' a x := by
    rw [RingHom.id_apply, ← D.algebraMap_smul, map_smul, E.algebraMap_smul]

/-- Map on homogeneous components. -/
def componentMap (i : ℤ) : D.M i →ₗ[W] E.M i :=
  DirectSum.component W ℤ E.M i ∘ₗ f.baseMap ∘ₗ D.incl i

theorem incl_componentMap (i : ℤ) (x : D.M i) :
    E.incl i (f.componentMap i x) = f.val (D.incl i x) := by
  change E.incl i (component W ℤ E.M i (f.val (D.incl i x))) = _
  obtain ⟨y, hy⟩ := f.property i x
  rw [← hy, incl, component.lof_self]

/-- Restriction to the summands is a morphism of diagrams. -/
def toHom : Hom D E where
  map := f.componentMap
  down i x := by
    apply DirectSum.of_injective (β := E.M) i
    change E.incl i _ = E.incl i _
    rw [incl_componentMap, ← t_smul_incl, ← t_smul_incl, incl_componentMap, map_smul]
  up i x := by
    apply DirectSum.of_injective (β := E.M) (i + 1)
    change E.incl (i + 1) _ = E.incl (i + 1) _
    rw [incl_componentMap, ← u_smul_incl, ← u_smul_incl, incl_componentMap, map_smul]

theorem incl_toHom_map (i : ℤ) (x : D.M i) :
    E.incl i (f.toHom.map i x) = f.val (D.incl i x) :=
  f.incl_componentMap i x

end GradedHom

/-- The gauge diagram construction is fully faithful for graded maps. -/
def homEquiv (D E : Diagram W p) : Hom D E ≃ GradedHom D E where
  toFun g := ⟨g.toRees, fun i x ↦ ⟨_, (g.toRees_incl i x).symm⟩⟩
  invFun := GradedHom.toHom
  left_inv g := by
    apply Hom.ext
    funext i
    apply LinearMap.ext
    intro x
    change component W ℤ E.M i (g.toRees (D.incl i x)) = _
    rw [Hom.toRees_incl, incl, component.lof_self]
  right_inv g := by
    apply Subtype.ext
    have he : g.toHom.total = g.baseMap := by
      apply D.total_ext
      intro i x
      rw [Hom.total_incl]
      exact g.incl_componentMap i x
    exact LinearMap.ext fun x ↦ (g.toHom.toRees_apply x).trans (DFunLike.congr_fun he x)

end TauCeti.Prismatic.Gauge.Diagram
