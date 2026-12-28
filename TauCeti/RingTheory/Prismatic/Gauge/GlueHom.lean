/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.Glue
public import TauCeti.RingTheory.Prismatic.Gauge.Hom

/-!
# Maps of algebraic Frobenius gluings

An ordinary diagram morphism canonically induces maps on both ends. It
respects the gluing precisely when these maps intertwine the semilinear
equivalences. In this case it induces a map on every equalizer.
-/

public noncomputable section

universe u v

namespace TauCeti.Prismatic.Gauge.Diagram.Hom

variable {W : Type u} [CommRing W] {p : ℕ} {D E : Diagram.{u, v} W p}
  {T U T' U' : Type v} [AddCommGroup T] [Module W T] [AddCommGroup U] [Module W U]
  [AddCommGroup T'] [Module W T'] [AddCommGroup U'] [Module W U']
  (f : Hom D E)

/-- Induced map on the t-ends. -/
def mapT (A : D.TEnd T) (B : E.TEnd T') : T →ₗ[W] T' :=
  (A.universal T' (fun i ↦ (B.ι i).comp (f.map i)) (by
    intro i x
    rw [LinearMap.comp_apply, f.down, B.step, LinearMap.comp_apply])).choose

/-- Induced map on the u-ends. -/
def mapU (A : D.UEnd U) (B : E.UEnd U') : U →ₗ[W] U' :=
  (A.universal U' (fun i ↦ (B.ι i).comp (f.map i)) (by
    intro i x
    rw [LinearMap.comp_apply, f.up, B.step, LinearMap.comp_apply])).choose

theorem mapT_ι (A : D.TEnd T) (B : E.TEnd T') (i : ℤ) (x : D.M i) :
    f.mapT A B (A.ι i x) = B.ι i (f.map i x) :=
  (A.universal T' (fun j ↦ (B.ι j).comp (f.map j)) (by
    intro j y
    rw [LinearMap.comp_apply, f.down, B.step, LinearMap.comp_apply])).choose_spec.1 i x

theorem mapU_ι (A : D.UEnd U) (B : E.UEnd U') (i : ℤ) (x : D.M i) :
    f.mapU A B (A.ι i x) = B.ι i (f.map i x) :=
  (A.universal U' (fun j ↦ (B.ι j).comp (f.map j)) (by
    intro j y
    rw [LinearMap.comp_apply, f.up, B.step, LinearMap.comp_apply])).choose_spec.1 i x

variable {σ : W ≃+* W} (G : D.Gluing σ T U) (H : E.Gluing σ T' U')

/-- Descent condition for a diagram morphism over the Frobenius gluing. -/
@[expose] def Respects : Prop :=
  ∀ x, f.mapT G.tEnd H.tEnd (G.τ x) = H.τ (f.mapU G.uEnd H.uEnd x)

variable {f G H}

theorem Respects.dividedFrobenius (h : f.Respects G H) (i : ℤ) (x : D.M i) :
    f.mapT G.tEnd H.tEnd (G.dividedFrobenius i x) = H.dividedFrobenius i (f.map i x) := by
  rw [G.dividedFrobenius_apply, H.dividedFrobenius_apply, h _, f.mapU_ι]

theorem Respects.difference (h : f.Respects G H) (i : ℤ) (x : D.M i) :
    f.mapT G.tEnd H.tEnd (G.difference i x) = H.difference i (f.map i x) := by
  rw [G.difference_apply, H.difference_apply, map_sub, f.mapT_ι, h _, f.mapU_ι]

/-- Maps of Frobenius gluings act on the ordinary equalizers in each index. -/
def Respects.equalizerMap (h : f.Respects G H) (i : ℤ) :
    (G.difference i).ker →+ (H.difference i).ker where
  toFun x := ⟨f.map i x, by
    rw [AddMonoidHom.mem_ker, ← h.difference, AddMonoidHom.mem_ker.mp x.property, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)

end TauCeti.Prismatic.Gauge.Diagram.Hom
