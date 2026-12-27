/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Semilinear
public import TauCeti.RingTheory.Kaehler.DeRham.MapSquare
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Semilinear change of coefficients for relative differential forms

The degreewise maps agree with the ring map on the full exterior algebra.
They preserve wedge products and send pure forms to the corresponding
pure forms on the target. We express compatibility with the differential
using the homogeneous submodules.
-/

public noncomputable section

open scoped KaehlerDifferential

namespace TauCeti.KaehlerDeRham

variable {R S T A B C : Type*} [CommRing R] [CommRing S] [CommRing T]
  [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra S B] [Algebra T C]
  (φ : R →+* S) (f : A →+* B)
  (h : ∀ r, f (algebraMap R A r) = algebraMap S B (φ r)) (n : ℕ)

/-- Pullback of relative `n`-forms over a change of coefficients. -/
@[expose] def mapDegree : (⋀[A]^n Ω[A⁄R]) →ₛₗ[f] (⋀[B]^n Ω[B⁄S]) :=
  exteriorPower.semilinearMap n (KaehlerDifferential.mapSquare φ f h)

theorem coe_mapDegree (x : ⋀[A]^n Ω[A⁄R]) :
    (mapDegree φ f h n x : ExteriorAlgebra B Ω[B⁄S]) = mapSquare φ f h x :=
  exteriorPower.coe_semilinearMap n _ x

theorem mapDegree_pure (a : A) (v : Fin n → A) :
    mapDegree φ f h n (a • exteriorPower.ιMulti A n (KaehlerDifferential.D R A ∘ v)) =
      f a • exteriorPower.ιMulti B n (KaehlerDifferential.D S B ∘ f ∘ v) := by
  rw [map_smulₛₗ, mapDegree, exteriorPower.semilinearMap_ιMulti]
  simp only [Function.comp_def, KaehlerDifferential.mapSquare_D]

theorem mapDegree_extDeriv (x : ⋀[A]^n Ω[A⁄R]) :
    mapDegree φ f h (n + 1) ⟨extDeriv R A x, extDeriv_mem_exteriorPower x.property⟩ =
      ⟨extDeriv S B (mapDegree φ f h n x),
        extDeriv_mem_exteriorPower (mapDegree φ f h n x).property⟩ := by
  apply Subtype.ext
  simp only [coe_mapDegree, mapSquare_extDeriv]

theorem mapDegree_wedge (m : ℕ) (x : ⋀[A]^n Ω[A⁄R]) (y : ⋀[A]^m Ω[A⁄R]) :
    mapDegree φ f h (n + m) (exteriorPower.wedge A Ω[A⁄R] n m x y) =
      exteriorPower.wedge B Ω[B⁄S] n m (mapDegree φ f h n x) (mapDegree φ f h m y) := by
  apply Subtype.ext
  rw [coe_mapDegree]
  change mapSquare φ f h (x.val * y.val) = (mapDegree φ f h n x).val * (mapDegree φ f h m y).val
  rw [map_mul, coe_mapDegree, coe_mapDegree]

theorem mapDegree_id (x : ⋀[A]^n Ω[A⁄R]) :
    mapDegree (RingHom.id R) (RingHom.id A) (fun _ ↦ rfl) n x = x := by
  apply Subtype.ext
  rw [coe_mapDegree]
  have hh := mapSquare_fixed_base (AlgHom.id R A) x.val
  rw [map_id, DGAlgHom.id_apply] at hh
  exact hh

variable (ψ : S →+* T) (g : B →+* C)
  (k : ∀ s, g (algebraMap S B s) = algebraMap T C (ψ s))

theorem mapDegree_comp (x : ⋀[A]^n Ω[A⁄R]) :
    mapDegree (ψ.comp φ) (g.comp f) (KaehlerDifferential.comp_square φ f h ψ g k) n x =
      mapDegree ψ g k n (mapDegree φ f h n x) := by
  apply Subtype.ext
  simp only [coe_mapDegree]
  exact mapSquare_comp φ f h ψ g k x

end TauCeti.KaehlerDeRham
