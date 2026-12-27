/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.MapSquare
public import TauCeti.RingTheory.Kaehler.DeRham.Basic

/-!
# Pullback of de Rham algebras across a square of rings

Changing the ring of coefficients and the algebra simultaneously gives
a semilinear multiplicative map on relative forms. It is compatible with
the exterior derivative, including for a square of endomorphisms.
-/

public noncomputable section

open scoped KaehlerDifferential

namespace TauCeti.KaehlerDeRham

variable {R S T A B C : Type*} [CommRing R] [CommRing S] [CommRing T]
  [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra S B] [Algebra T C]
  (φ : R →+* S) (f : A →+* B)
  (h : ∀ r, f (algebraMap R A r) = algebraMap S B (φ r))

/-- Pullback of the full exterior algebra along a square of rings. -/
@[expose] def mapSquare : ExteriorAlgebra A Ω[A⁄R] →+* ExteriorAlgebra B Ω[B⁄S] :=
  ExteriorAlgebra.semilinearMap (KaehlerDifferential.mapSquare φ f h)

theorem mapSquare_smul (a : A) (x : ExteriorAlgebra A Ω[A⁄R]) :
    mapSquare φ f h (a • x) = f a • mapSquare φ f h x :=
  ExteriorAlgebra.semilinearMap_smul _ _ _

@[simp] theorem mapSquare_algebraMap (a : A) :
    mapSquare φ f h (algebraMap A _ a) = algebraMap B _ (f a) :=
  ExteriorAlgebra.semilinearMap_algebraMap _ _

@[simp] theorem mapSquare_ι (x : Ω[A⁄R]) :
    mapSquare φ f h (ExteriorAlgebra.ι A x) =
      ExteriorAlgebra.ι B (KaehlerDifferential.mapSquare φ f h x) :=
  ExteriorAlgebra.semilinearMap_ι _ _

/-- Pullback across the square commutes with the differential. -/
theorem mapSquare_extDeriv (x : ExteriorAlgebra A Ω[A⁄R]) :
    mapSquare φ f h (extDeriv R A x) = extDeriv S B (mapSquare φ f h x) := by
  induction x using inductionOn with
  | algebraMap a =>
    rw [extDeriv_algebraMap, mapSquare_ι, KaehlerDifferential.mapSquare_D,
      mapSquare_algebraMap, extDeriv_algebraMap]
  | ι_D a =>
    rw [extDeriv_ι_D, map_zero, mapSquare_ι, KaehlerDifferential.mapSquare_D, extDeriv_ι_D]
  | mul x y hx hy =>
    rw [extDeriv_mul, map_add, map_mul, map_mul, map_mul, extDeriv_mul, hx, hy]
    unfold mapSquare
    rw [ExteriorAlgebra.semilinearMap_involute]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem mapSquare_fixed_base [Algebra R B] (g : A →ₐ[R] B) (x : ExteriorAlgebra A Ω[A⁄R]) :
    mapSquare (RingHom.id R) g.toRingHom g.commutes x = map g x := by
  rw [mapSquare, KaehlerDifferential.mapSquare_eq_mapSemilinear, map_eq_semilinearMap]

variable (ψ : S →+* T) (g : B →+* C)
  (k : ∀ s, g (algebraMap S B s) = algebraMap T C (ψ s))

theorem mapSquare_comp (x : ExteriorAlgebra A Ω[A⁄R]) :
    mapSquare (ψ.comp φ) (g.comp f) (KaehlerDifferential.comp_square φ f h ψ g k) x =
      mapSquare ψ g k (mapSquare φ f h x) := by
  let : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩
  unfold mapSquare
  rw [KaehlerDifferential.mapSquare_comp, ExteriorAlgebra.semilinearMap_comp_apply]

end TauCeti.KaehlerDeRham
