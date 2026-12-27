/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.MapSemilinear

/-!
# Semilinear pullback of differentials over a change of base

For a commutative square of rings, `mapSquare` is the map on relative
Kähler differentials, semilinear over the upper horizontal ring map.
The horizontal arrows are explicit ring homomorphisms, so in particular
either or both can be endomorphisms. The construction agrees with
`mapSemilinear` over a fixed base and composes along horizontal arrows.
-/

public noncomputable section

open scoped KaehlerDifferential

namespace KaehlerDifferential

variable {R S T A B C : Type*} [CommRing R] [CommRing S] [CommRing T]
  [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra S B] [Algebra T C]
  (φ : R →+* S) (f : A →+* B)
  (h : ∀ r, f (algebraMap R A r) = algebraMap S B (φ r))

/-- Semilinear pullback on relative differentials for a commutative square. -/
@[expose] def mapSquare : Ω[A⁄R] →ₛₗ[f] Ω[B⁄S] :=
  letI := φ.toAlgebra
  letI := f.toAlgebra
  letI : Algebra R B := ((algebraMap S B).comp φ).toAlgebra
  letI : IsScalarTower R S B := .of_algebraMap_eq' rfl
  letI : IsScalarTower R A B := .of_algebraMap_eq fun r ↦ (h r).symm
  { toFun := map R S A B
    map_add' := map_add _
    map_smul' := fun a ω ↦ by
      rw [LinearMap.map_smul]
      exact (IsScalarTower.algebraMap_smul B a (map R S A B ω)).symm }

@[simp] theorem mapSquare_D (x : A) :
    mapSquare φ f h (D R A x) = D S B (f x) := by
  let := φ.toAlgebra
  let := f.toAlgebra
  let : Algebra R B := ((algebraMap S B).comp φ).toAlgebra
  let : IsScalarTower R S B := .of_algebraMap_eq' rfl
  let : IsScalarTower R A B := .of_algebraMap_eq fun r ↦ (h r).symm
  exact map_D R S A B x

theorem mapSquare_eq_mapSemilinear [Algebra R B] (g : A →ₐ[R] B) :
    mapSquare (RingHom.id R) g.toRingHom g.commutes = mapSemilinear g := by
  apply LinearMap.ext_on (span_range_derivation R A)
  rintro _ ⟨x, rfl⟩
  rw [mapSquare_D, mapSemilinear_D]
  rfl

@[simp] theorem mapSquare_id (ω : Ω[A⁄R]) :
    mapSquare (RingHom.id R) (RingHom.id A) (fun _ ↦ rfl) ω = ω :=
  (DFunLike.congr_fun (mapSquare_eq_mapSemilinear (AlgHom.id R A)) ω).trans
    (mapSemilinear_id_apply ω)

variable (ψ : S →+* T) (g : B →+* C)
  (k : ∀ s, g (algebraMap S B s) = algebraMap T C (ψ s))

include h k in
theorem comp_square (r : R) :
    (g.comp f) (algebraMap R A r) = algebraMap T C ((ψ.comp φ) r) := by
  rw [RingHom.comp_apply, RingHom.comp_apply, h, k]

theorem mapSquare_comp :
    letI : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩
    mapSquare (ψ.comp φ) (g.comp f) (comp_square φ f h ψ g k) =
      (mapSquare ψ g k).comp (mapSquare φ f h) := by
  let : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩
  apply LinearMap.ext_on (span_range_derivation R A)
  rintro _ ⟨x, rfl⟩
  rw [mapSquare_D, LinearMap.comp_apply, mapSquare_D, mapSquare_D, RingHom.comp_apply]

theorem mapSquare_comp_apply (ω : Ω[A⁄R]) :
    mapSquare (ψ.comp φ) (g.comp f) (comp_square φ f h ψ g k) ω =
      mapSquare ψ g k (mapSquare φ f h ω) :=
  DFunLike.congr_fun (mapSquare_comp φ f h ψ g k) ω

end KaehlerDifferential
