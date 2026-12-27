/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Condensed.Light.AB
public import TauCeti.Condensed.Light.LocallyConstant
public import TauCeti.Condensed.Light.Free

/-!
# Coordinates on countable products of discrete light condensed modules

Let `∏_ℕ R` be the countable product of discrete copies of a commutative ring `R`, as a light
condensed module. A section of it over a light profinite set `S` is a sequence of locally constant
functions on `S`, its coordinates `TauCeti.lightPiCoord`. Sections are determined by their
coordinates (`TauCeti.lightPiCoord_ext`), and every sequence of locally constant functions occurs
(`TauCeti.exists_lightPiCoord_eq`).
-/

public section

universe u

open CategoryTheory Limits LightCondensed Opposite LightProfinite

namespace TauCeti

variable {R : Type u} [CommRing R] {S T : LightProfinite.{u}}

local notation "D" => LightCondMod.LocallyConstant.functor R

/-- The coordinate `m` of a section over `S` of the countable product of discrete copies of `R`,
as a locally constant function on `S`. -/
noncomputable def lightPiCoord (m : ℕ) :
    (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)).obj.obj (op S) →ₗ[R] LocallyConstant S R :=
  ((ModuleCat.of R R).lightLocallyConstantSectionsEquiv S).toLinearMap ∘ₗ
    ((Pi.π (fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)) m).hom.app (op S)).hom

/-- The coordinate `m` is computed by the projection to the factor `m`. -/
lemma lightPiCoord_apply (m : ℕ)
    (a : (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)).obj.obj (op S)) :
    lightPiCoord m a = (ModuleCat.of R R).lightLocallyConstantSectionsEquiv S
      ((Pi.π (fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)) m).hom.app (op S) a) := (rfl)

/-- Coordinates commute with restriction along maps of light profinite sets. -/
lemma lightPiCoord_map (f : T ⟶ S) (m : ℕ)
    (a : (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)).obj.obj (op S)) (t : T) :
    lightPiCoord m ((∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)).obj.map f.op a) t =
      lightPiCoord m a (f t) := by
  rw [lightPiCoord_apply, NatTrans.naturality_apply,
    ModuleCat.lightLocallyConstantSectionsEquiv_map_apply, lightPiCoord_apply]

/-- The coordinates of the section given by a map out of a free module are the sections given by
its components. -/
lemma lightPiCoord_freeModuleHomEquiv (m : ℕ)
    (g : (free R).obj S.toCondensed ⟶ ∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)) :
    lightPiCoord m (S.freeModuleHomEquiv g) =
      (ModuleCat.of R R).lightLocallyConstantSectionsEquiv S
        (S.freeModuleHomEquiv (g ≫ Pi.π _ m)) := by
  rw [lightPiCoord_apply, freeModuleHomEquiv_postcomp]

/-- Sections of the product with the same coordinates are equal. -/
lemma lightPiCoord_ext {a b : (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)).obj.obj (op S)}
    (h : ∀ m t, lightPiCoord m a t = lightPiCoord m b t) : a = b := by
  obtain ⟨g, rfl⟩ := S.freeModuleHomEquiv.surjective a
  obtain ⟨g', rfl⟩ := S.freeModuleHomEquiv.surjective b
  refine congrArg _ (Pi.hom_ext _ _ fun m ↦ S.freeModuleHomEquiv.injective
    (((ModuleCat.of R R).lightLocallyConstantSectionsEquiv S).injective ?_))
  rw [← lightPiCoord_freeModuleHomEquiv, ← lightPiCoord_freeModuleHomEquiv]
  exact LocallyConstant.ext (h m)

/-- Every sequence of locally constant functions is the sequence of coordinates of a section. -/
lemma exists_lightPiCoord_eq (c : ℕ → LocallyConstant S R) :
    ∃ a : (∏ᶜ fun _ : ℕ ↦ (D).obj (ModuleCat.of R R)).obj.obj (op S),
      ∀ m, lightPiCoord m a = c m :=
  ⟨S.freeModuleHomEquiv (Pi.lift fun m ↦ S.freeModuleHomEquiv.symm
      (((ModuleCat.of R R).lightLocallyConstantSectionsEquiv S).symm (c m))), fun m ↦ by
    rw [lightPiCoord_freeModuleHomEquiv, Pi.lift_comp_π, AddEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]⟩

end TauCeti
