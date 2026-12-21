/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.Ring.FilteredColimits
import TauCeti.Algebra.Module.Projective.Complement

/-!
# Finite projective modules over filtered colimits of rings

A finite projective module over a filtered colimit of commutative rings is extended from a finite
projective module over one stage.

A finite projective module `M` is the cokernel of an idempotent endomorphism `r` of a finite free
module: if `π : Rⁿ → M` is surjective with section `s`, then `r = id - s ∘ π` is idempotent with
range `ker π`. The matrix of `r` lifts to a stage
(`CategoryTheory.Limits.IsColimit.exists_matrix_lift_family`). Its idempotency is a matrix
equation that holds in the colimit, so it holds after one more transition map
(`CategoryTheory.Limits.IsColimit.exists_matrix_map_family_eq`). The range of an idempotent
endomorphism is complemented by its kernel, so its cokernel is projective
(`Module.Projective.quotient_of_isCompl`), and taking cokernels of finite matrices commutes with
extension of scalars (`RingHom.nonempty_extendScalars_cokernel_pi_iso`).

Together with `CategoryTheory.Limits.IsColimit.exists_extendScalars_map_factorization` and
`CategoryTheory.Limits.IsColimit.exists_extendScalars_map_eq`, which descend maps and equations
between maps, this describes the finite projective modules over a filtered colimit of rings in
terms of those over its stages.

## Main results

* `CategoryTheory.Limits.IsColimit.exists_finiteProjective_model`: a finite projective module over
  a filtered colimit of commutative rings is extended from a finite projective module over one
  stage.
-/

public section

universe w v u

open CategoryTheory Limits

namespace CategoryTheory.Limits.IsColimit

variable {J : Type v} [SmallCategory J] [IsFiltered J]
  {D : J ⥤ CommRingCat.{max v u}} {c : Cocone D}

open scoped ChangeOfRings

/-- A finite projective module over a filtered colimit of commutative rings is extended from a
finite projective module over one stage. -/
theorem exists_finiteProjective_model (hc : IsColimit c) (M : ModuleCat.{max v u w} c.pt)
    [Module.Finite c.pt M] [Module.Projective c.pt M] :
    ∃ (j : J) (Mⱼ : ModuleCat.{max v u w} (D.obj j)),
      Module.Finite (D.obj j) Mⱼ ∧ Module.Projective (D.obj j) Mⱼ ∧
        Nonempty ((ModuleCat.extendScalars (c.ι.app j).hom).obj Mⱼ ≅ M) := by
  classical
  -- The underlying cocone of semirings is again a colimit.
  let F := forget₂ CommRingCat.{max v u} RingCat ⋙ forget₂ RingCat SemiRingCat
  let : PreservesFilteredColimitsOfSize.{v, v} (forget₂ CommRingCat.{max v u} RingCat) :=
    preservesFilteredColimitsOfSize_shrink _
  let : PreservesFilteredColimitsOfSize.{v, v} (forget₂ RingCat.{max v u} SemiRingCat) :=
    preservesFilteredColimitsOfSize_shrink _
  have hF : IsColimit (F.mapCocone c) := isColimitOfPreserves F hc
  -- Present `M` as the cokernel of an idempotent endomorphism `r` of a finite free module.
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' c.pt M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hπs (y : M) : π (s y) = y := LinearMap.congr_fun hs y
  let r : (Fin n → c.pt) →ₗ[c.pt] (Fin n → c.pt) := LinearMap.id - s ∘ₗ π
  have hrange : LinearMap.range r = LinearMap.ker π := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      simp [r, hπs]
    · intro x hx
      refine ⟨x, ?_⟩
      rw [LinearMap.mem_ker] at hx
      simp [r, hx]
  have hr : r * r = r := LinearMap.ext fun x ↦ by simp [r, hπs]
  -- Lift the matrix of `r` to a stage `i`, then pass to a stage `k` where it is idempotent.
  let E := LinearMap.toMatrix' r
  have hE : E * E = E := by rw [← LinearMap.toMatrix'_mul, hr]
  obtain ⟨i, N, hN⟩ := exists_matrix_lift_family hF fun _ : Unit ↦ E
  have hNE : (N ()).map (c.ι.app i).hom = E := hN ()
  have hidem : (N () * N ()).map ((F.mapCocone c).ι.app i).hom =
      (N ()).map ((F.mapCocone c).ι.app i).hom := by
    change (N () * N ()).map (c.ι.app i).hom = (N ()).map (c.ι.app i).hom
    rw [Matrix.map_mul, hNE, hE]
  obtain ⟨k, f, hf⟩ := exists_matrix_map_family_eq hF fun _ : Unit ↦ hidem
  let Eₖ := (N ()).map (D.map f).hom
  have hEₖ : Eₖ * Eₖ = Eₖ := by
    change (N ()).map (D.map f).hom * (N ()).map (D.map f).hom = (N ()).map (D.map f).hom
    rw [← Matrix.map_mul]
    exact hf ()
  let rₖ := Eₖ.mulVecLin
  have hrₖ : IsIdempotentElem rₖ := by
    change rₖ * rₖ = rₖ
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hEₖ]
  -- The entries of `rₖ` map to those of `r`.
  have hcoeff (row col : Fin n) :
      (c.ι.app k).hom (rₖ (Pi.single col 1) row) = r (Pi.single col 1) row := by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    change (c.ι.app k).hom ((D.map f).hom (N () row col)) = _
    rw [← CommRingCat.comp_apply, c.w f, ← LinearMap.toMatrix'_apply r row col]
    exact congrFun (congrFun hNE row) col
  obtain ⟨e⟩ := (c.ι.app k).hom.nonempty_extendScalars_cokernel_pi_iso.{max v u, w} n n r rₖ hcoeff
  let Q := (Fin n → D.obj k) ⧸ LinearMap.range rₖ
  have : Module.Projective (D.obj k) Q :=
    Module.Projective.quotient_of_isCompl (LinearMap.IsIdempotentElem.isCompl hrₖ)
  refine ⟨k, ModuleCat.of (D.obj k) (ULift.{w} Q), inferInstance, inferInstance,
    ⟨e ≪≫ ?_⟩⟩
  exact (ULift.moduleEquiv.trans ((Submodule.quotEquivOfEq _ _ hrange).trans
    (LinearMap.quotKerEquivOfSurjective π hπ))).toModuleIso

end CategoryTheory.Limits.IsColimit
