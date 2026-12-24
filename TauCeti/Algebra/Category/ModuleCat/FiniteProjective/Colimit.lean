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
import TauCeti.LinearAlgebra.Matrix.Idempotent.Basic

/-!
# Finite projective modules over filtered colimits of rings

A finite projective module over a filtered colimit of commutative rings is extended from a finite
projective module over one stage.

A finite projective module `M` is isomorphic to the range of an idempotent endomorphism `e` of a
finite free module (`Module.Finite.exists_linearEquiv_range_vecMulLinear`), so it is the cokernel
of the idempotent endomorphism `r = id - e`. The matrix of `r` lifts to a stage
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

/-- A finite projective module is the cokernel of an idempotent endomorphism of a finite free
module, given here by its matrix. -/
private lemma Module.exists_isIdempotentElem_matrix_quotient_range_equiv (R : Type*) [CommRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    ∃ (n : ℕ) (E : Matrix (Fin n) (Fin n) R), IsIdempotentElem E ∧
      Nonempty (((Fin n → R) ⧸ LinearMap.range (Matrix.toLinAlgEquiv' E)) ≃ₗ[R] M) := by
  obtain ⟨n, E, hE, ⟨e⟩⟩ := Module.Finite.exists_linearEquiv_range_vecMulLinear R M
  have hE' : IsIdempotentElem E.transpose := by
    rw [IsIdempotentElem, ← Matrix.transpose_mul, hE.eq]
  refine ⟨n, 1 - E.transpose, hE'.one_sub, ⟨?_⟩⟩
  rw [map_sub, map_one,
    ← LinearMap.IsIdempotentElem.ker_eq_range_one_sub (hE'.map Matrix.toLinAlgEquiv')]
  exact (LinearMap.quotKerEquivRange _).trans
    ((LinearEquiv.ofEq _ _ (congrArg LinearMap.range E.mulVecLin_transpose)).trans e.symm)

namespace CategoryTheory.Limits.IsColimit

variable {J : Type v} [SmallCategory J] [IsFiltered J]
  {D : J ⥤ CommRingCat.{max v u}} {c : Cocone D}

open scoped ChangeOfRings

/-- An idempotent matrix over a filtered colimit of commutative rings is the image of an
idempotent matrix over a stage. -/
private lemma exists_isIdempotentElem_matrix_map_eq (hc : IsColimit c) {n : Type*} [Fintype n]
    {E : Matrix n n c.pt} (hE : IsIdempotentElem E) :
    ∃ (k : J) (Eₖ : Matrix n n (D.obj k)), IsIdempotentElem Eₖ ∧
      Eₖ.map (c.ι.app k).hom = E := by
  -- The underlying cocone of semirings is again a colimit.
  let F := forget₂ CommRingCat.{max v u} RingCat ⋙ forget₂ RingCat SemiRingCat
  let : PreservesFilteredColimitsOfSize.{v, v} (forget₂ CommRingCat.{max v u} RingCat) :=
    preservesFilteredColimitsOfSize_shrink _
  let : PreservesFilteredColimitsOfSize.{v, v} (forget₂ RingCat.{max v u} SemiRingCat) :=
    preservesFilteredColimitsOfSize_shrink _
  have hF : IsColimit (F.mapCocone c) := isColimitOfPreserves F hc
  -- Lift `E` to a stage `i`, then pass to a stage `k` where the lift is idempotent.
  obtain ⟨i, N, hN⟩ := exists_matrix_lift_family hF fun _ : Unit ↦ E
  have hNE : (N ()).map (c.ι.app i).hom = E := hN ()
  obtain ⟨k, f, hf⟩ := exists_matrix_map_family_eq hF (M := fun _ : Unit ↦ N () * N ()) (N := N)
    fun _ ↦ (Matrix.map_mul (f := (c.ι.app i).hom)).trans (by rw [hNE, hE.eq, hN])
  refine ⟨k, (N ()).map (D.map f).hom,
    (Matrix.map_mul (f := (D.map f).hom)).symm.trans (hf ()), ?_⟩
  rw [← hNE, ← c.w f, CommRingCat.hom_comp, RingHom.coe_comp, Matrix.map_map]

/-- A finite projective module over a filtered colimit of commutative rings is extended from a
finite projective module over one stage. -/
theorem exists_finiteProjective_model (hc : IsColimit c) (M : ModuleCat.{max v u w} c.pt)
    [Module.Finite c.pt M] [Module.Projective c.pt M] :
    ∃ (j : J) (Mⱼ : ModuleCat.{max v u w} (D.obj j)),
      Module.Finite (D.obj j) Mⱼ ∧ Module.Projective (D.obj j) Mⱼ ∧
        Nonempty ((ModuleCat.extendScalars (c.ι.app j).hom).obj Mⱼ ≅ M) := by
  -- Present `M` as the cokernel of an idempotent matrix, which comes from a stage `k`.
  obtain ⟨n, E, hE, ⟨eM⟩⟩ := Module.exists_isIdempotentElem_matrix_quotient_range_equiv c.pt M
  obtain ⟨k, Eₖ, hEₖ, hEE⟩ := exists_isIdempotentElem_matrix_map_eq hc hE
  obtain ⟨e⟩ := (c.ι.app k).hom.nonempty_extendScalars_cokernel_pi_iso.{max v u, w} n n
    (Matrix.toLinAlgEquiv' E) (Matrix.toLinAlgEquiv' Eₖ) fun row col ↦ by
      simp [← hEE]
  have : Module.Projective (D.obj k)
      ((Fin n → D.obj k) ⧸ LinearMap.range (Matrix.toLinAlgEquiv' Eₖ)) :=
    Module.Projective.quotient_of_isCompl
      (LinearMap.IsIdempotentElem.isCompl (hEₖ.map Matrix.toLinAlgEquiv'))
  exact ⟨k, ModuleCat.of (D.obj k) (ULift.{w} _), inferInstance, inferInstance,
    ⟨e ≪≫ (ULift.moduleEquiv.trans eM).toModuleIso⟩⟩

end CategoryTheory.Limits.IsColimit
