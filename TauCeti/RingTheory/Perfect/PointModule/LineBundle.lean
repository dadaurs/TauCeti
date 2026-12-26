/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.PointModule.Pow

import TauCeti.RingTheory.Perfect.PointModule.HomGluing
import TauCeti.RingTheory.PicardGroup.RankOne
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Tensor factors of line bundles on functors of perfect rings

Let `M` and `N` be modules on a functor `F` of perfect rings. If `M ⊗ N` is a line bundle, then `M`
is a line bundle (`TauCeti.PointModule.IsVectorBundle.of_tensorObj`). In particular `M` is a line
bundle if one of its positive tensor powers is one
(`TauCeti.PointModule.IsVectorBundle.of_tensorPow`). It is not assumed that `M` is Cartesian: the
values of `M` and `N` are invertible modules, and the transition maps of `M` are base changes
because those of `M ⊗ N` are, and because a surjection of invertible modules is bijective.

## Main results

* `TauCeti.PointModule.IsVectorBundle.of_tensorObj`,
  `TauCeti.PointModule.IsVectorBundle.of_tensorPow`: tensor factors and tensor roots of line bundles
  are line bundles.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F : PerfAlg.{u} p ⥤ Type u} {M N : PointModule F} {A : PerfAlg.{u} p}

/-- The values of a tensor factor of a line bundle are invertible modules. -/
private theorem invertible_of_tensorObj (h : (M ⊗ N : PointModule F).IsVectorBundle 1)
    (x : F.obj A) : Module.Invertible A.obj (M.value x) ∧ Module.Invertible A.obj (N.value x) := by
  have : Module.Invertible A.obj (M.value x ⊗[A.obj] N.value x) := h.invertible x
  have e := Module.Invertible.linearEquiv A.obj (M.value x ⊗[A.obj] N.value x)
  exact ⟨.left ((TensorProduct.assoc A.obj _ _ _).symm ≪≫ₗ TensorProduct.comm _ _ _ ≪≫ₗ e),
    .right (TensorProduct.assoc A.obj _ _ _ ≪≫ₗ e)⟩

/-- **A tensor factor of a line bundle is a line bundle.** -/
theorem IsVectorBundle.of_tensorObj (h : (M ⊗ N : PointModule F).IsVectorBundle 1) :
    M.IsVectorBundle 1 := by
  have hM {A : PerfAlg.{u} p} (x : F.obj A) := (invertible_of_tensorObj h x).1
  have hN {A : PerfAlg.{u} p} (x : F.obj A) := (invertible_of_tensorObj h x).2
  refine ⟨isCartesian_iff.mpr fun A B f x y hf ↦ ?_, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ Module.Invertible.rankAtStalk_eq_one⟩
  let := f.hom.hom.toAlgebra
  let := Module.compHom (M.value y) f.hom.hom
  have : IsScalarTower A.obj B.obj (M.value y) := .of_compHom _ _ _
  let l : M.value x →ₗ[A.obj] M.value y := (M.restrict f hf).hom
  refine (M.isIso_homEquiv_symm_restrict_iff f hf rfl (l := l) fun _ ↦ rfl).mpr ?_
  rw [IsBaseChange.iff_liftBaseChange_bijective]
  -- A surjection of invertible modules is bijective, and surjectivity can be tested after the
  -- tensor product with `N_y`.
  refine Module.Invertible.bijective_of_surjective ?_
  rw [← Module.Invertible.rTensor_surjective_iff (M := N.value y), ← LinearMap.range_eq_top,
    ← top_le_iff]
  -- The values of `M ⊗ N` are spanned by the images of its transition maps.
  refine (h.isCartesian.span_range_restrict f hf).ge.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    refine ⟨(1 ⊗ₜ a) ⊗ₜ (show N.value y from N.restrict f hf b), ?_⟩
    exact (congrArg (· ⊗ₜ[B.obj] (show N.value y from N.restrict f hf b))
      ((l.liftBaseChange_tmul B.obj 1 a).trans (one_smul _ _))).trans
        (restrict_tmul M N f hf a b).symm
  | add t u ht hu =>
    exact (congrArg (· ∈ LinearMap.range _)
      (map_add ((M ⊗ N : PointModule F).restrict f hf).hom t u)).mpr (add_mem ht hu)

/-- **A tensor root of a line bundle is a line bundle**: `M` is a line bundle if one of its positive
tensor powers is one. -/
theorem IsVectorBundle.of_tensorPow {m : ℕ} (hm : m ≠ 0)
    (h : IsVectorBundle (F := F) (TauCeti.tensorPow M m) 1) : M.IsVectorBundle 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  exact IsVectorBundle.of_tensorObj h

end TauCeti.PointModule
