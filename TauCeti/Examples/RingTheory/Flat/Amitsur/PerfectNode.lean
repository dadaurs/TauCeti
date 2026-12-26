/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PerfectClosure
public import TauCeti.RingTheory.Node.BranchSequence
public import TauCeti.RingTheory.RingHom.VCover
import Mathlib.FieldTheory.IsPerfectClosure
import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.RingTheory.Flat.Amitsur.VCover
import TauCeti.RingTheory.Node.Flat
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.IsPRadical.Basic
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.RingHom.VCover.Equalizer

/-!
# Checks: the Amitsur complex of the normalization of the perfected node

Let `k` be a field of characteristic `p`, let `A` be the perfection of the node `k[x, y] / (x y)`
and let `B = k[x]_perf × k[y]_perf` be the product of the perfections of its two branches. The
restriction map `A →+* B` is injective and finite, hence a v-cover, but it is not flat. The Amitsur
complex of `B` over `A` is nevertheless exact in degree zero, by
`TauCeti.Amitsur.exact_augmentation_of_isVCover`: a pair `(f, g)` is a cocycle exactly when it comes
from `A`, that is, when `f` and `g` have the same value at the origin.

The node and its restriction to the branches are `TauCeti.NodeAlgebra k 0` and
`TauCeti.NodeAlgebra.branchMap`.

## Main results

* `TauCeti.Examples.PerfectNodeChecks.mem_range_restrict_iff`: the functions on the perfected node
  are the pairs of functions on the two branches with the same value at the origin.
* `TauCeti.Examples.PerfectNodeChecks.isVCover_restrict` and
  `TauCeti.Examples.PerfectNodeChecks.not_flat_restrict`: `A →+* B` is a v-cover and not flat.
* `TauCeti.Examples.PerfectNodeChecks.tmul_one_eq_one_tmul_iff`: `b ⊗ 1 = 1 ⊗ b` in `B ⊗[A] B` if
  and only if the two components of `b` have the same value at the origin.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (i), in degree zero.
-/

public section

noncomputable section

open Polynomial TensorProduct TauCeti.NodeAlgebra

namespace TauCeti.Examples.PerfectNodeChecks

universe u

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The node has the characteristic of `k`. -/
local instance charP_node : CharP (NodeAlgebra k 0) p :=
  charP_of_injective_algebraMap' k p

/-- The perfection of the node. -/
abbrev PerfectNode : Type u := PerfectClosure (NodeAlgebra k 0) p

/-- The perfected affine line. -/
abbrev PerfectLine : Type u := PerfectClosure k[X] p

/-- The restriction of a function on the perfected node to the perfections of the two branches. -/
def restrict : PerfectNode k p →+* PerfectLine k p × PerfectLine k p :=
  PerfectRing.lift (PerfectClosure.of (NodeAlgebra k 0) p)
    (((PerfectClosure.of k[X] p).prodMap (PerfectClosure.of k[X] p)).comp (branchMap k).toRingHom) p

/-- Polynomials embed into functions on the perfected line. -/
private theorem perfectClosureOf_injective : Function.Injective (PerfectClosure.of k[X] p) :=
  fun x y hxy ↦ by simpa using (PerfectClosure.eq_iff _ p _ _).1 hxy

/-- On functions coming from the node, `restrict` is given by `branchMap`. -/
theorem restrict_of (r : NodeAlgebra k 0) : restrict k p (PerfectClosure.of _ p r) =
    (PerfectClosure.of _ p (branchMap k r).1, PerfectClosure.of _ p (branchMap k r).2) :=
  PerfectRing.lift_comp_apply _ _ p r

/-- A function on the perfected node which vanishes on both branches is zero. -/
theorem restrict_injective : Function.Injective (restrict k p) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
  obtain ⟨n, r, hr⟩ := IsPRadical.pow_mem (PerfectClosure.of (NodeAlgebra k 0) p) p a
  have h : restrict k p (PerfectClosure.of _ p r) = 0 := by
    rw [hr, map_pow, ha, zero_pow (pow_ne_zero n (NeZero.ne p))]
  rw [restrict_of, Prod.mk_eq_zero, map_eq_zero_iff _ (perfectClosureOf_injective k p),
    map_eq_zero_iff _ (perfectClosureOf_injective k p), ← Prod.mk_eq_zero,
    map_eq_zero_iff _ (branchMap_injective k)] at h
  have := isReduced_of_perfectRing (PerfectNode k p) p
  exact pow_eq_zero_iff (pow_ne_zero n (NeZero.ne p)) |>.1 (by rw [← hr, h, map_zero])

/-- Functions on the two branches form an algebra over functions on the perfected node. -/
instance : Algebra (PerfectNode k p) (PerfectLine k p × PerfectLine k p) :=
  (restrict k p).toAlgebra

/-- The structure map of this algebra is the restriction map. -/
theorem algebraMap_eq :
    algebraMap (PerfectNode k p) (PerfectLine k p × PerfectLine k p) = restrict k p := (rfl)

/-- The value of a function on the perfected line at the origin. -/
def origin : PerfectLine k p →+* PerfectClosure k p :=
  PerfectRing.lift (PerfectClosure.of k[X] p) ((PerfectClosure.of k p).comp (evalRingHom 0)) p

/-- On polynomials, `origin` is evaluation at `0`. -/
theorem origin_of (f : k[X]) : origin k p (PerfectClosure.of _ p f) =
    PerfectClosure.of _ p (f.eval 0) :=
  PerfectRing.lift_comp_apply _ _ p f

/-- The functions on the perfected node are the pairs of functions on the two branches with the
same value at the origin. -/
theorem mem_range_restrict_iff (b : PerfectLine k p × PerfectLine k p) :
    b ∈ (restrict k p).range ↔ origin k p b.1 = origin k p b.2 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨n, r, hr⟩ := IsPRadical.pow_mem (PerfectClosure.of (NodeAlgebra k 0) p) p a
    apply (iterateFrobeniusEquiv (PerfectClosure k p) p n).injective
    rw [iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def, ← map_pow, ← map_pow, ← Prod.pow_fst,
      ← Prod.pow_snd, ← map_pow, ← hr, restrict_of, origin_of, origin_of, ← coeff_zero_eq_eval_zero,
      ← coeff_zero_eq_eval_zero, coeff_zero_branchMap_fst, coeff_zero_branchMap_snd]
  · obtain ⟨n, y, hy⟩ := IsPRadical.pow_mem_of_finite (PerfectClosure.of k[X] p) p ![b.1, b.2]
    obtain ⟨r, hr : branchMap k r = _⟩ := (mem_range_branchMap_iff k (y 0, y 1)).2 <| by
      rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero]
      apply (PerfectClosure.of k p).injective
      rw [← origin_of k p, ← origin_of k p, hy, hy, map_pow, map_pow]
      simp [h]
    refine ⟨(iterateFrobeniusEquiv _ p n).symm (PerfectClosure.of _ p r),
      (iterateFrobeniusEquiv _ p n).injective ?_⟩
    rw [iterateFrobeniusEquiv_def, ← map_pow, iterateFrobeniusEquiv_symm_pow, restrict_of, hr,
      hy, hy]
    simp [iterateFrobenius_def, Prod.ext_iff]

/-- The normalization of the perfected node is finite: it is generated by `(1, 0)` and `(0, 1)`. -/
theorem finite_restrict :
    Module.Finite (PerfectNode k p) (PerfectLine k p × PerfectLine k p) := by
  refine .of_surjective ((LinearMap.toSpanSingleton (PerfectNode k p) _
    ((1, 0) : PerfectLine k p × PerfectLine k p)).coprod
      (LinearMap.toSpanSingleton _ _ (0, 1))) fun b ↦ ?_
  -- A pair `(f, f)` always comes from the node.
  obtain ⟨a₁, h₁⟩ := (mem_range_restrict_iff k p (b.1, b.1)).2 rfl
  obtain ⟨a₂, h₂⟩ := (mem_range_restrict_iff k p (b.2, b.2)).2 rfl
  exact ⟨(a₁, a₂), by simp [Algebra.smul_def, algebraMap_eq, h₁, h₂]⟩

/-- The normalization of the perfected node is a v-cover. -/
theorem isVCover_restrict :
    (algebraMap (PerfectNode k p) (PerfectLine k p × PerfectLine k p)).IsVCover := by
  have := finite_restrict k p
  exact .of_isIntegral_of_injective (algebraMap_isIntegral_iff.2 inferInstance)
    (restrict_injective k p)

/-- The two images in `B ⊗[A] B` of a pair of functions on the two branches agree if and only if the
two functions have the same value at the origin. -/
theorem tmul_one_eq_one_tmul_iff (b : PerfectLine k p × PerfectLine k p) :
    b ⊗ₜ[PerfectNode k p] (1 : PerfectLine k p × PerfectLine k p) = 1 ⊗ₜ b ↔
      origin k p b.1 = origin k p b.2 := by
  have := isReduced_of_perfectRing (PerfectLine k p × PerfectLine k p) p
  rw [← mem_range_restrict_iff, ← algebraMap_eq, ← sub_eq_zero,
    ← Algebra.TensorProduct.includeLeftSubRight_apply]
  exact (isVCover_restrict k p).isEffective_of_perfectRing p (Fact.out : p.Prime).ne_one b

/-- The degree-zero Amitsur cocycles of the normalization of the perfected node are the pairs of
functions on the two branches with the same value at the origin. -/
example (b : PerfectLine k p × PerfectLine k p) :
    Amitsur.differential (R := PerfectNode k p) (PerfectLine k p × PerfectLine k p)
      (PerfectNode k p) 0 (b ⊗ₜ 1) = 0 ↔ origin k p b.1 = origin k p b.2 := by
  have := isReduced_of_perfectRing (PerfectLine k p × PerfectLine k p) p
  rw [Amitsur.exact_augmentation_of_isVCover (PerfectNode k p) p (isVCover_restrict k p) _,
    ← mem_range_restrict_iff]
  refine exists_congr fun a ↦ ?_
  rw [← (TensorProduct.rid (PerfectNode k p) _).injective.eq_iff]
  simp [Algebra.smul_def, algebraMap_eq]

/-- The normalization of the perfected node is not flat, so faithfully flat descent does not
apply to it. -/
theorem not_flat_restrict :
    ¬ Module.Flat (PerfectNode k p) (PerfectLine k p × PerfectLine k p) := by
  intro _
  -- The function `y` on the node, which vanishes on the first branch, kills `(1, 0)`.
  let y' : PerfectNode k p := PerfectClosure.of _ p (coord 0 1)
  have hy' : restrict k p y' = (0, PerfectClosure.of _ p X) := by simp [y', restrict_of]
  have hrel : ∑ _ : Unit, y' • ((1, 0) : PerfectLine k p × PerfectLine k p) = 0 := by
    simp [Algebra.smul_def, algebraMap_eq, hy']
  obtain ⟨m, a, c, hc, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Unit ↦ y') (x := fun _ ↦ (1, 0)) hrel
  -- By flatness `(1, 0)` is a combination of elements `a () j` killed by `y`. These vanish on the
  -- second branch, hence at the origin.
  have hzero (j : Fin m) : origin k p (restrict k p (a () j)).1 = 0 := by
    have h : restrict k p y' * restrict k p (a () j) = 0 := by
      simpa using congrArg (restrict k p) (ha j)
    rw [(mem_range_restrict_iff k p _).1 ⟨_, rfl⟩]
    replace h : PerfectClosure.of _ p X * (restrict k p (a () j)).2 = 0 := by
      simpa [hy'] using congrArg Prod.snd h
    obtain ⟨n, f, hf⟩ := IsPRadical.pow_mem (PerfectClosure.of k[X] p) p (restrict k p (a () j)).2
    have hXf : X ^ p ^ n * f = 0 := perfectClosureOf_injective k p <| by
      rw [map_mul, hf, map_pow, ← mul_pow, h, map_zero, zero_pow (pow_ne_zero n (NeZero.ne p))]
    have hf0 : f = 0 := by simpa using hXf
    rw [← pow_eq_zero_iff (pow_ne_zero n (NeZero.ne p)), ← map_pow, ← hf, hf0, map_zero, map_zero]
  -- The value of `(1, 0)` at the origin of the first branch would then be `0`.
  have h1 := congrArg (fun b ↦ origin k p b.1) (hc ())
  simp [Algebra.smul_def, algebraMap_eq, Prod.fst_sum, hzero] at h1

end TauCeti.Examples.PerfectNodeChecks
