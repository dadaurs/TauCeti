/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Affine.Automorphisms
public import TauCeti.Examples.RingTheory.Flat.Amitsur.PerfectNode
import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Units
import TauCeti.RingTheory.Flat.Amitsur.Units
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.VCoverDescent

/-!
# Checks: units and automorphisms of the trivial line bundle on the perfected node

Let `k` be a field of characteristic `p`, let `A` be the perfection of the node `k[x, y] / (x y)`
and let `B = k[x]_perf × k[y]_perf` be the product of the perfections of its two branches. The
normalization `Spec B ⟶ Spec A` is a v-cover which is not flat
(`TauCeti.Examples.PerfectNodeChecks.isVCover_restrict`). Nevertheless the automorphisms of the
structure sheaf descend along it, and descent computes the group of units of `A` as an equalizer: a
unit of `B` is a pair of units on the two branches, its two pullbacks to `B ⊗[A] B` agree if and
only if the two units have the same value at the origin, and these pairs are the units of `A`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (i) in degree zero and Corollary 4.4, both for Witt vectors of length one.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct AlgebraicGeometry
  AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

namespace TauCeti.Examples.PerfectNodeChecks

universe u

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The two pullbacks to `B ⊗[A] B` of a pair of functions on the two branches agree if and only if
the two functions have the same value at the origin. -/
theorem tmul_one_eq_one_tmul_iff (b : PerfectLine k p × PerfectLine k p) :
    b ⊗ₜ[PerfectNode k p] (1 : PerfectLine k p × PerfectLine k p) = 1 ⊗ₜ b ↔
      origin k p b.1 = origin k p b.2 := by
  have := isReduced_of_perfectRing (PerfectLine k p × PerfectLine k p) p
  rw [← mem_range_restrict_iff, ← sub_eq_zero,
    ← Algebra.TensorProduct.includeLeftSubRight_apply]
  -- `restrict` is the structure map of the algebra, so its range is that of `algebraMap`.
  exact (isVCover_restrict k p).isEffective_of_perfectRing p (CharP.cast_eq_zero _ p) b

/-- **The units of the perfected node.** A pair of units `u` and `v` on the two branches comes from
a unit on the perfected node, which is then unique, if and only if `u` and `v` have the same value
at the origin. -/
theorem existsUnique_units_restrict_eq_iff (u v : (PerfectLine k p)ˣ) :
    (∃! a : (PerfectNode k p)ˣ, restrict k p a = (↑u, ↑v)) ↔
      origin k p (u : PerfectLine k p) = origin k p (v : PerfectLine k p) := by
  have := isReduced_of_perfectRing (PerfectLine k p × PerfectLine k p) p
  rw [← tmul_one_eq_one_tmul_iff k p (↑u, ↑v)]
  -- `restrict` is the structure map of the algebra, and `(u, v)` is a unit of the product.
  exact (existsUnique_congr fun a ↦ Units.ext_iff.symm).trans
    ((isVCover_restrict k p).existsUnique_unitsMap_algebraMap_eq_iff_of_perfectRing p
      (CharP.cast_eq_zero _ p) (MulEquiv.prodUnits.symm (u, v)))

/-- **Descent of automorphisms of the trivial line bundle along the normalization of the perfected
node.** The automorphism of the structure sheaf of the normalization given by a pair of units `u`
and `v` on the two branches is the pullback of an automorphism of the structure sheaf of the
perfected node, which is then unique, if and only if `u` and `v` have the same value at the
origin. -/
example (u v : (PerfectLine k p)ˣ) :
    (∃! a : Aut (𝟙_ (Spec (.of (PerfectNode k p))).Modules),
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap (PerfectNode k p)
        (PerfectLine k p × PerfectLine k p))))).mapAut _ a =
          unitsMulEquivAut (R := .of (PerfectLine k p × PerfectLine k p)) _
            (MulEquiv.prodUnits.symm (u, v))) ↔
      origin k p (u : PerfectLine k p) = origin k p (v : PerfectLine k p) := by
  have := isReduced_of_perfectRing (PerfectLine k p × PerfectLine k p) p
  rw [(isVCover_restrict k p).existsUnique_mapAut_pullback_eq_iff p (CharP.cast_eq_zero _ p)]
  exact tmul_one_eq_one_tmul_iff k p (↑u, ↑v)

end TauCeti.Examples.PerfectNodeChecks
