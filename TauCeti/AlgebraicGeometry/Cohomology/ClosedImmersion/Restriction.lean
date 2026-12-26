/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Edge
public import TauCeti.AlgebraicGeometry.Modules.Pullback.ClosedImmersion
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# The long exact sequence of restriction to a closed subscheme

Let `g : T ⟶ S` be a closed immersion, `M` a sheaf of modules on `S` and `K` the kernel of the
restriction `M ⟶ g_* g^* M` (`AlgebraicGeometry.Scheme.Modules.res`), which is an epimorphism
(`AlgebraicGeometry.Scheme.Modules.epi_pullbackPushforwardAdjunction_unit_app`). The long exact
cohomology sequence of `0 ⟶ K ⟶ M ⟶ g_* g^* M ⟶ 0`, with `Hⁿ(S, g_* g^* M)` identified with
`Hⁿ(T, g^* M)` by the edge map (`AlgebraicGeometry.Scheme.Hom.cohomologyEdge`), is

`⋯ ⟶ Hⁿ(S, K) ⟶ Hⁿ(S, M) --g^*--> Hⁿ(T, g^* M) --δ--> Hⁿ⁺¹(S, K) ⟶ ⋯`,

in which the middle map is pullback on cohomology. The connecting map is
`AlgebraicGeometry.Scheme.Hom.restrictionδ`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.restrictionδ`: the connecting map `Hⁿ(T, g^* M) →+ Hⁿ⁺¹(S, K)`,
  characterized by `AlgebraicGeometry.Scheme.Hom.restrictionδ_cohomologyEdge` and natural in `M`
  (`AlgebraicGeometry.Scheme.Hom.restrictionδ_naturality`);
* `AlgebraicGeometry.Scheme.Hom.exact_cohomologyMap_ι_cohomologyPullback`,
  `AlgebraicGeometry.Scheme.Hom.exact_cohomologyPullback_restrictionδ` and
  `AlgebraicGeometry.Scheme.Hom.exact_restrictionδ_cohomologyMap_ι`: exactness.

## References

* R. Hartshorne, *Algebraic Geometry*, III, Lemma 2.10.
-/

public section

open CategoryTheory
open Limits (kernel)
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {S T : Scheme.{u}} (g : T ⟶ S) [IsClosedImmersion g] (M : S.Modules)

/-- The connecting map `Hⁿ(T, g^* M) →+ Hⁿ⁺¹(S, K)` of the restriction to a closed subscheme, where
`K` is the kernel of `M ⟶ g_* g^* M`. -/
def restrictionδ (n : ℕ) :
    Cohomology ((pullback g).obj M) n →+ Cohomology (kernel (res g M)) (n + 1) :=
  (cohomologyδ (TauCeti.kernelSequence_shortExact (res g M)) n (n + 1) rfl).comp
    (AddEquiv.ofBijective _ (g.cohomologyEdge_bijective_of_isClosedImmersion
      ((pullback g).obj M) n)).symm.toAddMonoidHom

/-- Through the edge map `Hⁿ(S, g_* g^* M) ⟶ Hⁿ(T, g^* M)`, the connecting map of the restriction to
a closed subscheme is the connecting map of `0 ⟶ K ⟶ M ⟶ g_* g^* M ⟶ 0`. -/
@[simp]
lemma restrictionδ_cohomologyEdge (n : ℕ)
    (x : Cohomology ((pushforward g).obj ((pullback g).obj M)) n) :
    g.restrictionδ M n (g.cohomologyEdge _ n x) =
      cohomologyδ (TauCeti.kernelSequence_shortExact (res g M)) n (n + 1) rfl x :=
  congrArg _ (AddEquiv.symm_apply_eq _ |>.2 (AddEquiv.ofBijective_apply _ _ _).symm)

omit [IsClosedImmersion g] in
/-- Pullback to `T` is the map induced by `M ⟶ g_* g^* M` followed by the edge map. -/
private lemma cohomologyEdge_comp_cohomologyMap_res (n : ℕ) :
    ⇑(g.cohomologyPullback M n) =
      ⇑(g.cohomologyEdge ((pullback g).obj M) n) ∘ ⇑(cohomologyMap (res g M) n) :=
  funext fun x ↦ (g.cohomologyEdge_cohomologyMap_res M n x).symm

/-- The long exact sequence of restriction to a closed subscheme is exact at `Hⁿ(S, M)`. -/
theorem exact_cohomologyMap_ι_cohomologyPullback (n : ℕ) :
    Function.Exact (cohomologyMap (kernel.ι (res g M)) n) (g.cohomologyPullback M n) := by
  rw [cohomologyEdge_comp_cohomologyMap_res]
  exact (exact_cohomologyMap_cohomologyMap
    (TauCeti.kernelSequence_shortExact (res g M)) n).comp_injective _
      (g.cohomologyEdge_bijective_of_isClosedImmersion _ n).1 (map_zero _)

/-- The long exact sequence of restriction to a closed subscheme is exact at `Hⁿ(T, g^* M)`. -/
theorem exact_cohomologyPullback_restrictionδ (n : ℕ) :
    Function.Exact (g.cohomologyPullback M n) (g.restrictionδ M n) := by
  intro y
  obtain ⟨x, rfl⟩ := (g.cohomologyEdge_bijective_of_isClosedImmersion _ n).2 y
  rw [restrictionδ_cohomologyEdge, cohomologyEdge_comp_cohomologyMap_res, Set.range_comp,
    (g.cohomologyEdge_bijective_of_isClosedImmersion _ n).1.mem_set_image]
  exact exact_cohomologyMap_cohomologyδ (TauCeti.kernelSequence_shortExact (res g M)) n _ rfl x

/-- The long exact sequence of restriction to a closed subscheme is exact at `Hⁿ⁺¹(S, K)`. -/
theorem exact_restrictionδ_cohomologyMap_ι (n : ℕ) :
    Function.Exact (g.restrictionδ M n) (cohomologyMap (kernel.ι (res g M)) (n + 1)) := by
  intro y
  refine (exact_cohomologyδ_cohomologyMap
    (TauCeti.kernelSequence_shortExact (res g M)) n _ rfl y).trans ?_
  simp only [Set.mem_range (f := g.restrictionδ M n), restrictionδ_cohomologyEdge,
    (g.cohomologyEdge_bijective_of_isClosedImmersion ((pullback g).obj M) n).2.exists]
  exact Set.mem_range

/-- The connecting map of the restriction to a closed subscheme is natural in the sheaf. -/
theorem restrictionδ_naturality {M N : S.Modules} (a : M ⟶ N) (n : ℕ)
    (x : Cohomology ((pullback g).obj M) n) :
    g.restrictionδ N n (cohomologyMap ((pullback g).map a) n x) =
      cohomologyMap (kernel.map (res g M) (res g N) a ((pushforward g).map ((pullback g).map a))
        (res_naturality g a).symm) (n + 1) (g.restrictionδ M n x) := by
  obtain ⟨x, rfl⟩ := (g.cohomologyEdge_bijective_of_isClosedImmersion _ n).2 x
  rw [← cohomologyEdge_naturality, restrictionδ_cohomologyEdge, restrictionδ_cohomologyEdge]
  exact (cohomologyδ_naturality (TauCeti.kernelSequence_shortExact (res g M))
    (TauCeti.kernelSequence_shortExact (res g N))
      { τ₁ := kernel.map _ _ a _ (res_naturality g a).symm
        τ₂ := a
        τ₃ := (pushforward g).map ((pullback g).map a)
        comm₁₂ := kernel.lift_ι _ _ _
        comm₂₃ := res_naturality g a } n _ rfl x).symm

end AlgebraicGeometry.Scheme.Hom
