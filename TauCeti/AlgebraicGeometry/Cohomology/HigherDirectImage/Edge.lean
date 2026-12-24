/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Unit
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.AbelianSheaf
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.ClosedImmersion
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Square
import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge.Basic

/-!
# The edge map from the cohomology of a direct image

Let `g : T ⟶ S` be a morphism of schemes and `N` a sheaf of modules on `T`. The edge map

`g.cohomologyEdge N n : Hⁿ(S, g_* N) →+ Hⁿ(T, N)`

is pullback along `g` followed by the counit `g^* g_* N ⟶ N`. It is the edge map of the Leray
spectral sequence of the underlying abelian sheaf (`CategoryTheory.Sheaf.H.lerayEdge`), so it is
bijective when the higher direct images of `N` vanish
(`AlgebraicGeometry.Scheme.Hom.cohomologyEdge_bijective`), for instance for a closed immersion
(`AlgebraicGeometry.Scheme.Hom.cohomologyEdge_bijective_of_isClosedImmersion`). Unlike
`TauCeti.AlgebraicGeometry.cohomologyPushforwardIso`, it is expressed by pullback on cohomology,
which makes its compatibilities with pullback formal.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.cohomologyEdge`: the edge map;
* `AlgebraicGeometry.Scheme.Hom.cohomologyEdge_naturality`: naturality in `N`;
* `AlgebraicGeometry.Scheme.Hom.cohomologyEdge_cohomologyMap`: the edge map after the map induced
  by `φ : M ⟶ g_* N` is pullback followed by the adjoint `g^* M ⟶ N` of `φ`;
* `AlgebraicGeometry.Scheme.Hom.cohomologyEdge_cohomologyMap_res`: for the restriction
  `M ⟶ g_* g^* M` this is pullback on cohomology;
* `AlgebraicGeometry.Scheme.Hom.cohomologyEdge_bijective`: bijectivity when `R^{n+1} g_* N = 0`
  for all `n`.

## References

* [The Stacks Project, Section 21.14](https://stacks.math.columbia.edu/tag/072X).
-/

public section

open CategoryTheory TopologicalSpace
open Limits (IsZero)
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {S T : Scheme.{u}} (g : T ⟶ S)

/-- The edge map `Hⁿ(S, g_* N) →+ Hⁿ(T, N)`: pullback along `g` followed by the map induced by the
counit `g^* g_* N ⟶ N`. -/
def cohomologyEdge (N : T.Modules) (n : ℕ) :
    Cohomology ((pushforward g).obj N) n →+ Cohomology N n :=
  (cohomologyMap ((pullbackPushforwardAdjunction g).counit.app N) n).comp
    (g.cohomologyPullback _ n)

/-- The edge map is pullback followed by the map induced by the counit. -/
lemma cohomologyEdge_apply (N : T.Modules) (n : ℕ)
    (x : Cohomology ((pushforward g).obj N) n) :
    g.cohomologyEdge N n x = cohomologyMap ((pullbackPushforwardAdjunction g).counit.app N) n
      (g.cohomologyPullback _ n x) :=
  (rfl)

/-- The edge map is natural in the sheaf of modules. -/
theorem cohomologyEdge_naturality {N N' : T.Modules} (a : N ⟶ N') (n : ℕ)
    (x : Cohomology ((pushforward g).obj N) n) :
    g.cohomologyEdge N' n (cohomologyMap ((pushforward g).map a) n x) =
      cohomologyMap a n (g.cohomologyEdge N n x) := by
  rw [cohomologyEdge_apply, cohomologyEdge_apply, g.cohomologyPullback_cohomologyMap,
    ← cohomologyMap_comp_apply, ← cohomologyMap_comp_apply]
  exact congrArg (cohomologyMap · n _) ((pullbackPushforwardAdjunction g).counit.naturality a)

/-- The edge map after the map induced by `φ : M ⟶ g_* N` is pullback along `g` followed by the
map induced by the adjoint `g^* M ⟶ N` of `φ`. -/
theorem cohomologyEdge_cohomologyMap {M : S.Modules} {N : T.Modules}
    (φ : M ⟶ (pushforward g).obj N) (n : ℕ) (x : Cohomology M n) :
    g.cohomologyEdge N n (cohomologyMap φ n x) =
      cohomologyMap (((pullbackPushforwardAdjunction g).homEquiv _ _).symm φ) n
        (g.cohomologyPullback M n x) := by
  rw [cohomologyEdge_apply, g.cohomologyPullback_cohomologyMap, ← cohomologyMap_comp_apply,
    Adjunction.homEquiv_counit]

/-- The edge map after the map induced by the restriction `M ⟶ g_* g^* M` is pullback along `g`. -/
@[simp]
theorem cohomologyEdge_cohomologyMap_res (M : S.Modules) (n : ℕ) (x : Cohomology M n) :
    g.cohomologyEdge ((pullback g).obj M) n (cohomologyMap (res g M) n x) =
      g.cohomologyPullback M n x := by
  have h : ((pullbackPushforwardAdjunction g).homEquiv _ _).symm (res g M) = 𝟙 _ :=
    (Equiv.symm_apply_eq _).2 (Adjunction.homEquiv_id _ _).symm
  rw [cohomologyEdge_cohomologyMap, h]
  exact DFunLike.congr_fun (cohomologyMap_id ((pullback g).obj M) n) _

/-- The comparison `g⁻¹ g_* N ⟶ g^* g_* N` followed by the counit of `g^* ⊣ g_*` for sheaves of
modules is the counit `g⁻¹ g_* N ⟶ N` for abelian sheaves. -/
theorem toSheafPullbackComparison_comp_counit (N : T.Modules) :
    g.toSheafPullbackComparison.app ((pushforward g).obj N) ≫
      (toSheaf T).map ((pullbackPushforwardAdjunction g).counit.app N) =
      ((Opens.map g.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology S) (Opens.grothendieckTopology T)).counit.app
          ((toSheaf T).obj N) := by
  let adj := (Opens.map g.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology S) (Opens.grothendieckTopology T)
  refine (adj.homEquiv _ _).injective ?_
  refine (adj.homEquiv_unit _ _ _).trans (Eq.trans ?_ ((adj.homEquiv_unit _ _ _).trans
    (adj.right_triangle_components ((toSheaf T).obj N))).symm)
  rw [Functor.map_comp]
  -- The abelian pushforward of the sheaf underlying `N` is the sheaf underlying `g_* N` only by
  -- unfolding, so the triangle identity for `g^* ⊣ g_*` is applied by `Eq.trans`.
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (g.toSheafPullbackComparison_unit ((pushforward g).obj N)).symm).trans ?_)
  exact ((toSheaf S).map_comp _ _).symm.trans ((congrArg (toSheaf S).map
    ((pullbackPushforwardAdjunction g).right_triangle_components N)).trans
      ((toSheaf S).map_id _))

/-- **Leray acyclicity for sheaves of modules.** If the higher direct images of `N` along `g`
vanish, then the edge map `Hⁿ(S, g_* N) →+ Hⁿ(T, N)` is bijective in every degree. -/
theorem cohomologyEdge_bijective (N : T.Modules)
    (hN : ∀ n : ℕ, IsZero ((g.higherDirectImage (n + 1)).obj N)) (n : ℕ) :
    Function.Bijective (g.cohomologyEdge N n) := by
  have h := CategoryTheory.Sheaf.H.lerayEdge_sheafAdjunctionContinuous_bijective
    (Opens.map g.base) (J := Opens.grothendieckTopology S) (K := Opens.grothendieckTopology T)
    (fun m ↦ (g.isZero_sheafHigherDirectImage_toSheaf_iff N (m + 1)).2 (hN m)) n
  refine (congrArg Function.Bijective (funext fun x ↦ ?_)).mpr h
  rw [cohomologyEdge_apply, cohomologyPullback_apply, cohomologyMap_eq]
  refine ((CategoryTheory.Sheaf.H.map_comp_apply _ _ _).symm.trans ?_).trans
    (CategoryTheory.Sheaf.H.lerayEdge_apply _ _ _).symm
  exact congrArg (fun φ ↦ CategoryTheory.Sheaf.H.map φ n _)
    (g.toSheafPullbackComparison_comp_counit N)

/-- For a closed immersion the edge map `Hⁿ(S, g_* N) →+ Hⁿ(T, N)` is bijective. -/
theorem cohomologyEdge_bijective_of_isClosedImmersion [IsClosedImmersion g] (N : T.Modules)
    (n : ℕ) : Function.Bijective (g.cohomologyEdge N n) :=
  g.cohomologyEdge_bijective N (g.isZero_higherDirectImage_succ_of_isClosedImmersion N) n

end AlgebraicGeometry.Scheme.Hom
