/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Comp

/-!
# Pullback on cohomology around a commutative square

Pullback on the cohomology `Hⁿ(X, M)` of sheaves of modules
(`AlgebraicGeometry.Scheme.Hom.cohomologyPullback`) is functorial in the morphism of schemes
(`AlgebraicGeometry.Scheme.Hom.cohomologyPullback_comp_apply`). This file deduces that the two ways
of pulling back a class around a commutative square of schemes agree.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.cohomologyMap_comp_apply`: functoriality of `Hⁿ(X, M)` in `M`;
* `AlgebraicGeometry.Scheme.Hom.cohomologyMap_pullbackCongr_cohomologyPullback`: pullback along
  equal morphisms;
* `CategoryTheory.CommSq.cohomologyMap_pullbackCompIsoOfCommSq_cohomologyPullback`: the two ways of
  pulling back around a commutative square agree, up to `t^* r^* M ≅ l^* b^* M`.
-/

public section

open CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme

/-- The map induced on cohomology by a composite of morphisms of sheaves of modules is the
composite of the induced maps. -/
lemma Modules.cohomologyMap_comp_apply {X : Scheme.{u}} {M N P : X.Modules} (a : M ⟶ N)
    (b : N ⟶ P) (n : ℕ) (x : Cohomology M n) :
    cohomologyMap (a ≫ b) n x = cohomologyMap b n (cohomologyMap a n x) := by
  simp only [cohomologyMap_eq, Functor.map_comp]
  exact CategoryTheory.Sheaf.H.map_comp_apply _ _ _

/-- Pullback on cohomology along equal morphisms, through the isomorphism `g^* M ≅ g'^* M`. -/
lemma Hom.cohomologyMap_pullbackCongr_cohomologyPullback {X Y : Scheme.{u}} {g g' : Y ⟶ X}
    (h : g = g') (M : X.Modules) (n : ℕ) (x : Cohomology M n) :
    cohomologyMap ((pullbackCongr h).hom.app M) n (g.cohomologyPullback M n x) =
      g'.cohomologyPullback M n x := by
  subst h
  simp [pullbackCongr]

/-- **Pullback on cohomology around a commutative square** `t ≫ r = l ≫ b`: pulling back along `r`
and then along `t` is pulling back along `b` and then along `l`, through the isomorphism
`t^* r^* M ≅ l^* b^* M`. -/
theorem _root_.CategoryTheory.CommSq.cohomologyMap_pullbackCompIsoOfCommSq_cohomologyPullback
    {X Y W Z : Scheme.{u}} {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z} (sq : CommSq t l r b)
    (M : Z.Modules) (n : ℕ) (x : Cohomology M n) :
    cohomologyMap ((pullbackCompIsoOfCommSq sq).hom.app M) n
        (t.cohomologyPullback _ n (r.cohomologyPullback M n x)) =
      l.cohomologyPullback _ n (b.cohomologyPullback M n x) := by
  rw [pullbackCompIsoOfCommSq_hom_app, Modules.cohomologyMap_comp_apply,
    Modules.cohomologyMap_comp_apply, Hom.cohomologyPullback_comp_apply,
    Hom.cohomologyMap_pullbackCongr_cohomologyPullback, ← Hom.cohomologyPullback_comp_apply,
    ← Modules.cohomologyMap_comp_apply, Iso.hom_inv_id_app, cohomologyMap_id]
  exact AddMonoidHom.id_apply _ _

end AlgebraicGeometry.Scheme
