/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.PrecompositionFiber
import TauCeti.AlgebraicTopology.Quasicategory.VertexContraction

/-!
# Mapping spaces and restriction of corepresentable left fibrations

Let `f : C ⟶ D` be a map of quasicategories and let `q : E ⟶ D` be a left fibration with an initial
vertex `e` over `f x`. If the pullback of `E` along `f` has an initial vertex over `x` which is sent
to `e`, then `f` induces weak homotopy equivalences `Hom(x, y) ⟶ Hom(f x, f y)` for all `y`
(`SSet.rightMappingSpace.isWeakHomotopyEquivalence_map_of_isInitialVertex`). Indeed both sides are
then weakly equivalent to the fibre of `E` over `f y`.
-/

public section

open CategoryTheory Limits Simplicial

universe u

namespace SSet.rightMappingSpace

/-- **Full faithfulness from corepresentability.** Let `q : E ⟶ D` be a left fibration with an
initial vertex over `f x`, whose pullback along a map `f : C ⟶ D` of quasicategories has an initial
vertex over `x` which corresponds to it. Then `f` induces weak homotopy equivalences on the mapping
spaces with source `x`. -/
theorem isWeakHomotopyEquivalence_map_of_isInitialVertex {C D E E' : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {f : C ⟶ D} {q : E ⟶ D} [LeftFibration q] {q' : E' ⟶ C} {g : E' ⟶ E}
    (sq : IsPullback g q' q f) {e' : E' _⦋0⦌} (he' : E'.IsInitialVertex e')
    (he : E.IsInitialVertex (g.app _ e')) {x : C _⦋0⦌} (hx : q'.app _ e' = x) (y : C _⦋0⦌) :
    IsWeakHomotopyEquivalence (map x y f) := by
  have : LeftFibration q' := .of_isPullback sq
  have hx' : q.app _ (g.app _ e') = f.app _ x := by
    rw [← hx]
    exact congr($(sq.w).app _ e')
  -- The map between the pullbacks of the slices.
  let m : pullback q' (sliceModelπ C y) ⟶ pullback q (sliceModelπ D (f.app _ y)) :=
    pullback.map _ _ _ _ g (sliceModelMap y f) f sq.w.symm (sliceModelMap_sliceModelπ y f).symm
  have h₁ : toPair y hx ≫ m = map x y f ≫ toPair (f.app _ y) hx' := by
    apply pullback.hom_ext
    · simp [m, comp_const, const_comp]
    · simp [m]
  -- The isomorphism of the fibres.
  have sq' := (fiber.isPullback q' y).paste_horiz sq
  rw [const_comp] at sq'
  let i := (sq'.isoIsPullback _ _ (fiber.isPullback q (f.app _ y))).hom
  have hi : i ≫ (fiber q (f.app _ y)).ι = (fiber q' y).ι ≫ g :=
    IsPullback.isoIsPullback_hom_fst _ _ _ _
  have hy := sliceModelπ_app_sliceModelVertex y
  have hy' := sliceModelπ_app_sliceModelVertex (f.app _ y)
  have h₂ : fiber.toPairLeft q' (sliceModelπ C y) hy ≫ m =
      i ≫ fiber.toPairLeft q (sliceModelπ D (f.app _ y)) hy' := by
    apply pullback.hom_ext
    · simp [m, hi]
    · simpa [m, comp_const, const_comp] using
        congrArg const (sliceModelMap_app_sliceModelVertex y f)
  have := fiber.isWeakHomotopyEquivalence_toPairLeft q' _ hy (isTerminalVertex_sliceModelVertex y)
  have := fiber.isWeakHomotopyEquivalence_toPairLeft q _ hy'
    (isTerminalVertex_sliceModelVertex (f.app _ y))
  have : IsWeakHomotopyEquivalence (fiber.toPairLeft q' (sliceModelπ C y) hy ≫ m) := by
    rw [h₂]
    infer_instance
  have hm : IsWeakHomotopyEquivalence m := .of_precomp (fiber.toPairLeft q' (sliceModelπ C y) hy) m
  have := isWeakHomotopyEquivalence_toPair y hx he'
  have := isWeakHomotopyEquivalence_toPair (f.app _ y) hx' he
  have : IsWeakHomotopyEquivalence (map x y f ≫ toPair (f.app _ y) hx') := by
    rw [← h₁]
    infer_instance
  exact .of_postcomp _ (toPair (f.app _ y) hx')

end SSet.rightMappingSpace
