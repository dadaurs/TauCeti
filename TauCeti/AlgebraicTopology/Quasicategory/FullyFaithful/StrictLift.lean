/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence

/-!
# Strict lifts along fully faithful functors

Let `f : X ⟶ Y` be a functor of quasicategories which induces weak homotopy equivalences of right
mapping spaces. The path fibration `SSet.pathTarget f` of `f` consists of the pairs of an object `x`
of `X` and an equivalence `f x ⟶ y`. Its projection to `X` is a trivial fibration, whose composite
with `f` is naturally equivalent to `pathTarget f`. The functor `pathTarget f` lifts strictly
against every monomorphism `K ⟶ L`, provided that the vertices of `L` are sent to its image.

## Main results

* `SSet.exists_lift_of_isWeakHomotopyEquivalence_rightMappingSpace_map`
* `SSet.exists_lift_pathTarget`
* `SSet.exists_homotopy_pathTarget`

## References

* J. Lurie, *Higher Topos Theory*, §1.2.10 and §2.3.3.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Simplicial Opposite

universe u

namespace SSet

variable {X Y : SSet.{u}} [Y.Quasicategory]

/-- An inner fibration `p` that induces weak homotopy equivalences of right mapping spaces lifts
strictly against every monomorphism `K ⟶ L`, provided that the vertices of `L` are sent to the
image of `p`. -/
theorem exists_lift_of_isWeakHomotopyEquivalence_rightMappingSpace_map (p : X ⟶ Y)
    [InnerFibration p] (h : ∀ x y : X _⦋0⦌, IsWeakHomotopyEquivalence (rightMappingSpace.map x y p))
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i] {a : K ⟶ X} {b : L ⟶ Y} (hab : a ≫ p = i ≫ b)
    (hb : ∀ v : L _⦋0⦌, ∃ x, p.app _ x = b.app _ v) : ∃ l : L ⟶ X, i ≫ l = a ∧ l ≫ p = b := by
  let R : Y.Subcomplex := Y.fullEnhancedSubcategory fun y ↦ ∃ x, p.app _ x = y
  let p' : X ⟶ R := Subcomplex.lift p
    ((range_le_fullEnhancedSubcategory_iff _ p).2 fun x ↦ ⟨x, rfl⟩)
  let b' : L ⟶ R := Subcomplex.lift b ((range_le_fullEnhancedSubcategory_iff _ b).2 hb)
  have hp' : p' ≫ R.ι = p := Subcomplex.lift_ι _ _
  have hb' : b' ≫ R.ι = b := Subcomplex.lift_ι _ _
  have : InnerFibration p' := by
    refine ⟨?_⟩
    intro A B j hj
    refine ⟨fun {t s} sq ↦ ?_⟩
    have : HasLiftingProperty j p := InnerFibration.mem (q := p) _ hj
    have sq' : CommSq t j p (s ≫ R.ι) := ⟨by rw [← hp', ← Category.assoc, sq.w, Category.assoc]⟩
    refine ⟨⟨⟨sq'.lift, sq'.fac_left, ?_⟩⟩⟩
    rw [← cancel_mono R.ι, Category.assoc, hp', sq'.fac_right]
  have hp'' : (monomorphisms SSet.{u}).rlp p' := by
    refine rlp_monomorphisms_of_isWeakHomotopyEquivalence_rightMappingSpace_map _ (fun x y ↦ ?_) ?_
    · have := h x y
      rw [← hp', rightMappingSpace.map_comp] at this
      have := rightMappingSpace.isIso_map_fullEnhancedSubcategory_ι _ (p'.app _ x) (p'.app _ y)
      exact .of_postcomp _ (rightMappingSpace.map (p'.app _ x) (p'.app _ y) R.ι)
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 hy
      exact ⟨x, Subtype.ext hx⟩
  have := hp'' i (monomorphisms.infer_property i)
  have sq : CommSq a i p' b' :=
    ⟨by rw [← cancel_mono R.ι, Category.assoc, hp', Category.assoc, hb', hab]⟩
  exact ⟨sq.lift, sq.fac_left, by rw [← hp', ← Category.assoc, sq.fac_right, hb']⟩

variable [X.Quasicategory] (f : X ⟶ Y)

/-- **Strict lifts along the path fibration of a fully faithful functor.** -/
theorem exists_lift_pathTarget
    (h : ∀ x y : X _⦋0⦌, IsWeakHomotopyEquivalence (rightMappingSpace.map x y f))
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i] {a : K ⟶ pullback f (isomSource Y)} {b : L ⟶ Y}
    (hab : a ≫ pathTarget f = i ≫ b) (hb : ∀ v : L _⦋0⦌, ∃ x, (pathTarget f).app _ x = b.app _ v) :
    ∃ l : L ⟶ pullback f (isomSource Y), i ≫ l = a ∧ l ≫ pathTarget f = b :=
  exists_lift_of_isWeakHomotopyEquivalence_rightMappingSpace_map _
    (fun x y ↦ isWeakHomotopyEquivalence_map_pathTarget f x y (h _ _)) i hab hb

omit [X.Quasicategory] in
/-- The projection of the path fibration of `f` to the source of `f` is a trivial fibration. -/
theorem rlp_pathSource :
    (monomorphisms SSet.{u}).rlp (pullback.fst f (isomSource Y)) :=
  MorphismProperty.pullback_fst _ _ (isom.rlp_evalAt (C := Y) 0)

omit [X.Quasicategory] [Y.Quasicategory] in
/-- The path fibration of `f` is naturally equivalent to the composite of its projection to the
source of `f` with `f`. -/
theorem exists_homotopy_pathTarget :
    ∃ H : Homotopy (pullback.fst f (isomSource Y) ≫ f) (pathTarget f),
      ∀ z, (H.component z).IsEquivalence := by
  let k : pullback f (isomSource Y) ⟶ (ihom Δ[1]).obj Y := pullback.snd _ _ ≫ (isom Y).ι
  have hk (z) : yonedaEquiv (lift (const z) (𝟙 Δ[1]) ≫ (β_ _ _).hom ≫ MonoidalClosed.uncurry k) =
      (ihomObj₀Equiv _ _ (k.app _ z)).app _ (stdSimplex.edge 1 0 1 (Fin.zero_le _)) := by
    have h : stdSimplex.edge 1 0 1 (Fin.zero_le _) = yonedaEquiv (𝟙 Δ[1]) := by
      ext i
      fin_cases i <;> rfl
    rw [h, ← yonedaEquiv_comp, Category.id_comp, ihomObj₀Equiv_app, lift_braiding_hom_assoc]
  have hι (i : Fin 2) : lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm i)) ≫ (β_ _ _).hom ≫
      MonoidalClosed.uncurry k = k ≫ evalAt (stdSimplex.obj₀Equiv.symm i) Y := by
    rw [lift_braiding_hom_assoc, ← curry_evalAt, curry_uncurry]
  refine ⟨.mk' ((β_ _ _).hom ≫ MonoidalClosed.uncurry k) ?_ ?_, fun z ↦ ?_⟩
  · exact (hι 0).trans ((Category.assoc _ _ _).trans pullback.condition.symm)
  · exact (hι 1).trans (Category.assoc _ _ _)
  · refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
      ((mem_isom_obj_zero_iff _).1 (((pullback.snd f (isomSource Y)).app _ z).property))
    rw [Homotopy.component_edge]
    exact (hk z).symm

end SSet
