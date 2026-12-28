/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.PushforwardHypotheses
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ExceptionalPushforwardAction
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.UnfurlingFiber
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.LocallyCartesian
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PullbackFamily
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardInvariance
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ExceptionalPushforward
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Quasicategory
import TauCeti.AlgebraicTopology.Quasicategory.Limit.PullbackEquivalence

/-!
# The coCartesian fibration dual to a Cartesian fibration

A Cartesian fibration `p : X ⟶ C` classifies a contravariant functor `c ↦ D(c)` on `C`. The dual
coCartesian fibration of Barwick, Glasman and Nardin is a fibration over `C.op` which classifies the
same functor: its fibre over `c` is equivalent to the fibre of `p`, and not to the opposite of the
fibre, as it would be for the opposite of `p`. It is the unfurling of `p` along the map
`Tw(C.op) ⟶ C` which sends an edge to its target in `C.op`, that is to its source in `C`.

For a geometric setup `(C, I)`, it is the restriction of the unfurling of `p` over the
correspondences to the reversed edges of `C`.

## Main definitions

* `SSet.coCartesianDual p` and `SSet.coCartesianDual.proj p`: the dual fibration.

## Main statements

* `SSet.coCartesianDual.isPullback_proj`: it is the restriction of the unfurling along
  `SSet.corr.contravariant`.
* `SSet.coCartesianDual.coCartesianFibration_proj`: it is a coCartesian fibration.
* `SSet.coCartesianDual.isPushforward_proj`: its pushforward functors are the pullback functors
  of `p`.

## References

* C. Barwick, S. Glasman, D. Nardin, *Dualizing cartesian and cocartesian fibrations*, Theory Appl.
  Categ. 33 (2018).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace SSet

open corr

variable {X C : SSet.{u}}

variable (C) in
/-- The map on twisted arrows which sends an edge of `C.op` to its source in `C`. -/
def twistedArrowOpToBase : twistedArrow.obj C.op ⟶ C :=
  ofDiagrams (fun n s ↦ upper n ≫ yonedaEquiv.symm (opObjEquiv s)) fun m n f x ↦ by
    change upper _ ≫ yonedaEquiv.symm (C.map (SimplexCategory.rev.map f).op (opObjEquiv x)) = _
    rw [shape_map_upper_assoc, yonedaEquiv_symm_naturality_left]
    rfl

/-- The coCartesian fibration over `C.op` which classifies the same functor as the Cartesian
fibration `p : X ⟶ C`. -/
abbrev coCartesianDual (p : X ⟶ C) : SSet.{u} := unfurling p (twistedArrowOpToBase C)

namespace coCartesianDual

/-- The projection of the dual fibration. -/
abbrev proj (p : X ⟶ C) : coCartesianDual p ⟶ C.op := unfurling.proj p (twistedArrowOpToBase C)

/-- The base point of a vertex of `C.op`. -/
lemma base_twistedArrowOpToBase (c : C _⦋0⦌) :
    base (twistedArrowOpToBase C) (opObjEquiv.symm c) = c := by
  rw [base, twistedArrowOpToBase, diagram_ofDiagrams, Equiv.apply_symm_apply]
  refine Eq.trans ?_ (yonedaEquiv.apply_symm_apply c)
  apply congrArg ((yonedaEquiv.symm c).app (op ⦋0⦌))
  exact stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

variable [Quasicategory C] {I : Set (C _⦋1⦌)} (hI : IsGeometricSetup C I)

/-- The equivalence from a fibre of `p` to the fibre of its dual. -/
def fiberMap (p : X ⟶ C) [InnerFibration p] (c : C _⦋0⦌) :
    (fiber p c : SSet) ⟶ (fiber (proj p) (opObjEquiv.symm c) : SSet) :=
  unfurling.fiberMapOfEq p _ (base_twistedArrowOpToBase c)

/-- The map from the dual fibration to the unfurling over the correspondences. -/
def toUnfurl (p : X ⟶ C) : coCartesianDual p ⟶ unfurl p I :=
  unfurling.map p (toTwistedArrow (𝟙 (corr C I))) (contravariant hI)

/-- The dual fibration is the restriction of the unfurling to the reversed edges. -/
theorem isPullback_proj (p : X ⟶ C) :
    IsPullback (toUnfurl hI p) (proj p) (unfurlProj p I) (contravariant hI) :=
  unfurling.isPullback_map p (toTwistedArrow (𝟙 (corr C I))) (contravariant hI)

/-- The equivalences from the fibres of `p` to those of its dual and of its unfurling are
compatible. -/
lemma fiberMap_ι_toUnfurl (p : X ⟶ C) [InnerFibration p] (c : C _⦋0⦌) :
    fiberMap p c ≫ (fiber (proj p) _).ι ≫ toUnfurl hI p =
      unfurlFiberMap p hI c ≫ (fiber (unfurlProj p I) _).ι := by
  rw [← Category.assoc]
  refine unfurling.hom_ext ?_ ?_
  · rw [Category.assoc, (isPullback_proj hI p).w, Category.assoc, Category.assoc,
      fiber.ι_comp, reassoc_of% fiber.ι_comp (proj p), comp_const, const_comp, comp_const]
    exact congrArg const ((objEquiv hI).injective ((obj_contravariant hI _).trans (by simp)))
  · rw [twistedArrow.map_comp, Category.assoc]
    refine (congrArg (_ ≫ ·) (unfurling.twistedArrow_map_map_toTotal (p := p)
      (g := toTwistedArrow (𝟙 (corr C I))) (contravariant hI))).trans ?_
    exact (unfurling.twistedArrow_map_fiberMapOfEq_toTotal (base_twistedArrowOpToBase c)).trans
      (twistedArrow_map_unfurlFiberMap_toTotal p hI c).symm

/-- Pullback of families along an edge of `C.op` is the same for the dual fibration and for the
unfurling over the correspondences. -/
theorem isPullbackFamily_unfurlProj {p : X ⟶ C} [CoCartesianFibration (unfurlProj p I)]
    {A : SSet.{u}} {f : C.op _⦋1⦌} {u v : A ⟶ coCartesianDual p}
    (h : IsPullbackFamily (proj p) f u v) :
    IsPullbackFamily (unfurlProj p I) ((contravariant hI).app _ f) (u ≫ toUnfurl hI p)
      (v ≫ toUnfurl hI p) := by
  have := quasicategory hI
  have sq := isPullback_proj hI p
  have := CoCartesianFibration.of_isPullback sq
  obtain ⟨H, hH, hc⟩ := h
  refine ⟨H.postcomp (toUnfurl hI p), ?_, fun a ↦ ?_⟩
  · rw [Homotopy.postcomp_h, Category.assoc, sq.w, reassoc_of% hH, yonedaEquiv_symm_comp]
  · rw [Homotopy.component_postcomp]
    exact (Edge.isCartesian_map_iff_of_isPullback sq _).2 (hc a)

end coCartesianDual

/-- The equivalences have coCartesian lifts, and pushforward along them commutes with base
change. -/
theorem hasExceptionalPushforward_core [Quasicategory C] (p : X ⟶ C) [CartesianFibration p] :
    HasExceptionalPushforward p (C.core.obj (op ⦋1⦌)) where
  exists_isCoCartesian_lift e he x hx := by
    subst hx
    obtain ⟨y, f, hf, h⟩ := CategoricalFibration.exists_isEquivalence_lift (p := p) x e
      ((Edge.edge_mem_core_iff e).1 he)
    exact ⟨y, f, h, hf.isCoCartesian p⟩
  baseChange {σ} hσ h τ hτ hc h₀ := by
    have h₁ := (Edge.edge_mem_core_iff _).1 h
    have hσ' : ∀ i, (square.edgeFst σ i).IsEquivalence := by
      intro i
      fin_cases i
      · exact (square.isPullbackSquare_iff_isEquivalence σ h₁).1 hσ
      · exact h₁
    have he (i) : (square.edgeFst τ i).IsEquivalence :=
      (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map _ p).2 ⟨hc i,
        (Edge.isEquivalence_iff_of_edge_eq (by
          rw [Edge.map_edge, square.edgeFst_edge, square.edgeFst_edge, ← hτ,
            ← yonedaEquiv_comp, Category.assoc])).2 (hσ' i)⟩
    have := square.isCartesian_edgeFst_iff (q := p) (σ := (β_ _ _).hom ≫ τ) fun i ↦
      (Edge.isEquivalence_iff_of_edge_eq (square.edgeSnd_flip_edge τ i)).2 (he i)
    exact (this.2 (h₀.of_edge_eq (square.edgeFst_flip_edge τ 0).symm)).of_edge_eq
      (square.edgeFst_flip_edge τ 1)

/-- **The dual of a Cartesian fibration is a coCartesian fibration.** -/
instance coCartesianDual.coCartesianFibration_proj [Quasicategory C] (p : X ⟶ C)
    [CartesianFibration p] : CoCartesianFibration (coCartesianDual.proj p) :=
  have := (hasExceptionalPushforward_core p).coCartesianFibration_unfurlProj
  .of_isPullback (isPullback_proj isGeometricSetup_core p)

/-- **Pullback along `f` in a Cartesian fibration is pushforward along the reversed edge in its
dual.** -/
theorem coCartesianDual.isPushforward_proj [Quasicategory C] {p : X ⟶ C} [CartesianFibration p]
    {A : SSet.{u}} (f : C _⦋1⦌) {u : A ⟶ (fiber p (C.δ 1 f) : SSet)}
    {v : A ⟶ (fiber p (C.δ 0 f) : SSet)}
    (h : IsPullbackFamily p f (u ≫ (fiber p _).ι) (v ≫ (fiber p _).ι)) :
    IsPushforward (coCartesianDual.proj p) (opObjEquiv.symm f)
      (v ≫ coCartesianDual.fiberMap p _ ≫ (fiber _ _).ι)
      (u ≫ coCartesianDual.fiberMap p _ ≫ (fiber _ _).ι) := by
  refine .of_isPullback (isPullback_proj isGeometricSetup_core p) ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, fiber.ι_comp, comp_const, comp_const, op_δ,
      Equiv.apply_symm_apply]
    rfl
  · rw [Category.assoc, Category.assoc, fiber.ι_comp, comp_const, comp_const, op_δ,
      Equiv.apply_symm_apply]
    rfl
  · simp only [Category.assoc, fiberMap_ι_toUnfurl]
    exact (hasExceptionalPushforward_core p).isPushforward_contravariantEdge
      isGeometricSetup_core f h

end SSet
