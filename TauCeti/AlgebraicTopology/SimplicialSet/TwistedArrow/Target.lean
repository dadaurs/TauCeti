/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.WeaklyContractiblePullback
public import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.Basic

import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
import TauCeti.AlgebraicTopology.Quasicategory.Slice.IdVertex
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.BaseChange
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.LeftFibration
import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.Op

/-!
# The target of a twisted arrow

Let `E` be a quasicategory. The fibre of the target map `twistedArrow E ⟶ E` over `x` is the
opposite of the slice `E_{/x}`, which is weakly contractible. We show that the base change of the
target map along any map from a Kan complex `W` to `E` is a weak homotopy equivalence
(`SSet.twistedArrow.isWeakHomotopyEquivalence_of_isPullback_right`).

This holds because `twistedArrow E` is a left fibration over `Eᵒᵖ ⊗ E`. In general, let
`t : T ⟶ X ⊗ W` be a left fibration, with `W` a Kan complex. If its restrictions to `X × {w}` are
weakly contractible, then `T ⟶ W` is a weak homotopy equivalence
(`SSet.LeftFibration.isWeakHomotopyEquivalence_comp_snd`).

## References

* J. Lurie, *Higher Algebra*, Section 5.2.1.
-/

public section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  SimplexCategory

namespace SSet

/-- Let `t : T ⟶ X ⊗ W` be a left fibration, with `W` a Kan complex. If the restriction of `T` to
`X × {w}` is weakly contractible for every vertex `w` of `W`, then the projection from `T` to `W` is
a weak homotopy equivalence. -/
theorem LeftFibration.isWeakHomotopyEquivalence_comp_snd {T X W : SSet.{u}} [KanComplex W]
    (t : T ⟶ X ⊗ W) [LeftFibration t]
    (h : ∀ w : W _⦋0⦌, IsWeaklyContractible (pullback t (lift (𝟙 X) (const w)))) :
    IsWeakHomotopyEquivalence (t ≫ snd _ _) := by
  refine isWeakHomotopyEquivalence_of_forall_exists_kanComplex _ fun w ↦ ?_
  -- Base change along the path space of `W` over `w`.
  let P := slice (const w : Δ[0] ⟶ W)
  let φ : P ⟶ W := slice.π _
  let e : P _⦋0⦌ := slice.idVertex w
  have he : φ.app _ e = w := slice.π_app_idVertex w
  have he' : P.IsTerminalVertex e := slice.isTerminalVertex_idVertex w
  refine ⟨P, φ, e, RightFibration.fibration_of_kanComplex φ, he'.isWeaklyContractible, he, ?_⟩
  let t' : pullback φ (t ≫ snd _ _) ⟶ X ⊗ P :=
    lift (pullback.snd _ _ ≫ t ≫ fst _ _) (pullback.fst _ _)
  have sq : IsPullback (pullback.snd φ (t ≫ snd _ _)) t' t (X ◁ φ) := by
    have hw := pullback.condition (f := φ) (g := t ≫ snd _ _)
    refine ⟨⟨by ext1 <;> simp [t', hw]⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ pullback.lift (s.snd ≫ snd _ _) s.fst
        (by simpa using (s.condition =≫ snd _ _).symm)) (fun s ↦ by simp) (fun s ↦ ?_)
      fun s m h₁ h₂ ↦ ?_⟩⟩
    · ext1
      · simpa [t'] using s.condition =≫ fst _ _
      · simp [t']
    · ext1
      · simpa [t'] using h₂ =≫ snd _ _
      · simpa using h₁
  have : LeftFibration t' := .of_isPullback sq
  -- The restriction to `X × {e}` is right anodyne.
  let j : X ⟶ X ⊗ P := lift (𝟙 X) (const e)
  have hj : rightAnodyneExtensions j := by
    have hj' : j = (ρ_ X).inv ≫ X ◁ (stdSimplex.isTerminalObj₀.uniqueUpToIso
        (isTerminalTensorUnit)).inv ≫ X ◁ (const e : Δ[0] ⟶ P) := by
      ext1 <;> simp [j, comp_const]
    rw [hj', MorphismProperty.cancel_left_of_respectsIso rightAnodyneExtensions,
      MorphismProperty.cancel_left_of_respectsIso rightAnodyneExtensions]
    exact he'.rightAnodyneExtensions_const.whiskerLeft X
  have sq' := IsPullback.of_hasPullback j t'
  have hj'' := (rightAnodyneExtensions_le_anodyneExtensions _
    (hj.of_isPullback sq')).isWeakHomotopyEquivalence
  refine (@isWeaklyContractible_iff_of_isWeakHomotopyEquivalence _ _ _ hj'').1 ?_
  have hj₂ : j ≫ X ◁ φ = lift (𝟙 X) (const w) := by
    ext1 <;> simp [j, const_comp, he]
  have sq₂ := sq'.flip.paste_horiz sq
  rw [hj₂] at sq₂
  have := h w
  exact .of_iso (sq₂.isoIsPullback _ _ (IsPullback.of_hasPullback _ _)).symm

namespace twistedArrow

variable {E : SSet.{u}} [Quasicategory E]

/-- The restriction of `twistedArrow E` to `Eᵒᵖ × {x}` is weakly contractible, since the identity of
`x` is an initial vertex. -/
lemma isWeaklyContractible_of_isPullback_right {x : E _⦋0⦌} {F : SSet.{u}} {g : F ⟶ twistedArrow E}
    {q : F ⟶ E.op} (sq : IsPullback g q (proj E) (lift (𝟙 E.op) (const x))) :
    IsWeaklyContractible F := by
  let i : (twistedArrow E) _⦋0⦌ := objEquiv.symm (E.σ 0 x)
  have h (f : ⦋0⦌ ⟶ ⦋1⦌) : E.map f.op (E.σ 0 x) = x := by
    refine (map_comp_op f (SimplexCategory.σ 0) x).symm.trans ?_
    rw [Subsingleton.elim (f ≫ SimplexCategory.σ 0) (𝟙 _), op_id]
    exact Functor.map_id_apply E (op ⦋0⦌) x
  have hi : (proj E).app _ i =
      (lift (𝟙 E.op) (const x) : E.op ⟶ E.op ⊗ E).app _ (opObjEquiv.symm x) :=
    Prod.ext (h _) ((h _).trans
      (congrArg Prod.snd (lift_id_const_app_zero x (opObjEquiv.symm x))).symm)
  obtain ⟨(e : F _⦋0⦌), he, -⟩ := ((Limits.Types.isPullback_iff _ _ _ _).1
    (sq.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))).2.2 i (opObjEquiv.symm x) hi
  exact (isInitialVertex_of_isPullback_right sq (congrArg objEquiv he)).isWeaklyContractible

/-- **The target map of twisted arrows**: its base change along a map from a Kan complex to the
quasicategory `E` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_of_isPullback_right {T W : SSet.{u}} [KanComplex W]
    {g : T ⟶ twistedArrow E} {q : T ⟶ W} {f : W ⟶ E} (sq : IsPullback g q (right E) f) :
    IsWeakHomotopyEquivalence q := by
  let t : T ⟶ E.op ⊗ W := lift (g ≫ left E) q
  have sq' : IsPullback g t (proj E) (E.op ◁ f) := by
    refine ⟨⟨by ext1 <;> simp [t, sq.w]⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ sq.lift s.fst (s.snd ≫ snd _ _) (by simpa using s.condition =≫ snd _ _))
      (fun s ↦ by simp) (fun s ↦ ?_) fun s m h₁ h₂ ↦ ?_⟩⟩
    · ext1
      · simpa [t] using s.condition =≫ fst _ _
      · simp [t]
    · refine sq.hom_ext (by simpa using h₁) ?_
      simpa [t] using h₂ =≫ snd _ _
  have : LeftFibration t := .of_isPullback sq'
  have := LeftFibration.isWeakHomotopyEquivalence_comp_snd t fun w ↦ by
    have h : lift (𝟙 E.op) (const w) ≫ E.op ◁ f = lift (𝟙 E.op) (const (f.app _ w)) := by
      ext1 <;> simp [const_comp]
    have sq₂ := (IsPullback.of_hasPullback t (lift (𝟙 E.op) (const w))).paste_horiz sq'
    rw [h] at sq₂
    exact isWeaklyContractible_of_isPullback_right sq₂
  simpa [t] using this

end twistedArrow

end SSet
