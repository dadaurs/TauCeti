/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.TwoVariableAdjunction
public import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceFrom
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.ULift
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.ULift

/-!
# Adjunctions in two variables between quasicategories of any size

Let `F : X × N ⟶ D` and `G : Nᵒᵖ × D ⟶ X` be functors of quasicategories. We say that `G` is right
adjoint to `F` in the first variable (`SSet.IsRightAdjoint₂`) if there is an equivalence
`Map_D(F(x, n), d) ≃ Map_X(x, G(n, d))` natural in the three variables, where mapping spaces are
taken in the next universe. Such a functor `G` exists if every `F(-, n)` has a right adjoint. The
example to keep in mind is a tensor product, for which `G` is the internal Hom.

## Main definitions

* `SSet.IsRightAdjoint₂`

## Main results

* `SSet.exists_isRightAdjoint₂`
* `SSet.IsRightAdjoint₂.nonempty_adjunction`: `F(-, n) ⊣ G(n, -)`.
* `SSet.IsRightAdjoint₂.exists_leftAdjoint`: the functors `G(-, d) : Nᵒᵖ ⟶ X` have left adjoints if
  the functors `F(x, -)` have right adjoints.
* `SSet.IsRightAdjoint₂.isEquivalenceFrom_map_iff`: which edges of `N` are inverted by `G(-, d)`.

## References

* J. Lurie, *Higher Topos Theory*, Section 5.2.6.
-/

public section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace SSet

/-- The universe lift of a functor of two variables. -/
private def up₂ {X N D : SSet.{u}} (F : X ⊗ N ⟶ D) :
    uliftFunctor.{u + 1}.obj X ⊗ uliftFunctor.{u + 1}.obj N ⟶ uliftFunctor.{u + 1}.obj D where
  app m := ↾fun p ↦ ⟨F.app m (p.1.down, p.2.down)⟩
  naturality _ _ α := by
    ext ⟨⟨x⟩, ⟨y⟩⟩
    exact congrArg ULift.up (NatTrans.naturality_apply F α ((x, y) : (X ⊗ N).obj _))

/-- The functor of two variables which underlies a functor of universe lifts. -/
private def down₂ {X N D : SSet.{u}}
    (F : uliftFunctor.{u + 1}.obj X ⊗ uliftFunctor.{u + 1}.obj N ⟶ uliftFunctor.{u + 1}.obj D) :
    X ⊗ N ⟶ D where
  app m := ↾fun p ↦ (F.app m (⟨p.1⟩, ⟨p.2⟩)).down
  naturality _ _ α := by
    ext ⟨x, y⟩
    exact congrArg ULift.down (NatTrans.naturality_apply F α
      ((⟨x⟩, ⟨y⟩) : (uliftFunctor.{u + 1}.obj X ⊗ uliftFunctor.{u + 1}.obj N).obj _))

private instance (X : SSet.{u}) :
    Small.{u} (Σ n : ℕ, (uliftFunctor.{u + 1}.obj X : SSet.{u + 1}) _⦋n⦌) :=
  inferInstanceAs (Small.{u} (Σ n : ℕ, ULift.{u + 1} (X _⦋n⦌)))

private instance (X : QCat.{u}) :
    Small.{u} (Σ n : ℕ, (QCat.ulift.{u + 1} X).obj _⦋n⦌) :=
  inferInstanceAs (Small.{u} (Σ n : ℕ, ULift.{u + 1} (X.obj _⦋n⦌)))

private lemma up_eq {X : SSet.{u}} {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    (ULift.up x : (uliftFunctor.{u + 1}.obj X).obj m) = X.uliftFunctorObjEquiv.{u + 1} m x :=
  (Equiv.symm_apply_eq _).1 (uliftFunctorObjEquiv_symm_eq_down X m (ULift.up x))

variable {X N D : QCat.{u}}

private lemma fixSnd_up₂ (F : X.obj ⊗ N.obj ⟶ D.obj) (n : N.obj _⦋0⦌) :
    (ObjectProperty.homMk (fixSnd (up₂ F) ⟨n⟩) : QCat.ulift.{u + 1} X ⟶ QCat.ulift.{u + 1} D) =
      QCat.uliftMap.{u + 1} (ObjectProperty.homMk (fixSnd F n) : X ⟶ D) := rfl

/-- A functor `G : Nᵒᵖ × D ⟶ X` is right adjoint to `F : X × N ⟶ D` in the first variable if
`Map_D(F(x, n), d)` and `Map_X(x, G(n, d))` are equivalent as functors of `x`, `n` and `d` to
spaces in the next universe. -/
def IsRightAdjoint₂ (F : X.obj ⊗ N.obj ⟶ D.obj) (G : N.obj.op ⊗ D.obj ⟶ X.obj) : Prop :=
  -- The opposite of the universe lift is by definition the universe lift of the opposite.
  EquivalentFunctors ((QCat.ulift.{u + 1} X).obj.op ◁ up₂ G ≫
      homFunctor.{u} (QCat.ulift.{u + 1} X).obj)
    (homFrom (X := (QCat.ulift.{u + 1} X).obj) (N := (QCat.ulift.{u + 1} N).obj)
      (D := (QCat.ulift.{u + 1} D).obj) (up₂ F))

/-- **Existence of adjunctions in two variables.** If `F(-, n) : X ⟶ D` has a right adjoint for
every `n`, then these right adjoints form a functor `Nᵒᵖ × D ⟶ X`. -/
theorem exists_isRightAdjoint₂ (F : X.obj ⊗ N.obj ⟶ D.obj)
    (h : ∀ n, ∃ R : D ⟶ X, Nonempty (Bicategory.Adjunction
      (ObjectProperty.homMk (fixSnd F n) : X ⟶ D) R)) :
    ∃ G : N.obj.op ⊗ D.obj ⟶ X.obj, IsRightAdjoint₂ F G := by
  obtain ⟨G, hG⟩ := exists_twoVariable_rightAdjoint.{u} (X := QCat.ulift.{u + 1} X)
    (N := (QCat.ulift.{u + 1} N).obj) (D := QCat.ulift.{u + 1} D) (up₂ F) (by
      rintro ⟨n⟩
      obtain ⟨R, hR⟩ := h n
      exact ⟨_, QCat.nonempty_adjunction_uliftMap_iff.{u + 1}.2 hR⟩)
  exact ⟨down₂ (X := N.obj.op) G, hG⟩

namespace IsRightAdjoint₂

variable {F : X.obj ⊗ N.obj ⟶ D.obj} {G : N.obj.op ⊗ D.obj ⟶ X.obj}

/-- The functor `G(n, -)` is right adjoint to `F(-, n)`. -/
theorem nonempty_adjunction (hG : IsRightAdjoint₂ F G) (n : N.obj _⦋0⦌)
    (h : ∃ R : D ⟶ X, Nonempty (Bicategory.Adjunction
      (ObjectProperty.homMk (fixSnd F n) : X ⟶ D) R)) :
    Nonempty (Bicategory.Adjunction (ObjectProperty.homMk (fixSnd F n) : X ⟶ D)
      (ObjectProperty.homMk (fixFst G n) : D ⟶ X)) := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨adj⟩ := QCat.nonempty_adjunction_uliftMap_iff.{u + 1}.2 hR
  rw [← fixSnd_up₂] at adj
  have := nonempty_adjunction_of_equivalentFunctors.{u} (X := QCat.ulift.{u + 1} X)
    (N := (QCat.ulift.{u + 1} N).obj) (D := QCat.ulift.{u + 1} D) (F := up₂ F) (G := up₂ G)
    hG ⟨n⟩ adj
  exact (QCat.nonempty_adjunction_uliftMap_iff.{u + 1}
    (F := (ObjectProperty.homMk (fixSnd F n) : X ⟶ D))
    (G := (ObjectProperty.homMk (fixFst G n) : D ⟶ X))).1 this

/-- If `F(x, -) : N ⟶ D` has a right adjoint for every `x`, then `G(-, d) : Nᵒᵖ ⟶ X` has a left
adjoint `L` for every `d`, and `L x` is equivalent to the value at `d` of the right adjoint of
`F(x, -)`. -/
theorem exists_leftAdjoint (hG : IsRightAdjoint₂ F G)
    (h : ∀ x, ∃ R : D ⟶ N, Nonempty (Bicategory.Adjunction
      (ObjectProperty.homMk (lift (const x) (𝟙 N.obj) ≫ F) : N ⟶ D) R)) (d : D.obj _⦋0⦌) :
    ∃ L : X ⟶ QCat.opposite N, Nonempty (Bicategory.Adjunction L
      (ObjectProperty.homMk (lift (𝟙 N.obj.op) (const d) ≫ G) : QCat.opposite N ⟶ X)) ∧
      ∀ (x : X.obj _⦋0⦌) (R : D ⟶ N), Nonempty (Bicategory.Adjunction
        (ObjectProperty.homMk (lift (const x) (𝟙 N.obj) ≫ F) : N ⟶ D) R) →
          Nonempty (HomotopyCategory.mk (L.hom.app _ x) ≅
            HomotopyCategory.mk (N.obj.opObjEquiv.symm (R.hom.app _ d))) := by
  obtain ⟨L, ⟨adj⟩, hL'⟩ := exists_leftAdjoint_of_equivalentFunctors.{u}
    (X := QCat.ulift.{u + 1} X) (N := QCat.ulift.{u + 1} N) (D := QCat.ulift.{u + 1} D)
    (F := up₂ F) (G := up₂ G) hG
    (by
      rintro ⟨x⟩
      obtain ⟨R, hR⟩ := h x
      exact ⟨_, QCat.nonempty_adjunction_uliftMap_iff.{u + 1}.2 hR⟩) ⟨d⟩
  let L' : X ⟶ QCat.opposite N :=
    ObjectProperty.homMk (uliftFunctor.{u + 1}.preimage (Y := N.obj.op) L.hom)
  have hL : L = QCat.uliftMap.{u + 1} L' :=
    ObjectProperty.hom_ext _ (uliftFunctor.{u + 1}.map_preimage (Y := N.obj.op) L.hom).symm
  rw [hL] at adj
  refine ⟨L', QCat.nonempty_adjunction_uliftMap_iff.{u + 1}.1 ⟨adj⟩, fun x R hR ↦ ?_⟩
  have h' := hL' ⟨x⟩ (QCat.uliftMap.{u + 1} R) (QCat.nonempty_adjunction_uliftMap_iff.{u + 1}.2 hR)
  rw [hL] at h'
  refine (HomotopyCategory.nonempty_iso_mk_uliftFunctorObjEquiv_iff.{u + 1}).1 ?_
  rw [← up_eq, ← up_eq]
  exact h'

/-- **Equivalences under a two-variable adjunction.** Let `α` be an edge of `N`, regarded as an
edge of `Nᵒᵖ`. Then `G(α, d)` induces an equivalence of mapping spaces out of `x` if and only if
`F(x, α)` induces an equivalence of mapping spaces into `d`. The latter is expressed in the
opposite of `D`. -/
theorem isEquivalenceFrom_map_iff (hG : IsRightAdjoint₂ F G)
    (h : ∀ x, ∃ R : D ⟶ N, Nonempty (Bicategory.Adjunction
      (ObjectProperty.homMk (lift (const x) (𝟙 N.obj) ≫ F) : N ⟶ D) R)) (d : D.obj _⦋0⦌)
    (x : X.obj _⦋0⦌) {n n' : N.obj.op _⦋0⦌} (α : Edge n n') :
    (α.map (lift (𝟙 N.obj.op) (const d) ≫ G)).IsEquivalenceFrom x ↔
      (α.map (opFunctor.map (lift (const x) (𝟙 N.obj) ≫ F))).IsEquivalenceFrom
        (D.obj.opObjEquiv.symm d) := by
  obtain ⟨L, ⟨adj⟩, hL⟩ := hG.exists_leftAdjoint h d
  obtain ⟨R, hR⟩ := h x
  obtain ⟨i⟩ := hL x R hR
  obtain ⟨adj'⟩ := QCat.nonempty_adjunction_op hR.some
  exact (Edge.isEquivalenceFrom_iff_of_adjunction adj α x).symm.trans
    ((Edge.isEquivalenceFrom_iff_of_iso α i).trans
      (Edge.isEquivalenceFrom_iff_of_adjunction adj' α (D.obj.opObjEquiv.symm d)))

end IsRightAdjoint₂

end SSet

end
