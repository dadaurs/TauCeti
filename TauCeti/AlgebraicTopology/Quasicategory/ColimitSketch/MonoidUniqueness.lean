/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidAlgebra
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidFamily
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidULift
public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.ModelHomotopy
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.DiagramUniqueness
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Fiber
import TauCeti.AlgebraicTopology.SimplicialNerve.InnerFibration

/-!
# Uniqueness of strict commutative monoids

Homotopy commutative monoids `M` in quasicategories with colimits of given shapes have associated
commutative algebras in the symmetric monoidal `∞`-category of multilinear functors. We show that
`M` is determined by this commutative algebra up to levelwise equivalence. We also show that the
members of a family of commutative monoids are associated with the values of each functor which is
associated with the family.

## Main results

* `SSet.IsMultilinearMonoid.IsAssociatedAlgebra.levelwiseEquivalent`
* `SSet.IsMultilinearFamily.IsAssociated.isAssociatedAlgebra_member`

## References

* J. Lurie, *Higher Algebra*, §2.4.2 and §4.8.1.
-/

public section

universe w' w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SimplicialCategory SimplicialNerve CopresheafDiagram

open scoped Prod

namespace SSet

open MultilinearOperators HomotopyCategory InfinityOperad

attribute [local instance] uliftCategory

variable {ι : Type w'} {K : ι → SSet.{u}} {P : SSet.{u} → Prop} [IsColimitClass K P]

namespace IsMultilinearMonoid

private instance : Small.{w} FinPointed.{u} :=
  small_of_injective (f := FinPointed.len) fun _ _ h ↦ congrArg FinPointed.mk h

private instance : LocallySmall.{w} FinPointed.{u} :=
  ⟨fun _ _ ↦ small_of_injective (f := FinPointed.Hom.toFun) fun _ _ h ↦
    FinPointed.hom_ext (congrFun h)⟩

instance : lowerFinPointed.{u}.IsEquivalence :=
  (CategoryTheory.Equivalence.mk lowerFinPointed.{u}
    (ULift.downFunctor ⋙ FinPointed.changeUniverse) (NatIso.ofComponents fun _ ↦ Iso.refl _)
      (NatIso.ofComponents fun _ ↦ Iso.refl _)).isEquivalence_functor

variable {M M' : FinPointed.{u} ⥤ SSet.{u}} [∀ n, Quasicategory (M.obj n)]
  [∀ n, Quasicategory (M'.obj n)] {hM : IsMultilinearMonoid K M} {hM' : IsMultilinearMonoid K M'}
  {hA : P (M.obj (.mk 1))} {hA' : P (M'.obj (.mk 1))}
  {R R' : (commAlgebras (projection (toFinPointed K P)) : SSet) _⦋0⦌}

omit [IsColimitClass K P] in
/-- The sections given by equivalent commutative algebras are equivalent. -/
lemma equivalentFunctors_of_isEquivalence {X : SSet.{u + 1}} {q : X ⟶ nerve FinPointed}
    [InnerFibration q]
    {R R' : (commAlgebras q : SSet) _⦋0⦌} {e : Edge R R'} (he : e.IsEquivalence) :
    EquivalentFunctors (ihomOver.obj₀Equiv R.val).val (ihomOver.obj₀Equiv R'.val).val := by
  have := quasicategory_of_innerFibration q
  let f : (commAlgebras q : SSet) ⟶ (ihom (nerve FinPointed)).obj X :=
    (commAlgebras q).ι ≫ (ihomOver q (𝟙 _)).ι
  have hR (R : (commAlgebras q : SSet) _⦋0⦌) : (ihomObj₀Equiv _ _).symm
      (ihomOver.obj₀Equiv R.val).val = f.app (op ⦋0⦌) R :=
    (Equiv.symm_apply_eq _).2 (ihomOver.obj₀Equiv_apply_coe _)
  refine EquivalentFunctors.iff_exists_edge.2 ⟨(e.map f).ofEq (hR R).symm (hR R').symm, ?_⟩
  exact (Edge.isEquivalence_ofEq_iff _ _).2 (he.map f)

/-- **Uniqueness of strict commutative monoids.** -/
theorem IsAssociatedAlgebra.levelwiseEquivalent (h₀ : ∃ a, (M.obj (.mk 1)).IsInitialVertex a)
    (h₀' : ∃ a, (M'.obj (.mk 1)).IsInitialVertex a) (hS : IsSegalDiagram M)
    (hS' : IsSegalDiagram M') (h : hM.IsAssociatedAlgebra hA R)
    (h' : hM'.IsAssociatedAlgebra hA' R')
    (he : EquivalentFunctors (ihomOver.obj₀Equiv R.val).val (ihomOver.obj₀Equiv R'.val).val) :
    LevelwiseEquivalent M M' :=
  MultilinearDiagram.IsMultilinear.IsAssociated.levelwiseEquivalent (M := monoidDiagram M)
    (M' := monoidDiagram M') (fun _ _ ↦ h₀) hS (fun _ _ ↦ h₀') hS' h h' he

end IsMultilinearMonoid

namespace IsMultilinearFamily

variable {T : Type u} [SmallCategory T] {M : FinPointed.{u} × T ⥤ SSet.{u}}
  [∀ l, Quasicategory (M.obj l)] {T' : Type (u + 1)} [SmallCategory T']
  {hM : IsMultilinearFamily K M}

/-- **Members of families.** The member at `t` of a family of commutative monoids is associated with
the value at `t` of each functor which is associated with the family. -/
theorem IsAssociated.isAssociatedAlgebra_member {hP : ∀ t, P (M.obj (.mk 1, t))}
    (h₀ : ∀ t, ∃ a, (M.obj (.mk 1, t)).IsInitialVertex a)
    (hS : ∀ t, IsSegalDiagram (monoidFamily.member M t)) {E : T' ⥤ ULift.{u + 1} T}
    {Φ : nerve T' ⟶ commAlgebras (projection (toFinPointed K P))} (hΦ : hM.IsAssociated hP E Φ)
    (t : T') : (hM.isMultilinearMonoid (E.obj t).down).IsAssociatedAlgebra (hP _)
      (Φ.app (op ⦋0⦌) (nerveEquiv.symm t)) := by
  let F : ULift.{u + 1} FinPointed.{u} ⥤ ULift.{u + 1} (FinPointed.{u} × T) :=
    ULift.downFunctor ⋙ CategoryTheory.Prod.sectL _ (E.obj t).down ⋙ ULift.upFunctor
  let β : IsMultilinearMonoid.lowerFinPointed ⋙ F ≅
      CategoryTheory.Prod.sectL _ t ⋙ familyIndex E :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
      refine (Category.comp_id _).trans (.trans ?_ (Category.id_comp _).symm)
      exact Prod.ext rfl (E.map_id t).symm
  have h := Cograph.Corepresents.restrictIndex β.hom (hM.isMultilinear.kanComplex_diagram)
    (fun l Y ↦ hM.isMultilinear.isWeakHomotopyEquivalence_corepMap (fun l _ ↦ hP l.2) l.down
      (fun _ ↦ (h₀ l.down.2).choose_spec) (hS l.down.2 l.down.1) Y) hΦ
  rw [commAlgebras.nerveMap_sectL_toDiagram] at h
  exact h

end IsMultilinearFamily

end SSet

end
