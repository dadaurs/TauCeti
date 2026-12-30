/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyColimit
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Free
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.RelativeBarrBeck
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cleavage
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction

/-!
# Modules form a coCartesian fibration over algebras

Let `q : X ⟶ N(Fin_*)` be a symmetric monoidal quasicategory with fibrewise realizations. We show
that the family of modules `(A, M)` is a coCartesian fibration over the family of algebras `A`, that
is, that modules admit base change along maps of algebras. The coCartesian lift at a free module is
the free module on the same object. By the Barr–Beck–Lurie theorem, applied to the functor which
forgets the action of a fixed algebra, every module is a realization of free modules, and the lifts
at free modules induce a lift at the realization.

## Main results

* `SSet.moduleFamily.isEquivalence_of_map_forgetAction`: forgetting the action is conservative.
* `SSet.moduleFamily.isColimitCocone_comp_forgetAction`: forgetting the action preserves
  realizations.
* `SSet.moduleFamily.coCartesianFibration_toAlgebra`: modules form a coCartesian fibration over
  algebras.

## References

* J. Lurie, *Higher Algebra*, Theorem 4.5.3.1.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III, Definition 3.9.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed

namespace SSet.moduleFamily

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}}

section

variable [CoCartesianFibration q]

/-- Every vertex of the nerve of `MarkedFinPointed` comes from a set with a mark which is preserved.
-/
private lemma exists_nerveMap_linear_eq (k : (nerve MarkedFinPointed.{u}) _⦋0⦌) :
    ∃ k', (nerveMap linear.{u}).app _ k' = k := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective k
  obtain ⟨n⟩ | ⟨n⟩ := x
  · exact ⟨nerveEquiv.symm (n, .up true), nerveEquiv.injective rfl⟩
  · exact ⟨nerveEquiv.symm (n, .up false), nerveEquiv.injective rfl⟩

omit [CoCartesianFibration q] in
@[reassoc]
lemma forgetAction_π : forgetAction q ≫ π q linear = π q (𝟭 MarkedFinPointed.{u}) :=
  (markedFamily.restr_ι_assoc _ _ (fun _ h ↦ h) _).trans (congrArg _ (ihomFamily.restr_π _ _))

omit [CoCartesianFibration q] in
@[reassoc]
lemma forgetAction_evalAt (k : (nerve (FinPointed.{u} × ULift.{u} Bool)) _⦋0⦌) :
    forgetAction q ≫ markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _ k =
      markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _ ((nerveMap linear).app _ k) :=
  markedFamily.restr_evalAt _ _ (fun _ h ↦ h) _

/-- The functor which forgets the action is conservative. -/
theorem isEquivalence_of_map_forgetAction
    {M M' : (moduleFamily q (𝟭 MarkedFinPointed.{u})) _⦋0⦌} (e : Edge M M')
    (he : (e.map (forgetAction q)).IsEquivalence) : e.IsEquivalence := by
  have : X.Quasicategory := quasicategory_of_innerFibration q
  refine (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff _ e).1
    ((ihomFamily.isEquivalence_iff _).2 ⟨?_, fun k ↦ ?_⟩)
  · refine (he.map (π q _)).of_edge_eq ?_
    exact congrArg (fun f ↦ f.app (op ⦋1⦌) e.edge) forgetAction_π
  · obtain ⟨k', rfl⟩ := exists_nerveMap_linear_eq k
    refine (he.map (markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _ k')).of_edge_eq ?_
    exact congrArg (fun f ↦ f.app (op ⦋1⦌) e.edge) (forgetAction_evalAt k')

/-- The functor which forgets the action preserves realizations of modules over an algebra. -/
theorem isColimitCocone_comp_forgetAction (hq : HasFiberwiseRealizations q)
    {ψ : join simplicialShape.{u} Δ[0] ⟶ moduleFamily q (𝟭 MarkedFinPointed.{u})}
    {n : (nerve FinPointed.{u}) _⦋0⦌} (hn : ψ ≫ π q _ = const n) (hψ : IsColimitCocone ψ) :
    IsColimitCocone (ψ ≫ forgetAction q) := by
  refine markedFamily.isColimitCocone_of_forall_evalAt (z := n) ?_ fun k ↦ ?_
  · rw [Category.assoc, forgetAction_π]
    exact hn
  · rw [Category.assoc, forgetAction_evalAt]
    exact markedFamily.isColimitCocone_comp_evalAt hq hψ (z := n)
      ((congrArg _ hn).trans (comp_const _ _)) _

end

/-- **Base change of modules.** The modules in a symmetric monoidal quasicategory with fibrewise
realizations form a coCartesian fibration over the algebras. -/
theorem coCartesianFibration_toAlgebra [SymmetricMonoidal q] (hq : HasFiberwiseRealizations q) :
    CoCartesianFibration (toAlgebra q) := by
  have : X.Quasicategory := quasicategory_of_innerFibration q
  obtain ⟨c⟩  := CoCartesianFibration.nonempty_unitalCleavage q
  have : CategoricalFibration (toAlgebra q) := markedFamily.categoricalFibration_restr _ _ _
  refine (freeAdjunction c).coCartesianFibration (isIso_zigzag_freeAdjunction c)
    (markedFamily.hasFiberwiseRealizations_restr hq _ _ _) ?_ ?_ ?_
  · rw [freeAdjunction_right]
    exact fun _ _ e he ↦ isEquivalence_of_map_forgetAction e he
  · rw [freeAdjunction_right]
    intro A ψ hA hψ
    refine isColimitCocone_comp_forgetAction hq (n := (π q _).app _ A) ?_ hψ
    rw [← const_comp, ← hA, Category.assoc]
    exact congrArg _ ((markedFamily.restr_ι_assoc _ _ _ _).trans
      (congrArg _ (ihomFamily.restr_π _ _))).symm
  · exact fun G _ e ↦ exists_isCoCartesian_toAlgebra_free c G e

end SSet.moduleFamily
