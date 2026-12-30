/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Underlying
public import TauCeti.AlgebraicTopology.Quasicategory.RelativeTerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyTerminal
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberTerminal
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalLimit
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.InertEdges
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.TerminalVertex

/-!
# The terminal commutative algebra

Let `q : C^⊗ ⟶ N(Fin_*)` be a symmetric monoidal quasicategory whose underlying quasicategory has a
terminal object. Then the quasicategory of commutative algebras has a terminal object, whose values
are terminal in the fibres of `q`.

## Main results

* `SSet.algebraFunctors.exists_isTerminalVertex`: the terminal commutative algebra.

## References

* J. Lurie, *Higher Algebra*, Corollary 3.2.2.5.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.FinPointed

namespace SSet

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} [SymmetricMonoidal q]

private lemma const_app_zero {W : SSet.{u}} (x : X _⦋0⦌) (w : W _⦋0⦌) :
    (const x : W ⟶ X).app _ w = x := by
  refine (show _ = X.map (SimplexCategory.const _ _ 0).op x from rfl).trans ?_
  simp [SimplexCategory.const_eq_id]

private lemma hasLimitCones_bot_iff (Y : SSet.{u}) :
    HasLimitCones (∂Δ[0] : SSet.{u}) Y ↔ ∃ y, Y.IsTerminalVertex y := by
  have hJ : ¬ (∂Δ[0] : SSet.{u}).Nonempty := by simp [boundary_zero]
  have hJ' : ¬ (∂Δ[0] : SSet.{u}).op.Nonempty := fun ⟨w⟩ ↦ hJ ⟨opObjEquiv w⟩
  rw [hasLimitCones_iff]
  refine ⟨fun h ↦ ?_, fun ⟨y, hy⟩ d ↦ ⟨const y, ?_, ?_⟩⟩
  · obtain ⟨χ, -, hχ⟩ := h ((isInitialOfNotNonempty hJ').to _)
    exact ⟨_, (isLimitCone_iff_isTerminalVertex hJ χ).1 hχ⟩
  · exact (isInitialOfNotNonempty hJ').hom_ext _ _
  · exact (isLimitCone_iff_isTerminalVertex hJ _).2 (by rwa [const_app_zero])

/-- **The terminal commutative algebra.** If the underlying quasicategory has a terminal object,
then there is a terminal commutative algebra, whose values are terminal over `N(Fin_*)`. -/
theorem algebraFunctors.exists_isTerminalVertex
    (hq : ∃ x, (fiber q (FinPointed.mk 1).vertex : SSet).IsTerminalVertex x) :
    ∃ T : (algebraFunctors q) _⦋0⦌, (algebraFunctors q).IsTerminalVertex T ∧
      ∀ k, IsTerminalVertexOver q ((eval q k).app _ T) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have hs := (isSegal_iff_isSegalAlong q).1 SymmetricMonoidal.isSegal
  rw [← hasLimitCones_bot_iff] at hq
  obtain ⟨l, hl, hl'⟩ := exists_section_of_exists_isTerminalVertex (p := q) (𝟙 _) fun k ↦ by
    obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective k
    exact (hasLimitCones_bot_iff _).1 ((hs n).hasLimitCones fun _ ↦ hq)
  have hl₁ : (fst _ _ ≫ l) ≫ q = _ ◁ 𝟙 Δ[0] ≫ algebraShape := by
    rw [Category.assoc, hl, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
    rfl
  let G : (ihomFamily q algebraShape) _⦋0⦌ :=
    yonedaEquiv (ihomFamily.lift (𝟙 _) (fst _ _ ≫ l) hl₁)
  have hG (k) : (ihomFamily.evalAt q algebraShape k).app _ G = l.app _ k := by
    rw [← yonedaEquiv_comp, ihomFamily.evalAt_eq, comp_lift_assoc, comp_const, Category.comp_id]
    have h : lift (const k) (ihomFamily.lift (q := q) (f := algebraShape) (𝟙 _) (fst _ _ ≫ l) hl₁) =
        lift (const k) (𝟙 _) ≫ _ ◁ ihomFamily.lift (𝟙 _) (fst _ _ ≫ l) hl₁ := by
      rw [lift_whiskerLeft, Category.id_comp]
    rw [h, Category.assoc, ihomFamily.whiskerLeft_lift_ev, lift_fst_assoc, const_comp,
      yonedaEquiv_const]
  have hGt (k) : IsTerminalVertexOver q ((ihomFamily.evalAt q algebraShape k).app _ G) := by
    rw [hG]
    exact hl' k
  have hGm : ihomFamily.PreservesMarked algebraInertEdges G := by
    refine ihomFamily.preservesMarked_of_forall_ρ fun n i ↦ ?_
    obtain ⟨T, -⟩ := (isSegalAlong_iff q _).1 (hs n)
    have hv (k) : (ihomFamily.ev q algebraShape).app (op ⦋0⦌) (k, G) ∈ (fiber q k).obj _ := by
      rw [mem_fiber_iff, SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (ihomFamily.ev_comp q algebraShape) _)
        ((k, G) : (_ ⊗ _ : SSet.{u}) _⦋0⦌)
    let x (k) : (fiber q k : SSet) _⦋0⦌ := ⟨_, hv k⟩
    have hx (k) : (fiber q k : SSet).IsTerminalVertex (x k) :=
      IsTerminalVertexOver.isTerminalVertex_fiber (z := x k) (by
        change IsTerminalVertexOver q ((ihomFamily.ev q algebraShape).app (op ⦋0⦌) (k, G))
        rw [ihomFamily.ev_app_mk]
        exact hGt k)
    have hJ : ¬ (∂Δ[0] : SSet.{u}).Nonempty := by simp [boundary_zero]
    refine (T i).isCoCartesian_of_isTerminalVertex (x := x _) (y := x _) _ ?_ ?_ (hx _)
    · exact congrArg (fun g : _ ⟶ nerve FinPointed.{u} ↦ g.app (op ⦋1⦌)
        ((nerve.edgeMk (ρ i)).edge, (Edge.id G).edge)) (ihomFamily.ev_comp q algebraShape)
    · have h := (hs n).isLimitCone_comp_transport (J := ∂Δ[0]) (fun _ ↦ hq) T
        (χ := const (x _)) ((isLimitCone_iff_isTerminalVertex hJ _).2 (by
          rw [const_app_zero]
          exact hx _)) i
      rwa [isLimitCone_iff_isTerminalVertex hJ, const_comp, const_app_zero] at h
  refine ⟨⟨G, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 hGm⟩,
    fullEnhancedSubcategory.isTerminalVertex_of_app _ _ ?_, hGt⟩
  rw [isTerminalVertex_iff_last_vertex]
  intro n σ₀ hσ₀
  obtain ⟨σ, hσ, -⟩ := (isTerminalVertexOver_iff _ _).1
    (ihomFamily.isTerminalVertexOver_of_forall_evalAt hGt) σ₀ (stdSimplex.isTerminalObj₀.from _)
    hσ₀ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact ⟨σ, hσ.symm⟩

end SSet
