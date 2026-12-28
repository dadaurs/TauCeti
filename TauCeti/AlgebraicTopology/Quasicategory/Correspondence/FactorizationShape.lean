/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.LongEdge
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.DiagramTransport
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.DiagramContraction
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare

/-!
# Contractible factorizations on the interval shape

Mark the right leg of the first short span and the left leg of the
second. Inverting these two edges makes every component of the
deformation to the long edge invertible, by the Cartesian condition.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet.corr.factorization

variable {C : SSet.{u}} {E : Set (C _⦋1⦌)}

/-- Mark the two legs of the short spans at the intermediate vertex. -/
noncomputable def marked : Set ((shape.{u}.obj ⦋2⦌) _⦋1⦌) :=
  {(square.edgeFst middle 1).edge, (square.edgeSnd middle 1).edge}

lemma inverts_iff (f : shape.obj ⦋2⦌ ⟶ C) :
    Inverts marked f ↔ (square.edgeFst (middle ≫ f) 1).IsEquivalence ∧
      (square.edgeSnd (middle ≫ f) 1).IsEquivalence := by
  rw [← Edge.isEquivalence_mk'_edge_iff (square.edgeFst _ _),
    ← Edge.isEquivalence_mk'_edge_iff (square.edgeSnd _ _)]
  simp only [Inverts, marked, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, square.edgeFst_edge, square.edgeSnd_edge,
    ← yonedaEquiv_comp]
  rw [square.edgeFst_edge, square.edgeSnd_edge, Category.assoc, Category.assoc]

private lemma middle_collapse : middle.{u} ≫ collapse = const spanAnima.apex := by
  apply nerve.hom_ext_of_preorder
  rintro ⟨x, y⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  fin_cases i <;> fin_cases j <;> rfl

lemma inverts_collapse (f : shape.obj ⦋1⦌ ⟶ C) : Inverts marked (collapse ≫ f) := by
  rw [inverts_iff, ← Category.assoc, middle_collapse, const_comp]
  constructor
  · rw [← Edge.isEquivalence_mk'_edge_iff, square.edgeFst_edge, comp_const,
      ← σ_zero_eq_yonedaEquiv_const]
    rw [← Edge.id_edge, Edge.isEquivalence_mk'_edge_iff]
    exact Edge.isEquivalence_id _
  · rw [← Edge.isEquivalence_mk'_edge_iff, square.edgeSnd_edge, comp_const,
      ← σ_zero_eq_yonedaEquiv_const]
    rw [← Edge.id_edge, Edge.isEquivalence_mk'_edge_iff]
    exact Edge.isEquivalence_id _

private lemma slide_cases (x : (shape.{u}.obj ⦋2⦌) _⦋0⦌) :
    lift (const x) (𝟙 Δ[1]) ≫ slide = const x ∨
    lift (const x) (𝟙 Δ[1]) ≫ slide =
      lift (𝟙 _) (const (stdSimplex.const 1 0 (op ⦋0⦌))) ≫ middle ∨
    lift (const x) (𝟙 Δ[1]) ≫ slide =
      lift (const (stdSimplex.const 1 0 (op ⦋0⦌))) (𝟙 _) ≫ middle ∨
    lift (const x) (𝟙 Δ[1]) ≫ slide = lift (𝟙 _) (𝟙 _) ≫ middle := by
  have hx : x = ComposableArrows.mk₀ (x.obj 0) :=
    CategoryTheory.Functor.ext (fun i ↦ by rw [Fin.eq_zero i]; rfl)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  rw [hx]
  generalize x.obj 0 = v
  rcases v with ⟨⟨⟨i, j⟩, h⟩⟩
  fin_cases i <;> fin_cases j
  · left
    apply nerve.hom_ext_of_preorder
    intro y
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    fin_cases k <;> rfl
  · right; right; left
    apply nerve.hom_ext_of_preorder
    intro y
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    fin_cases k <;> rfl
  · left
    apply nerve.hom_ext_of_preorder
    intro y
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    fin_cases k <;> rfl
  · exact False.elim (by revert h; decide)
  · right; right; right
    apply nerve.hom_ext_of_preorder
    intro y
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    fin_cases k <;> rfl
  · right; left
    apply nerve.hom_ext_of_preorder
    intro y
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    fin_cases k <;> rfl
  · exact False.elim (by revert h; decide)
  · exact False.elim (by revert h; decide)
  · left
    apply nerve.hom_ext_of_preorder
    intro y
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    fin_cases k <;> rfl


variable [Quasicategory C]

lemma invertible_components {f : shape.obj ⦋2⦌ ⟶ C} (h : IsSimplex E f)
    (h' : Inverts marked f) (x : (shape.obj ⦋2⦌) _⦋0⦌) :
    (Edge.mk' (f.app _ (deformation.h.app _ (verticalEdge x)))).IsEquivalence := by
  obtain ⟨ha, hb⟩ := (inverts_iff f).mp h'
  have hs : IsPullbackSquare (middle ≫ f) := h.cartesian _ _ _
  have h₀ := (square.isPullbackSquare_iff_isEquivalence_edgeFst ha).mp hs
  have h₁ := (spanAnima.cartesian_flip hb).mp hs
  have w : deformation.{u}.h = slide := by erw [deformation, Homotopy.mk'_h]
  rw [w, ← yonedaEquiv_lift_const_id, ← yonedaEquiv_comp, ← yonedaEquiv_comp]
  rcases slide_cases x with hx | hx | hx | hx
  · rw [hx, const_comp, ← σ_zero_eq_yonedaEquiv_const]
    rw [← Edge.id_edge, Edge.isEquivalence_mk'_edge_iff]
    exact Edge.isEquivalence_id _
  · rw [hx, Category.assoc, ← square.edgeFst_edge, Edge.isEquivalence_mk'_edge_iff]
    exact h₀
  · rw [hx, Category.assoc, ← square.edgeSnd_edge, Edge.isEquivalence_mk'_edge_iff]
    exact h₁
  · rw [hx, Category.assoc, ← prodStdSimplex₁.δ_one_ι_zero_eq_lift,
      prodStdSimplex₁.δ_one_ι_zero, Category.assoc, stdSimplex.yonedaEquiv_δ_comp]
    exact Edge.isEquivalence_mk'_δ_one _
      ((Edge.isEquivalence_iff_of_edge_eq (square.edgeFst_zero_edge_eq_δ _)).1 h₀)
      ((Edge.isEquivalence_iff_of_edge_eq (square.edgeSnd_one_edge_eq_δ _)).1 hb)

/-- Admissible diagrams on the interval triangle with fixed long edge
and invertible intermediate legs form a contractible space. -/
theorem isWeaklyContractible_shape (s : (corr C E) _⦋1⦌) :
    IsWeaklyContractible (diagramAnima long s.val
      (fun f ↦ IsSimplex E f ∧ Inverts marked f)) :=
  diagramAnima.isWeaklyContractible_of_retraction collapse long_collapse deformation
    deformation_long ⟨collapse_simplex s.property, inverts_collapse _⟩
    (fun _ _ hf ↦ invertible_components hf.1 hf.2)

end SSet.corr.factorization
