/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.BeckGrid
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Composition
public import TauCeti.AlgebraicTopology.SimplicialSet.Op
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare

/-!
# The Beck–Chevalley square of correspondences

An admissible Cartesian square gives a canonical simplicial square of
correspondences with the second axis reversed. The horizontal edges are
the direct images of the horizontal arrows and the vertical edges are the
inverse images of the vertical arrows.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.corr

variable {C D : SSet.{u}} {E : Set (C _⦋1⦌)} {F : Set (D _⦋1⦌)}
  {p : Δ[1] ⊗ Δ[1] ⟶ C}

private lemma endomorphism_cases (f : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    (∃ i : Fin 2, f = const (stdSimplex.const 1 i _)) ∨ f = 𝟙 _ := by
  rcases SimplexCategory.eq_of_one_to_one (stdSimplex.objEquiv (yonedaEquiv f)) with
    ⟨i, hi⟩ | h
  · exact .inl ⟨i, yonedaEquiv.injective (stdSimplex.objEquiv.injective hi)⟩
  · exact .inr (yonedaEquiv.injective (stdSimplex.objEquiv.injective
      (h.trans (stdSimplex.objEquiv_yonedaEquiv_id.{u} _).symm)))

namespace IsGrid

lemma edgeFst_mem (h : IsGrid E p) (i : Fin 2) : (square.edgeFst p i).edge ∈ E := by
  rw [square.edgeFst_edge]
  exact h.mem _ _

lemma square_iff [Quasicategory C] (hE : IsGeometricSetup C E) :
    IsGrid E p ↔ IsPullbackSquare p ∧ (square.edgeFst p 1).edge ∈ E := by
  constructor
  · intro h
    have hp := h.cartesian (𝟙 _) (𝟙 _)
    rw [Category.comp_id, Category.comp_id, lift_fst_snd, Category.id_comp] at hp
    exact ⟨hp, h.edgeFst_mem 1⟩
  rintro ⟨hp, he⟩
  constructor
  · intro x y
    rcases endomorphism_cases x with ⟨i, rfl⟩ | rfl
    · have h : lift (const (stdSimplex.const 1 i _)) (const y : Δ[1] ⟶ Δ[1]) =
          const (X := Δ[1]) ((stdSimplex.const 1 i _, y) : (Δ[1] ⊗ Δ[1] : SSet) _⦋0⦌) := rfl
      rw [h, const_comp, ← σ_zero_eq_yonedaEquiv_const]
      exact hE.mem_of_isEquivalence _ (Edge.isEquivalence_id _)
    · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
      rw [stdSimplex.obj₀Equiv_symm_apply, ← square.edgeFst_edge]
      fin_cases i
      · exact hE.mem_of_isPullbackSquare hp he
      · exact he
  · intro x y
    rcases endomorphism_cases x with ⟨i, rfl⟩ | rfl
    · rw [comp_const]
      have ht := square.isPullbackSquare_snd_comp (lift (const (stdSimplex.const 1 i _)) y ≫ p)
      rwa [comp_lift_assoc, comp_const] at ht
    rcases endomorphism_cases y with ⟨j, rfl⟩ | rfl
    · rw [comp_const, Category.comp_id, ← square.isPullbackSquare_flip_iff,
        comp_lift_assoc, braiding_hom_fst, comp_const]
      have ht := square.isPullbackSquare_snd_comp
        (lift (𝟙 _) (const (stdSimplex.const 1 j _)) ≫ p)
      rwa [comp_lift_assoc, Category.comp_id, comp_const] at ht
    · rwa [Category.comp_id, Category.comp_id, lift_fst_snd, Category.id_comp]

/-- The canonical comparison square in the correspondence simplicial set. -/
noncomputable def beckChevalley (h : IsGrid E p) : Δ[1] ⊗ Δ[1] ⟶ corr C E :=
  Δ[1] ◁ (stdSimplex.opIso ⦋1⦌).inv ≫ h.transfer

lemma beckChevalley_postcomp (h : IsGrid E p) {f : C ⟶ D} (hf : IsGeometricSetupHom E F f) :
    (h.postcomp hf).beckChevalley = h.beckChevalley ≫ map hf := by
  rw [beckChevalley, transfer_postcomp, beckChevalley, Category.assoc]

private lemma reverse_vertex (i : Fin 2) :
    (const (stdSimplex.const 1 i _) : Δ[1] ⟶ (Δ[1] : SSet.{u})) ≫
      (stdSimplex.opIso ⦋1⦌).inv = const (opObjEquiv.symm (stdSimplex.const 1 i.rev _)) := by
  rw [const_comp]
  congr 1

variable [Quasicategory C]

lemma beckChevalley_edgeFst (h : IsGrid E p) (hE : IsGeometricSetup C E) (i : Fin 2) :
    (square.edgeFst h.beckChevalley i).edge = (covariant E).app _
      ⟨(square.edgeFst p i.rev).edge, (hE.mem_wideSubcategory_one_iff _).mpr
        (h.edgeFst_mem _)⟩ := by
  rw [square.edgeFst_edge, beckChevalley, lift_whiskerLeft_assoc, reverse_vertex, transfer_row,
    yonedaEquiv_comp]
  apply congrArg ((covariant E).app (op ⦋1⦌))
  apply Subtype.ext
  change (wideSubcategory C E).ι.app (op ⦋1⦌) (yonedaEquiv (h.row
    (stdSimplex.const 1 i.rev _))) = (square.edgeFst p i.rev).edge
  rw [← yonedaEquiv_comp, row_ι, square.edgeFst_edge]

lemma beckChevalley_edgeSnd (h : IsGrid E p) (hE : IsGeometricSetup C E) (i : Fin 2) :
    (square.edgeSnd h.beckChevalley i).edge = (contravariant hE).app _
      (opObjEquiv.symm (square.edgeSnd p i).edge) := by
  rw [square.edgeSnd_edge, beckChevalley, lift_whiskerLeft_assoc, Category.id_comp,
    square.edgeSnd_edge, ← stdSimplex.yonedaEquiv_opIso_inv_comp_opFunctor_map,
    ← yonedaEquiv_comp, Category.assoc, ← transfer_column, comp_lift_assoc,
    comp_const, Category.comp_id]

end IsGrid

end SSet.corr
