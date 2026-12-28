/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Core
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness

/-!
# CoCartesian edges of a base change

Let `p' : X' ⟶ S'` be the base change of an inner fibration `p : X ⟶ S`. An edge of `X'` is
`p'`-coCartesian if its image in `X` is `p`-coCartesian. The converse holds as soon as the image
edge in `S` has a `p`-coCartesian lift with the given source
(`SSet.Edge.IsCoCartesian.map_of_isPullback`), since two coCartesian edges with the same source and
the same image differ by an equivalence (`SSet.Edge.IsCoCartesian.exists_isEquivalence_compStruct`).
The dual statements hold for Cartesian edges.
-/

public section

open CategoryTheory Limits Simplicial

universe u

namespace SSet.Edge

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- Two coCartesian edges with the same source and the same image differ by an equivalence. -/
theorem IsCoCartesian.exists_isEquivalence_compStruct [Quasicategory S] [InnerFibration p]
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge x z} (hf : f.IsCoCartesian p)
    (hg : g.IsCoCartesian p) (h : p.app _ g.edge = p.app _ f.edge) :
    ∃ u : X.Edge y z, u.IsEquivalence ∧ p.app _ u.edge = S.σ 0 (p.app _ y) ∧
      Nonempty (CompStruct f u g) := by
  have := quasicategory_of_innerFibration p
  obtain ⟨u, c, hc⟩ := hf.exists_compStruct g h
  have hu : p.app _ u.edge = S.σ 0 (p.app _ y) := by
    rw [← c.d₀, δ_naturality_apply, hc]
    refine (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans ?_
    rw [← δ_naturality_apply, f.tgt_eq]
  refine ⟨u, ?_, hu, ⟨c⟩⟩
  refine (hf.right_of_compStruct_of_exists_lift hg c
    ⟨y, .id y, (isEquivalence_id y).isCoCartesian p, ?_⟩).isEquivalence_of_app_edge_eq hu
  rw [hu, id_edge, σ_naturality_apply]

/-- Two Cartesian edges with the same target and the same image differ by an equivalence. -/
theorem IsCartesian.exists_isEquivalence_compStruct [Quasicategory S] [InnerFibration p]
    {x y z : X _⦋0⦌} {f : Edge y x} {g : Edge z x} (hf : f.IsCartesian p)
    (hg : g.IsCartesian p) (h : p.app _ g.edge = p.app _ f.edge) :
    ∃ u : X.Edge z y, u.IsEquivalence ∧ p.app _ u.edge = S.σ 0 (p.app _ y) ∧
      Nonempty (CompStruct u f g) := by
  have := quasicategory_of_innerFibration p
  rw [isCartesian_iff_isCoCartesian_opEquiv] at hf hg
  obtain ⟨u, hu, hpu, ⟨c⟩⟩ := hf.exists_isEquivalence_compStruct hg (by
    simp only [opEquiv_edge, opFunctor_map, Equiv.apply_symm_apply, h])
  obtain ⟨v, rfl⟩ := opEquiv.surjective u
  refine ⟨v, (isEquivalence_opEquiv_iff v).1 hu, ?_, ⟨CompStruct.opEquiv.symm c⟩⟩
  rw [opEquiv_edge] at hpu
  exact (congrArg S.opObjEquiv hpu).trans
    (σ_opObjEquiv S 0 (S.opObjEquiv.symm (p.app _ y))).symm

variable {X' S' : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'} {b : S' ⟶ S}

/-- A coCartesian edge of a base change maps to a coCartesian edge, provided that its image in the
base has a coCartesian lift with the same source. -/
theorem IsCoCartesian.map_of_isPullback [Quasicategory S] [Quasicategory S'] [InnerFibration p]
    (sq : IsPullback t p' p b) {x y : X' _⦋0⦌} {f : Edge x y} (hf : f.IsCoCartesian p')
    (hl : ∃ (z : X _⦋0⦌) (g : Edge (t.app _ x) z), g.IsCoCartesian p ∧
      p.app _ g.edge = p.app _ (t.app _ f.edge)) : (f.map t).IsCoCartesian p := by
  have := InnerFibration.of_isPullback sq
  have := quasicategory_of_innerFibration p
  have := quasicategory_of_innerFibration p'
  obtain ⟨z, g, hg, hge⟩ := hl
  have hw (k : SimplexCategoryᵒᵖ) (s : X'.obj k) :
      p.app _ (t.app _ s) = b.app _ (p'.app _ s) := by
    simpa using ConcreteCategory.congr_hom (NatTrans.congr_app sq.w k) s
  -- The lift of `g` to the base change.
  let l := sq.lift (yonedaEquiv.symm g.edge) (yonedaEquiv.symm (p'.app _ f.edge))
    (yonedaEquiv.injective (by simp [yonedaEquiv_comp, hge, hw]))
  have hlt : l ≫ t = yonedaEquiv.symm g.edge := sq.lift_fst _ _ _
  have hlp : l ≫ p' = yonedaEquiv.symm (p'.app _ f.edge) := sq.lift_snd _ _ _
  have hle : t.app _ (yonedaEquiv l) = g.edge := by
    rw [← yonedaEquiv_comp, hlt, Equiv.apply_symm_apply]
  have hle' : p'.app _ (yonedaEquiv l) = p'.app _ f.edge := by
    rw [← yonedaEquiv_comp, hlp, Equiv.apply_symm_apply]
  have hsrc : X'.δ 1 (yonedaEquiv l) = x := by
    refine yonedaEquiv.symm.injective (sq.hom_ext (yonedaEquiv.injective ?_)
      (yonedaEquiv.injective ?_))
    · simp [δ_naturality_apply, hle]
    · simp only [yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
      rw [δ_naturality_apply, hle', ← δ_naturality_apply, f.src_eq]
  let g' : Edge x (X'.δ 0 (yonedaEquiv l)) := Edge.mk (yonedaEquiv l) hsrc rfl
  have hg' : g'.IsCoCartesian p' := .of_isPullback sq (hg.of_edge_eq (by simp [g', hle]))
  obtain ⟨u, hu, -, ⟨c⟩⟩ := hg'.exists_isEquivalence_compStruct hf (by simp [g', hle'])
  exact (hg.of_edge_eq (f' := g'.map t) (by simp [g', hle])).of_compStruct
    ((hu.map t).isCoCartesian p) (c.map t)

/-- A Cartesian edge of a base change maps to a Cartesian edge, provided that its image in the
base has a Cartesian lift with the same target. -/
theorem IsCartesian.map_of_isPullback [Quasicategory S] [Quasicategory S'] [InnerFibration p]
    (sq : IsPullback t p' p b) {x y : X' _⦋0⦌} {f : Edge x y} (hf : f.IsCartesian p')
    (hl : ∃ (z : X _⦋0⦌) (g : Edge z (t.app _ y)), g.IsCartesian p ∧
      p.app _ g.edge = p.app _ (t.app _ f.edge)) : (f.map t).IsCartesian p := by
  obtain ⟨z, g, hg, hge⟩ := hl
  rw [isCartesian_iff_isCoCartesian_opEquiv] at hf hg ⊢
  exact (hf.map_of_isPullback (sq.map opFunctor) ⟨_, opEquiv g, hg, by
    rw [opEquiv_edge f]
    exact (congrArg _ (opEquiv_edge g)).trans (congrArg S.opObjEquiv.symm hge)⟩).of_edge_eq
    (opEquiv_map_edge f t).symm

end SSet.Edge
