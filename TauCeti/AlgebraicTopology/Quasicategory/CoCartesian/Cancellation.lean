/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
public import TauCeti.AlgebraicTopology.Quasicategory.Core
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.InnerFibration

/-!
# Left cancellation of coCartesian edges

Let `p : X ⟶ S` be a coCartesian fibration over a quasicategory. If the first edge and the long edge
of a triangle in `X` are `p`-coCartesian, then so is the second edge. It is enough that `p` is an
inner fibration for which the image of the second edge has a coCartesian lift.

For the proof, the second edge is compared with a coCartesian lift of its image. Uniqueness of
coCartesian lifts makes the comparison an equivalence.

## Main results

* `SSet.Edge.IsCoCartesian.right_of_compStruct`, and the more general
  `SSet.Edge.IsCoCartesian.right_of_compStruct_of_exists_lift`.
* `SSet.Edge.IsCartesian.left_of_compStruct_of_exists_lift`: the dual statement.
* `SSet.Edge.IsCoCartesian.isEquivalence_of_app_edge_eq`: a coCartesian edge over an identity is an
  equivalence.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.1.7 (dually).
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.Edge

variable {X S : SSet.{u}} {p : X ⟶ S} [Quasicategory S] {x y z : X _⦋0⦌}
  {f : Edge x y} {g : Edge y z} {h : Edge x z}

section InnerFibration

variable [InnerFibration p]

omit [Quasicategory S] [InnerFibration p] in
/-- A coCartesian edge over an identity is an equivalence. -/
theorem IsCoCartesian.isEquivalence_of_app_edge_eq {s : S _⦋0⦌} {f : X.Edge x y}
    (hf : f.IsCoCartesian p) (h : p.app _ f.edge = S.σ 0 s) : f.IsEquivalence := by
  let g := f.toSubcomplex (fiber p s) (mem_fiber_of_app_eq_map p s f.edge (SimplexCategory.σ 0) h)
  exact (isEquivalence_of_map_fiber_ι (p := p) (g := g) hf).map (fiber p s).ι

omit [Quasicategory S] [InnerFibration p] in
/-- A Cartesian edge over an identity is an equivalence. -/
theorem IsCartesian.isEquivalence_of_app_edge_eq {s : S _⦋0⦌} {f : X.Edge x y}
    (hf : f.IsCartesian p) (h : p.app _ f.edge = S.σ 0 s) : f.IsEquivalence := by
  rw [isCartesian_iff_isCoCartesian_opEquiv] at hf
  rw [← isEquivalence_opEquiv_iff]
  refine hf.isEquivalence_of_app_edge_eq (s := S.opObjEquiv.symm s) ?_
  rw [opEquiv_edge, opFunctor_map, Equiv.apply_symm_apply, h]
  exact σ_opObjEquiv S 0 (S.opObjEquiv.symm s)

/-- **Left cancellation.** If the first edge and the long edge of a triangle in the total space of an
inner fibration are coCartesian, and the image of the second edge has a coCartesian lift, then the
second edge is coCartesian. -/
theorem IsCoCartesian.right_of_compStruct_of_exists_lift (hf : f.IsCoCartesian p)
    (hh : h.IsCoCartesian p) (c : CompStruct f g h)
    (hl : ∃ (z' : X _⦋0⦌) (g' : Edge y z'), g'.IsCoCartesian p ∧ p.app _ g'.edge = p.app _ g.edge) :
    g.IsCoCartesian p := by
  have := quasicategory_of_innerFibration p
  obtain ⟨z', g', hg', he⟩ := hl
  have hc₀ : S.δ 0 (p.app _ c.simplex) = p.app _ g.edge := by
    rw [← δ_naturality_apply, c.d₀]
  have hc₁ : S.δ 1 (p.app _ c.simplex) = p.app _ h.edge := by
    rw [← δ_naturality_apply, c.d₁]
  have hc₂ : S.δ 2 (p.app _ c.simplex) = p.app _ f.edge := by
    rw [← δ_naturality_apply, c.d₂]
  obtain ⟨h', c₂, hc₂'⟩ := InnerFibration.exists_compStruct p (p.app _ c.simplex) f g' hc₂
    (hc₀.trans he.symm)
  have hh' := hf.of_compStruct hg' c₂
  have hhh : p.app _ h'.edge = p.app _ h.edge := by
    rw [← c₂.d₁, δ_naturality_apply, hc₂', hc₁]
  have hz : p.app _ z' = p.app _ z := by
    rw [← g'.tgt_eq, ← g.tgt_eq, δ_naturality_apply, δ_naturality_apply, he]
  -- The comparison of the two coCartesian edges `h` and `h'`.
  obtain ⟨e', he', d₁, hd₁⟩ := hh.exists_isEquivalence (t := p.app _ z)
    (y := ⟨z, by simp⟩)
    (y' := ⟨z', by simpa using (fiber.basePoint p hz).property⟩) hh' hhh
  obtain ⟨d, hd⟩ := exists_compStruct_of_exists_lift_horn_three_zero p
    (S.σ 2 (p.app _ c.simplex)) c d₁ c₂
    ((δ_comp_σ_of_le_apply (i := (1 : Fin 3)) (j := (1 : Fin 2)) le_rfl _).trans
      ((congrArg (S.σ 1) hc₁).trans hd₁.symm))
    ((δ_comp_σ_self_apply (2 : Fin 3) _).trans hc₂'.symm)
    (δ_comp_σ_succ_apply (2 : Fin 3) _)
    fun σ₀ hσ₀ hτ ↦ hf.exists_lift_horn_zero σ₀ hσ₀ _ hτ
  obtain ⟨e, c₁, hc₁'⟩ := hg'.exists_compStruct g he.symm
  obtain ⟨i, -⟩ := hg'.exists_compStruct_id c₁ d hc₁' (hd.trans
    ((δ_comp_σ_of_le_apply (i := (0 : Fin 3)) (j := (1 : Fin 2)) (by decide) _).trans
      (congrArg (S.σ 1) (hc₀.trans he.symm))))
  have hi : e.IsEquivalence := by
    have h₁ := he'.map (fiber p (p.app _ z)).ι
    rw [isEquivalence_iff_isIso_homotopyCategoryHomMk] at h₁ ⊢
    have h₂ := (HomotopyCategory.homMk_comp_homMk i).trans (HomotopyCategory.homMk_id _)
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h₁ (h₂ ▸ IsIso.id _)
  exact hg'.of_compStruct (hi.isCoCartesian p) c₁

/-- **Right cancellation.** If the second edge and the long edge of a triangle in the total space of
an inner fibration are Cartesian, and the image of the first edge has a Cartesian lift, then the
first edge is Cartesian. -/
theorem IsCartesian.left_of_compStruct_of_exists_lift (hg : g.IsCartesian p)
    (hh : h.IsCartesian p) (c : CompStruct f g h)
    (hl : ∃ (x' : X _⦋0⦌) (f' : Edge x' y), f'.IsCartesian p ∧ p.app _ f'.edge = p.app _ f.edge) :
    f.IsCartesian p := by
  obtain ⟨x', f', hf', he⟩ := hl
  rw [isCartesian_iff_isCoCartesian_opEquiv] at hg hh hf' ⊢
  exact hg.right_of_compStruct_of_exists_lift hh (CompStruct.opEquiv c)
    ⟨_, _, hf', by
      rw [opEquiv_edge, opEquiv_edge, opFunctor_map, opFunctor_map]
      exact congrArg S.opObjEquiv.symm he⟩

end InnerFibration

variable [CoCartesianFibration p]

/-- **Left cancellation.** If the first edge and the long edge of a triangle in the total space of a
coCartesian fibration are coCartesian, then the second edge is coCartesian. -/
theorem IsCoCartesian.right_of_compStruct (hf : f.IsCoCartesian p) (hh : h.IsCoCartesian p)
    (c : CompStruct f g h) : g.IsCoCartesian p := by
  obtain ⟨z', g', hg', he⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := p) (g.map p)
  rw [map_edge, map_edge] at he
  exact hf.right_of_compStruct_of_exists_lift hh c ⟨z', g', hg', he⟩

end SSet.Edge
