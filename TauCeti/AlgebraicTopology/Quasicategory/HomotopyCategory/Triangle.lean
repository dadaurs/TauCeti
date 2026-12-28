/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits

/-!
# Detecting faithfulness by reflecting fillers of triangles

A functor of quasicategories induces a faithful functor on homotopy categories
precisely when a triangle admits a filler as soon as its image does. The given
filler of the image need not lift.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 1.9, condition (2).
-/

public section

open CategoryTheory Simplicial

universe u

namespace SSet

variable {X Y : SSet.{u}}

namespace boundary

variable {x y z : X _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
  {b : (∂Δ[2] : SSet) ⟶ X}

/-- The sides of a triangle, in the order $01,12,02$. -/
structure HasSides (b : (∂Δ[2] : SSet) ⟶ X) (e : Edge x y) (f : Edge y z)
    (g : Edge x z) : Prop where
  d₂ : yonedaEquiv (ι 2 ≫ b) = e.edge
  d₀ : yonedaEquiv (ι 0 ≫ b) = f.edge
  d₁ : yonedaEquiv (ι 1 ≫ b) = g.edge

lemma HasSides.map (h : HasSides b e f g) (p : X ⟶ Y) :
    HasSides (b ≫ p) (e.map p) (f.map p) (g.map p) := by
  constructor <;> rw [← Category.assoc, yonedaEquiv_comp, Edge.map_edge]
  · rw [h.d₂]
  · rw [h.d₀]
  · rw [h.d₁]

/-- Every map out of the boundary of the two-simplex determines a triangle of edges. -/
lemma exists_sides (b : (∂Δ[2] : SSet) ⟶ X) :
    ∃ (x y z : X _⦋0⦌) (e : Edge x y) (f : Edge y z) (g : Edge x z), HasSides b e f g := by
  let a (j : Fin 3) := yonedaEquiv (ι j ≫ b)
  have h := IsCompatible.of_hom b
  have h₀ : X.δ 0 (a 0) = X.δ 0 (a 1) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg yonedaEquiv (h.δ_pred_comp 0 1)
  have h₁ : X.δ 1 (a 0) = X.δ 0 (a 2) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg yonedaEquiv (h.δ_pred_comp 0 2)
  have h₂ : X.δ 1 (a 1) = X.δ 1 (a 2) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg yonedaEquiv (h.δ_pred_comp 1 2)
  exact ⟨_, _, _, Edge.mk' (a 2), Edge.mk (a 0) h₁ h₀, Edge.mk (a 1) h₂ rfl, rfl, rfl, rfl⟩

/-- A triangle of edges gives a map from the boundary of the two-simplex. -/
lemma exists_hasSides (e : Edge x y) (f : Edge y z) (g : Edge x z) :
    ∃ b : (∂Δ[2] : SSet) ⟶ X, HasSides b e f g := by
  let a : Fin 3 → (Δ[1] ⟶ X) :=
    ![yonedaEquiv.symm f.edge, yonedaEquiv.symm g.edge, yonedaEquiv.symm e.edge]
  have h : boundary.IsCompatible a := by
    rw [isCompatible_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> try contradiction
    · exact (stdSimplex.δ_comp_yonedaEquiv_symm f.edge 0).trans
        ((congrArg yonedaEquiv.symm (f.tgt_eq.trans g.tgt_eq.symm)).trans
          (stdSimplex.δ_comp_yonedaEquiv_symm g.edge 0).symm)
    · exact (stdSimplex.δ_comp_yonedaEquiv_symm f.edge 1).trans
        ((congrArg yonedaEquiv.symm (f.src_eq.trans e.tgt_eq.symm)).trans
          (stdSimplex.δ_comp_yonedaEquiv_symm e.edge 0).symm)
    · exact (stdSimplex.δ_comp_yonedaEquiv_symm g.edge 1).trans
        ((congrArg yonedaEquiv.symm (g.src_eq.trans e.src_eq.symm)).trans
          (stdSimplex.δ_comp_yonedaEquiv_symm e.edge 1).symm)
  refine ⟨h.desc, ?_⟩
  constructor <;> rw [h.ι_desc] <;> exact Equiv.apply_symm_apply _ _

/-- A triangle in a quasicategory admits a filler if and only if its sides
satisfy the composition relation in the homotopy category. -/
lemma HasSides.exists_extension_iff [X.Quasicategory] (h : HasSides b e f g) :
    (∃ t : Δ[2] ⟶ X, ∂Δ[2].ι ≫ t = b) ↔
      HomotopyCategory.homMk e ≫ HomotopyCategory.homMk f = HomotopyCategory.homMk g := by
  rw [HomotopyCategory.homMk_comp_homMk_eq_iff]
  constructor
  · rintro ⟨t, ht⟩
    have w := (eq_ι_comp_iff b t).mp ht.symm
    exact ⟨.mk (yonedaEquiv t) ((w 2).symm.trans h.d₂) ((w 0).symm.trans h.d₀)
      ((w 1).symm.trans h.d₁)⟩
  · rintro ⟨t⟩
    refine ⟨yonedaEquiv.symm t.simplex, ((eq_ι_comp_iff _ _).mpr fun i ↦ ?_).symm⟩
    rw [Equiv.apply_symm_apply]
    fin_cases i
    · exact h.d₀.trans t.d₀.symm
    · exact h.d₁.trans t.d₁.symm
    · exact h.d₂.trans t.d₂.symm

end boundary

/-- Liu–Zheng's dimension-two test for faithfulness on homotopy categories. -/
theorem faithful_mapHomotopyCategory_iff_boundary_two [X.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y) :
    (mapHomotopyCategory p).Faithful ↔
      ∀ (b : (∂Δ[2] : SSet) ⟶ X) (v : Δ[2] ⟶ Y), b ≫ p = ∂Δ[2].ι ≫ v →
        ∃ u : Δ[2] ⟶ X, ∂Δ[2].ι ≫ u = b := by
  constructor
  · intro _ b v hv
    obtain ⟨_, _, _, _, _, _, h⟩ := boundary.exists_sides b
    apply h.exists_extension_iff.mpr
    apply (mapHomotopyCategory p).map_injective
    rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
      mapHomotopyCategory_map_homMk]
    exact (h.map p).exists_extension_iff.mp ⟨v, hv.symm⟩
  · intro h
    refine ⟨fun {a b} ↦ ?_⟩
    induction a with | mk x => ?_
    induction b with | mk y => ?_
    intro α β hα
    obtain ⟨e, rfl⟩ := HomotopyCategory.homMk_surjective α
    obtain ⟨g, rfl⟩ := HomotopyCategory.homMk_surjective β
    obtain ⟨t, ht⟩ := boundary.exists_hasSides (Edge.id x) e g
    obtain ⟨v, hv⟩ := (ht.map p).exists_extension_iff.mpr
      (by rw [Edge.map_id, HomotopyCategory.homMk_id, Category.id_comp]; exact hα)
    have he := ht.exists_extension_iff.mp (h t v hv.symm)
    rwa [HomotopyCategory.homMk_id, Category.id_comp] at he

end SSet
