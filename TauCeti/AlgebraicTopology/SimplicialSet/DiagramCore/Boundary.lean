/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Triangle
public import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.Edge

/-!
# Lifting up to equivalence and homotopy categories

For a functor of quasicategories, lifting vertices up to equivalence is essential
surjectivity. Lifting edges with given endpoints up to equivalence relative to
their endpoints is fullness. Together with reflection of fillers for triangles,
this detects equivalence on homotopy categories.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 1.9.
-/

public section

open CategoryTheory Simplicial MonoidalClosed MonoidalCategory

universe u

namespace SSet

variable {X Y : SSet.{u}}

/-- Lift a simplex with prescribed boundary up to a path in the core of the
diagram quasicategory, constant on the boundary. -/
@[expose]
def LiftsBoundaryUpToEquivalence (p : X ⟶ Y) (l : ℕ) : Prop :=
  ∀ (b : (∂Δ[l] : SSet) ⟶ X) (v : Δ[l] ⟶ Y), b ≫ p = ∂Δ[l].ι ≫ v →
    ∃ u : Δ[l] ⟶ X, ∂Δ[l].ι ≫ u = b ∧ HasRelativeCorePath ∂Δ[l].ι (b ≫ p) v (u ≫ p)

namespace boundary

/-- Every map on the boundary of the interval is given by two vertices. -/
lemma exists_descOne (b : (∂Δ[1] : SSet) ⟶ X) :
    ∃ x y : X _⦋0⦌, b = descOne x y := by
  refine ⟨yonedaEquiv (ι 1 ≫ b), yonedaEquiv (ι 0 ≫ b), hom_ext fun i ↦ ?_⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  · rw [ι_zero_comp_descOne, Equiv.symm_apply_apply]
  · rw [ι_one_comp_descOne, Equiv.symm_apply_apply]

@[reassoc]
lemma descOne_comp (x y : X _⦋0⦌) (p : X ⟶ Y) :
    descOne x y ≫ p = descOne (p.app _ x) (p.app _ y) := by
  apply hom_ext
  intro i
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  · rw [← Category.assoc, ι_zero_comp_descOne, ι_zero_comp_descOne, yonedaEquiv_symm_comp]
  · rw [← Category.assoc, ι_one_comp_descOne, ι_one_comp_descOne, yonedaEquiv_symm_comp]

/-- Extending the two endpoint values is equivalent to specifying an edge. -/
lemma ι_comp_eq_descOne_iff (v : Δ[1] ⟶ X) (x y : X _⦋0⦌) :
    ∂Δ[1].ι ≫ v = descOne x y ↔ ∃ e : Edge x y, v = yonedaEquiv.symm e.edge := by
  rw [eq_comm, eq_ι_comp_iff]
  constructor
  · intro h
    refine ⟨Edge.mk (yonedaEquiv v) ?_ ?_, (yonedaEquiv.symm_apply_apply _).symm⟩
    · simpa only [ι_one_comp_descOne, Equiv.apply_symm_apply] using (h 1).symm
    · simpa only [ι_zero_comp_descOne, Equiv.apply_symm_apply] using (h 0).symm
  · rintro ⟨e, rfl⟩ i
    rw [Equiv.apply_symm_apply]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    · rw [ι_zero_comp_descOne, Equiv.apply_symm_apply, e.tgt_eq]
    · rw [ι_one_comp_descOne, Equiv.apply_symm_apply, e.src_eq]

end boundary

open diagramCore in
/-- For the point, a relative core path is simply an equivalence between vertices. -/
theorem hasRelativeCorePath_zero_iff (b : (∂Δ[0] : SSet) ⟶ X) (x y : X _⦋0⦌) :
    HasRelativeCorePath ∂Δ[0].ι b (const x) (const y) ↔
      ∃ e : Edge x y, e.IsEquivalence := by
  let z := stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 1)
  have hc (t : X _⦋0⦌) :
      (constMaps Δ[0] X).app _ t = (ihomObj₀Equiv Δ[0] X).symm (const t) :=
    (Equiv.eq_symm_apply _).mpr (ihomObj₀Equiv_constMaps_app _ _)
  constructor
  · rintro ⟨H, h₀, h₁, -⟩
    let h := H ≫ ((ihom Δ[0]).obj X).core.ι
    have he : (Edge.mk' (yonedaEquiv h)).IsEquivalence :=
      (range_le_core_iff_isEquivalence_yonedaEquiv h).mp
        ((Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le)
    have hs : X.δ 1 (yonedaEquiv (h ≫ evalAt z X)) = x := by
      dsimp only [h]
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc, h₀,
        vertex_ι, yonedaEquiv_comp, Equiv.apply_symm_apply, evalAt_app_ihomObj₀Equiv_symm]
      simp
    have ht : X.δ 0 (yonedaEquiv (h ≫ evalAt z X)) = y := by
      dsimp only [h]
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc, h₁,
        vertex_ι, yonedaEquiv_comp, Equiv.apply_symm_apply, evalAt_app_ihomObj₀Equiv_symm]
      simp
    refine ⟨Edge.mk _ hs ht, (Edge.isEquivalence_iff_of_edge_eq ?_).mpr (he.map (evalAt z X))⟩
    exact yonedaEquiv_comp _ _
  · rintro ⟨e, he⟩
    let d := e.map (constMaps Δ[0] X)
    have hr : Subcomplex.range (yonedaEquiv.symm d.edge) ≤ ((ihom Δ[0]).obj X).core := by
      rw [range_le_core_iff_isEquivalence_yonedaEquiv, Equiv.apply_symm_apply]
      exact (Edge.isEquivalence_mk'_edge_iff d).mpr (he.map _)
    refine ⟨Subcomplex.lift _ hr, ?_, ?_, ?_⟩
    · rw [← cancel_mono ((ihom Δ[0]).obj X).core.ι, Category.assoc, Subcomplex.lift_ι,
        stdSimplex.δ_comp_yonedaEquiv_symm, d.src_eq, hc, vertex_ι]
    · rw [← cancel_mono ((ihom Δ[0]).obj X).core.ι, Category.assoc, Subcomplex.lift_ι,
        stdSimplex.δ_comp_yonedaEquiv_symm, d.tgt_eq, hc, vertex_ι]
    · rw [← cancel_mono ((ihom (∂Δ[0] : SSet)).obj X).core.ι]
      apply uncurry_injective
      have hi : Limits.IsInitial (∂Δ[0] : SSet.{u}) := by
        rw [boundary_zero]
        exact Subcomplex.isInitialBot
      exact (hi.isInitialObj (tensorRight Δ[1]) _).hom_ext _ _

/-- The dimension-zero lifting condition detects essential surjectivity. -/
theorem essSurj_mapHomotopyCategory_iff_boundary_zero [Y.Quasicategory] (p : X ⟶ Y) :
    (mapHomotopyCategory p).EssSurj ↔ LiftsBoundaryUpToEquivalence p 0 := by
  have hi : Limits.IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [boundary_zero]
    exact Subcomplex.isInitialBot
  constructor
  · intro h b v _
    obtain ⟨y, rfl⟩ := yonedaEquiv.symm.surjective v
    obtain ⟨x, e, he⟩ := (essSurj_mapHomotopyCategory_iff p).mp h y
    obtain ⟨d, hd⟩ := HomotopyCategory.nonempty_iso_mk_iff.mp
      ((HomotopyCategory.nonempty_iso_mk_iff.mpr ⟨e, he⟩).map Iso.symm)
    refine ⟨const x, hi.hom_ext _ _, ?_⟩
    rw [yonedaEquiv_symm_zero, const_comp, hasRelativeCorePath_zero_iff]
    exact ⟨d, hd⟩
  · intro h
    refine (essSurj_mapHomotopyCategory_iff p).mpr fun y ↦ ?_
    obtain ⟨u, -, hu⟩ := h (hi.to X) (const y) (hi.hom_ext _ _)
    obtain ⟨x, rfl⟩ := yonedaEquiv.symm.surjective u
    rw [yonedaEquiv_symm_zero, const_comp, hasRelativeCorePath_zero_iff] at hu
    exact ⟨x, HomotopyCategory.nonempty_iso_mk_iff.mp
      ((HomotopyCategory.nonempty_iso_mk_iff.mpr hu).map Iso.symm)⟩

/-- The dimension-one lifting condition detects fullness. -/
theorem full_mapHomotopyCategory_iff_boundary_one [X.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y) :
    (mapHomotopyCategory p).Full ↔ LiftsBoundaryUpToEquivalence p 1 := by
  constructor
  · intro _ b v h
    obtain ⟨x, y, rfl⟩ := boundary.exists_descOne b
    rw [boundary.descOne_comp] at h
    obtain ⟨e, rfl⟩ := (boundary.ι_comp_eq_descOne_iff _ _ _).mp h.symm
    obtain ⟨α, hα⟩ := (mapHomotopyCategory p).map_surjective
      (X := HomotopyCategory.mk x) (Y := HomotopyCategory.mk y) (HomotopyCategory.homMk e)
    obtain ⟨d, rfl⟩ := HomotopyCategory.homMk_surjective α
    refine ⟨yonedaEquiv.symm d.edge, (boundary.ι_comp_eq_descOne_iff _ _ _).mpr ⟨d, rfl⟩, ?_⟩
    rw [boundary.descOne_comp, yonedaEquiv_symm_comp, ← Edge.map_edge,
      ← HomotopyCategory.homMk_eq_iff_hasRelativeCorePath]
    exact hα.symm
  · intro h
    refine ⟨fun {a b} ↦ ?_⟩
    induction a with | mk x => ?_
    induction b with | mk y => ?_
    intro α
    change HomotopyCategory.mk (p.app _ x) ⟶ HomotopyCategory.mk (p.app _ y) at α
    obtain ⟨e, rfl⟩ := HomotopyCategory.homMk_surjective α
    obtain ⟨u, hu, he⟩ := h (boundary.descOne x y) (yonedaEquiv.symm e.edge) (by
      rw [boundary.descOne_comp]
      exact ((boundary.ι_comp_eq_descOne_iff _ _ _).mpr ⟨e, rfl⟩).symm)
    obtain ⟨d, rfl⟩ := (boundary.ι_comp_eq_descOne_iff _ _ _).mp hu
    rw [boundary.descOne_comp, yonedaEquiv_symm_comp, ← Edge.map_edge,
      ← HomotopyCategory.homMk_eq_iff_hasRelativeCorePath] at he
    exact ⟨HomotopyCategory.homMk d, he.symm⟩

/-- A functor of quasicategories induces an equivalence on homotopy categories
exactly when the three boundary tests of Liu–Zheng hold. -/
theorem isEquivalence_mapHomotopyCategory_iff_boundary [X.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y) :
    (mapHomotopyCategory p).IsEquivalence ↔
      LiftsBoundaryUpToEquivalence p 0 ∧ LiftsBoundaryUpToEquivalence p 1 ∧
        ∀ (b : (∂Δ[2] : SSet) ⟶ X) (v : Δ[2] ⟶ Y), b ≫ p = ∂Δ[2].ι ≫ v →
          ∃ u : Δ[2] ⟶ X, ∂Δ[2].ι ≫ u = b := by
  rw [← essSurj_mapHomotopyCategory_iff_boundary_zero, ← full_mapHomotopyCategory_iff_boundary_one,
    ← faithful_mapHomotopyCategory_iff_boundary_two]
  exact ⟨fun _ ↦ ⟨inferInstance, inferInstance, inferInstance⟩, fun ⟨_, _, _⟩ ↦ {}⟩

end SSet
