/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Finite
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder

/-!
# Finite limits over a base

Let `E` be a class of edges of a quasicategory `C` such that `(C, E)` is a geometric setup: `E`
contains the equivalences, is closed under composition and stable under base change, the
pullbacks along edges of `E` exist, and `E` contains the diagonals of its members. Let `z` be a
vertex of `C` and let `q` be a finite diagram in the slice `C_{/z}` whose structure maps `q y ⟶ z`
lie in `E`. Then the underlying diagram in `C`, of shape `Y ⋆ Δ[0]` and with value `z` at the cone
point, has a limit, and the limit maps to `z` by an edge of `E`
(`SSet.IsGeometricSetup.exists_isLimit_of_finite_over`). The case of a two-element discrete `Y` is
the existence of pullbacks along edges of `E`.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 4.4.2.4.
-/

public section

universe u

open CategoryTheory MorphismProperty Simplicial Opposite

namespace SSet

variable {C K L : SSet.{u}}

/-- The inclusion `A ⟶ A ⋆ Δ[0]` is left anodyne if `A` has a vertex whose inclusion is anodyne. -/
lemma join.leftAnodyneExtensions_inl_of_anodyneExtensions {A : SSet.{u}} {x : Δ[0] ⟶ A}
    (hx : anodyneExtensions x) (B : SSet.{u}) : leftAnodyneExtensions (join.inl A B) := by
  have := join.isIso_inl (K := A) (Subcomplex.not_nonempty_bot (X := B))
  rw [← Category.id_comp (join.inl A B), ← join.inl_map (𝟙 A) (⊥ : B.Subcomplex).ι,
    cancel_left_of_respectsIso leftAnodyneExtensions.{u}]
  exact join.leftAnodyneExtensions_map_id _ hx

/-- The edge of a join between two vertices, in terms of the decomposition `Δ[0] ⋆ Δ[0] ≅ Δ[1]`. -/
lemma join.yonedaEquiv_stdSimplexIso_inv_comp_map (x : K _⦋0⦌) (y : L _⦋0⦌) :
    yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫
      join.map (yonedaEquiv.symm x) (yonedaEquiv.symm y)) = (join.edgeMk x y).edge := by
  apply join.objEquiv.injective
  rw [join.objEquiv_edgeMk_edge, yonedaEquiv_comp, join.objEquiv_map_app]
  refine JoinData.ext ?_ (fun _ _ _ _ ↦ ?_) (fun _ _ _ _ ↦ ?_)
  · rw [JoinData.postcomp_p]
    apply yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun j ↦ ?_
    have h : (join.objEquiv (yonedaEquiv (join.stdSimplexIso.{u} 0 0).inv)).p =
        (join.stdSimplexIso 0 0).inv ≫ join.π _ _ := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, join.π_app]
    rw [h]
    refine (join.yonedaEquiv_stdSimplexIso_inv_comp_π (n := 0) (m := 0) j).trans ?_
    fin_cases j <;> rfl
  · rw [JoinData.postcomp_left_app]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (yonedaEquiv_symm_zero x) _) _
  · rw [JoinData.postcomp_right_app]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (yonedaEquiv_symm_zero y) _) _

/-- The inclusion of the vertex `1` into the cospan `Λ[2, 2]` is anodyne. -/
lemma anodyneExtensions_horn₂₂_vertex_one :
    anodyneExtensions (stdSimplex.δ 1 ≫ horn₂₂.ι₁₂ : (Δ[0] : SSet.{u}) ⟶ Λ[2, 2]) :=
  anodyneExtensions.comp_mem _ _ (anodyneExtensions_δ 1)
    (anodyneExtensions.of_isPushout horn₂₂.isPushout.flip (anodyneExtensions_δ 0))

namespace slice

/-- The two descriptions of the edges of a cone agree. -/
lemma leg_eq_edge {p : K ⟶ C} (c : (slice p) _⦋0⦌) (k : K _⦋0⦌) : leg c k = edge c k := by
  ext1
  rw [leg_edge, edge_edge, yonedaEquiv_symm_zero]

/-- The structure maps of a diagram in a slice are the edges to the cone point in the
corresponding diagram of shape `Y ⋆ K`. -/
lemma leg_app_edge {Y : SSet.{u}} {p : K ⟶ C} (q : Y ⟶ slice p) (y : Y _⦋0⦌) (k : K _⦋0⦌) :
    (leg (q.app _ y) k).edge = ((join.edgeMk y k).map (homEquiv q).val).edge := by
  rw [leg_edge, objEquiv_app_coe, ← join.map_comp_assoc, Category.id_comp, Category.comp_id,
    Edge.map_edge, ← join.yonedaEquiv_stdSimplexIso_inv_comp_map, ← yonedaEquiv_comp,
    Category.assoc]

end slice

namespace IsGeometricSetup

variable {E : Set (C _⦋1⦌)}

open slice

variable [Quasicategory C] (hE : IsGeometricSetup C E)
include hE

/-- **Finite limits over a base.** Let `(C, E)` be a geometric setup on a quasicategory and let `q`
be a finite diagram in `C_{/z}` with structure maps in `E`. The underlying diagram in `C`, with
value `z` at the cone point, has a limit, which maps to `z` by an edge of `E`. -/
theorem exists_isLimit_of_finite_over {Y : SSet.{u}} [Y.Finite] {z : Δ[0] ⟶ C} (q : Y ⟶ slice z)
    (k : Δ[0] _⦋0⦌) (hq : ∀ y, (leg (q.app _ y) k).edge ∈ E) :
    ∃ d : (slice (homEquiv q).val) _⦋0⦌, IsLimit _ d ∧
      (leg d ((join.inr Y Δ[0]).app _ k)).edge ∈ E := by
  let P : (slice z) _⦋0⦌ → Prop := fun x ↦ (leg x k).edge ∈ E
  have key {Y : SSet.{u}} (q : Y ⟶ slice z) (d : (slice (homEquiv q).val) _⦋0⦌) :
      (leg ((π q).app _ ((iteratedIso q).inv.app _ d)) k).edge =
        (leg d ((join.inr Y Δ[0]).app _ k)).edge := by
    have h := congrArg (fun g ↦ g.app (op ⦋0⦌) ((iteratedIso q).inv.app _ d))
      (iteratedIso_hom_map_inr q)
    have h' : (π q).app _ ((iteratedIso q).inv.app _ d) =
        (map (join.inr Y Δ[0]) (𝟙 C) (by simp [(homEquiv q).property])).app _ d := by
      rw [← h]
      simp
    rw [h', leg_eq_edge, leg_eq_edge, edge_map_app]
    rfl
  have hP : IsClosedUnderEquivalences P := isClosedUnderEquivalences_iff.2 fun x y e he hx ↦
    hE.mem_of_compStruct (legCompStruct he.invStruct.inv k)
      (hE.mem_of_isEquivalence _ (he.invStruct.invStructInv.isEquivalence.map (π z))) hx
  -- A cospan over `z` has a pullback in `C`, which is also a limit of the cospan with `z`.
  have hpull (q : (Λ[2, 2] : SSet.{u}) ⟶ slice z) (hq : ∀ k, P (q.app _ k)) :
      ∃ c, IsLimit q c ∧ P ((π q).app _ c) := by
    let r := join.inl _ _ ≫ (homEquiv q).val
    have hr : r = q ≫ π z := (comp_π q).symm
    have h₁₂ : yonedaEquiv (horn₂₂.ι₁₂ ≫ r) ∈ E := by
      have := legCompStruct (horn₂₂.edge₁₂.map q) k
      have h := hE.mem_of_postcomp this (hq _) (hq _)
      rw [Edge.map_edge, Edge.map_edge, horn₂₂.edge₁₂_edge, ← yonedaEquiv_comp,
        ← yonedaEquiv_comp, Category.assoc] at h
      rwa [hr]
    obtain ⟨σ, hσr, hσ⟩ := hE.exists_isPullbackSquare r h₁₂
    let c₀ : (slice r) _⦋0⦌ :=
      slice.objEquiv.symm ⟨square.coneIso.hom ≫ σ, (square.cospan_def σ).symm.trans hσr⟩
    have hc₀ : (slice.objEquiv c₀).val = square.coneIso.hom ≫ σ :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hlim : IsLimit r c₀ := (isPullbackSquare_iff_isLimit hσr).1 hσ
    have hrlp := rlp_map_of_leftAnodyneExtensions (homEquiv q).val
      (join.leftAnodyneExtensions_inl_of_anodyneExtensions
        anodyneExtensions_horn₂₂_vertex_one Δ[0])
    obtain ⟨d, hd⟩ := exists_app_eq_of_rlp hrlp c₀
    refine ⟨(iteratedIso q).inv.app _ d,
      (isLimit_iff _).2 ((isTerminalVertex_iff_of_iso (iteratedIso q).symm d).2
        ((isTerminalVertex_iff_of_rlp_monomorphisms hrlp d).1
          (hd ▸ (isLimit_iff _).1 hlim))), ?_⟩
    change (leg _ k).edge ∈ E
    rw [key]
    let y : (Λ[2, 2] : SSet.{u}) _⦋0⦌ := horn.const 0 2 0 _
    refine hE.mem_of_compStruct (legMapCompStruct d (join.edgeMk y k)) ?_ ?_
    · have h : (leg c₀ y).edge = (leg d ((join.inl _ _).app _ y)).edge := by
        rw [← hd, leg_eq_edge, leg_eq_edge, edge_map_app]
        rfl
      rw [← h, square.leg_horn_const_zero_edge hc₀]
      refine hE.mem_of_isPullbackSquare hσ ?_
      rwa [square.edgeFst_edge, ← square.ι_zero_comp_cospan, hσr]
    · rw [← leg_app_edge]
      exact hq _
  have hterminal : ∃ x, (slice z).IsTerminalVertex x ∧ P x := by
    obtain ⟨c, hc⟩ : ∃ c, IsLimit z c := exists_isLimit_stdSimplex z
    exact ⟨c, (isLimit_iff _).1 hc, hE.mem_of_isEquivalence _
      (leg_eq_edge c k ▸ (isLimit_iff_isEquivalence_edge c k).1 hc)⟩
  obtain ⟨c, hc, hcP⟩ := exists_isLimit_of_finite_of_mem hP hpull hterminal q hq
  obtain ⟨d, rfl⟩ : ∃ d, (iteratedIso q).inv.app _ d = c :=
    ⟨(iteratedIso q).hom.app _ c, by simp⟩
  exact ⟨d, (isLimit_iff _).2 ((isTerminalVertex_iff_of_iso (iteratedIso q).symm d).1
    ((isLimit_iff _).1 hc)), key q d ▸ hcP⟩

end IsGeometricSetup

end SSet
