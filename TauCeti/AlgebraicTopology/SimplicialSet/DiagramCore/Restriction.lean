/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.StrictGluing
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration
import TauCeti.CategoryTheory.Adhesive.PullbackHom

/-!
# Cancellation of trivial fibrations after restriction

For a tower of subcomplexes, restriction to the bottom stage can be easier to
control than restriction to the preceding stage. We show how to recover the latter
by lifting a path in a fiber of a pullback-hom. This is the cancellation needed
at successor stages in the proof of Liu–Zheng Theorem 5.1.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294.
-/

open CategoryTheory Simplicial MonoidalClosed MorphismProperty

universe u

namespace SSet

variable {X Y A B L K Q : SSet.{u}}

/-- Two vertices with the same image under a trivial fibration are joined by a
path in the core lying over the constant path at their common image. -/
public theorem exists_core_path_of_rlp_monomorphisms [X.Quasicategory] {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) (a b : Δ[0] ⟶ X.core)
    (h : a ≫ core.map p = b ≫ core.map p) :
    ∃ H : Δ[1] ⟶ X.core, stdSimplex.δ 1 ≫ H = a ∧ stdSimplex.δ 0 ≫ H = b ∧
      H ≫ core.map p = stdSimplex.isTerminalObj₀.from _ ≫ a ≫ core.map p := by
  have := (rlp_monomorphisms_iff.1 hp).1
  let x := yonedaEquiv (a ≫ X.core.ι)
  let y := yonedaEquiv (b ≫ X.core.ι)
  have e : p.app _ x = p.app _ y := by
    dsimp only [x, y]
    rw [← yonedaEquiv_comp, ← yonedaEquiv_comp, Category.assoc, Category.assoc,
      ← core.map_ι, ← Category.assoc, h, Category.assoc]
  obtain ⟨d, hd⟩ := exists_edge_map_eq_of_rlp_monomorphisms hp
    ((Edge.id (p.app _ x)).ofEq rfl e)
  have hde : d.IsEquivalence := by
    rw [← Edge.isEquivalence_map_iff_of_rightFibration p, hd, Edge.isEquivalence_ofEq_iff]
    exact Edge.isEquivalence_id _
  have hr : Subcomplex.range (yonedaEquiv.symm d.edge) ≤ X.core := by
    rw [range_le_core_iff_isEquivalence_yonedaEquiv, Equiv.apply_symm_apply]
    exact (Edge.isEquivalence_mk'_edge_iff d).mpr hde
  refine ⟨Subcomplex.lift _ hr, ?_, ?_, ?_⟩
  · rw [← cancel_mono X.core.ι, Category.assoc, Subcomplex.lift_ι,
      stdSimplex.δ_comp_yonedaEquiv_symm, d.src_eq]
    exact yonedaEquiv.symm_apply_apply _
  · rw [← cancel_mono X.core.ι, Category.assoc, Subcomplex.lift_ι,
      stdSimplex.δ_comp_yonedaEquiv_symm, d.tgt_eq]
    exact yonedaEquiv.symm_apply_apply _
  · have hd' : (d.map p).edge = (Edge.id (p.app _ x)).edge :=
      (congrArg Edge.edge hd).trans (Edge.ofEq_edge _ _ _)
    rw [← cancel_mono Y.core.ι, Category.assoc, Category.assoc, Category.assoc, core.map_ι,
      Subcomplex.lift_ι_assoc, yonedaEquiv_symm_comp, ← Edge.map_edge, hd',
      Edge.id_edge, σ_zero_eq_yonedaEquiv_const, Equiv.symm_apply_apply]
    rw [← Category.assoc a, ← yonedaEquiv.symm_apply_apply (a ≫ X.core.ι),
      yonedaEquiv_symm_zero, const_comp, comp_const]

namespace diagramCore

/-- Two lifts along a trivial fibration that agree on a subcomplex are joined by
a path of lifts fixed on the subcomplex. -/
public theorem exists_core_path_relative [X.Quasicategory] (j : A ⟶ B) [Mono j] {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) (a b : B ⟶ X)
    (hj : j ≫ a = j ≫ b) (he : a ≫ p = b ≫ p) :
    ∃ H : Δ[1] ⟶ ((ihom B).obj X).core,
      stdSimplex.δ 1 ≫ H = vertex a ∧ stdSimplex.δ 0 ≫ H = vertex b ∧
      H ≫ core.map ((pre j).app X) = stdSimplex.isTerminalObj₀.from _ ≫ vertex (j ≫ a) ∧
      H ≫ core.map ((ihom B).map p) = stdSimplex.isTerminalObj₀.from _ ≫ vertex (a ≫ p) := by
  let P := Functor.PullbackObjObj.ofHasPullback internalHom j p
  let π : (ihom B).obj X ⟶ P.pt := P.π
  let p₁ : P.pt ⟶ (ihom A).obj X := P.fst
  let p₂ : P.pt ⟶ (ihom B).obj Y := P.snd
  have h₁ : π ≫ p₁ = (pre j).app X := P.π_fst
  have h₂ : π ≫ p₂ = (ihom B).map p := P.π_snd
  have e : vertex a ≫ core.map π = vertex b ≫ core.map π := by
    rw [← cancel_mono P.pt.core.ι, Category.assoc, Category.assoc, core.map_ι]
    apply P.hom_ext
    · change (_ ≫ _ ≫ π) ≫ p₁ = (_ ≫ _ ≫ π) ≫ p₁
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, h₁,
        ← core.map_ι, ← Category.assoc, ← Category.assoc, vertex_comp_pre, vertex_comp_pre, hj]
    · change (_ ≫ _ ≫ π) ≫ p₂ = (_ ≫ _ ≫ π) ≫ p₂
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, h₂,
        ← core.map_ι, ← Category.assoc, ← Category.assoc, vertex_comp_ihom_map,
        vertex_comp_ihom_map, he]
  obtain ⟨H, ha, hb, h⟩ := exists_core_path_of_rlp_monomorphisms (p := π)
    (P.rlp_monomorphisms hp) (vertex a) (vertex b) e
  refine ⟨H, ha, hb, ?_, ?_⟩
  · rw [← h₁, core.map_comp, ← Category.assoc, h, Category.assoc, Category.assoc,
      ← core.map_comp, h₁, vertex_comp_pre]
  · rw [← h₂, core.map_comp, ← Category.assoc, h, Category.assoc, Category.assoc,
      ← core.map_comp, h₂, vertex_comp_ihom_map]

end diagramCore

open diagramCore in
/-- A restriction to a subcomplex is a trivial fibration if it becomes one after
postcomposition with a trivial fibration. -/
public theorem rlp_monomorphisms_pre_app_of_comp [Q.Quasicategory] (f : L ⟶ K) [Mono f]
    (p : (ihom L).obj Q ⟶ Y) (hp : (monomorphisms SSet.{u}).rlp p)
    (hfp : (monomorphisms SSet.{u}).rlp ((pre f).app Q ≫ p)) :
    (monomorphisms SSet.{u}).rlp ((pre f).app Q) := by
  intro A B j (_ : Mono j)
  have := hfp j (monomorphisms.infer_property j)
  refine ⟨fun {v a} sq ↦ ?_⟩
  have sq' : CommSq v j ((pre f).app Q ≫ p) (a ≫ p) := ⟨sq.w_assoc p⟩
  obtain ⟨H, h₀, h₁, he, -⟩ := exists_core_path_relative j hp a (sq'.lift ≫ (pre f).app Q)
    (by rw [← Category.assoc, sq'.fac_left, sq.w]) (by rw [Category.assoc, sq'.fac_right])
  have ht : ∀ i : Fin 2, stdSimplex.δ i ≫ stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 Δ[0] :=
    fun _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨u, hu, hu'⟩ := exists_comp_eq_of_core_paths f j v a sq'.lift
    (stdSimplex.isTerminalObj₀.from _ ≫ vertex v) H
    (by rw [← Category.assoc, ht, Category.id_comp])
    (by rw [← Category.assoc, ht, Category.id_comp, sq'.fac_left]) h₀ h₁
    (by rw [he, Category.assoc, vertex_comp_ihom_map, sq.w])
  exact ⟨⟨{ l := u, fac_left := hu, fac_right := hu' }⟩⟩

end SSet
