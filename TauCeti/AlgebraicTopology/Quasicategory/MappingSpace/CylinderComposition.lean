/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Postcomposition
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Cylinder

/-!
# Composition triangles of a natural transformation

Let `H : K ⊗ Δ[1] ⟶ X` be a homotopy from `a` to `b : K ⟶ X`, and let `x` and `y` be vertices of
`K`. For an edge `f : x ⟶ y` of `K`, the square `H (f, -)` contains the composition triangle with
edges `a f : a x ⟶ a y` and `H (y, -) : a y ⟶ b y`, whose long edge is the diagonal of the square.
We construct this as a map `Hom^R_K(x, y) ⟶ Hom^R_X(a x, H (y, -))` to the space of composites with
the edge `H (y, -)`, and identify the resulting map to `Hom_X(a x, b y)` with the diagonal of `H`.

This computes postcomposition with the edge `H (y, -)` on the mapping spaces in the image of `a`,
without choosing composites.

## Main results

* `SSet.rightMappingSpace.exists_cylinder_postcompSpace`: the family of composition triangles.

## References

* J. Lurie, *Higher Topos Theory*, Section 1.2.2 and Proposition 2.4.4.2.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Limits Opposite
  Simplicial SimplexCategory

universe u

namespace SSet

namespace join

/-- Under `Δ[n + 1] ≅ Δ[n] ⋆ Δ[0]`, the composite of the collapse `Δ[1] ⊗ Δ[n] ⟶ Δ[n + 1]` with the
projection of the join to `Δ[1]` is the first projection. -/
@[reassoc]
lemma toJoinVertex_comp_joinVertexIso_inv_π (n : ℕ) :
    prodStdSimplex.toJoinVertex.{u} n ≫ (joinVertexIso ⦋n⦌).inv ≫ π Δ[n] Δ[0] = fst _ _ := by
  obtain ⟨f, hf⟩ : ∃ f : joinVertex.obj ⦋n⦌ ⟶ ⦋1⦌,
      stdSimplex.{u}.map f = (joinVertexIso ⦋n⦌).inv ≫ π Δ[n] Δ[0] :=
    stdSimplex.map_surjective _
  have h₀ : stdSimplex.{u}.map (joinVertexInl ⦋n⦌) ≫ stdSimplex.map f =
      const (stdSimplex.const 1 0 _) := by
    rw [hf, joinVertexInl_comp_joinVertexIso_inv_assoc, inl_π]
  have h₁ : stdSimplex.{u}.map (joinVertexInr ⦋n⦌) ≫ stdSimplex.map f =
      const (stdSimplex.const 1 1 _) := by
    rw [hf, joinVertexInr_comp_joinVertexIso_inv_assoc, inr_π]
  have h₀' (i : Fin (n + 1)) : f.toOrderHom (Fin.castSucc i) = 0 := by
    have := DFunLike.congr_fun (congrArg yonedaEquiv h₀) i
    rw [← Functor.map_comp, yonedaEquiv_map, joinVertexInl_mk] at this
    exact (congrArg f.toOrderHom (Fin.succAbove_last_apply i)).symm.trans this
  have h₁' : f.toOrderHom (Fin.last (n + 1)) = 1 := by
    have := DFunLike.congr_fun (congrArg yonedaEquiv h₁) 0
    rw [← Functor.map_comp, yonedaEquiv_map, joinVertexInr_mk] at this
    exact this
  refine (congrArg (prodStdSimplex.toJoinVertex.{u} n ≫ ·) hf.symm).trans ?_
  ext ⟨⟨d⟩⟩ z i
  refine congrArg Fin.val ((congrArg f.toOrderHom
    (prodStdSimplex.toJoinVertex_app_apply n z i)).trans ?_)
  rw [prodStdSimplex.toJoinVertexOrderHom_apply]
  split_ifs with h
  · exact (h₀' _).trans h.symm
  · exact h₁'.trans (Fin.eq_one_of_ne_zero _ h).symm

end join

variable {K X : SSet.{u}} (H : K ⊗ Δ[1] ⟶ X)

namespace slice

variable (y : K _⦋0⦌) {g : X _⦋1⦌}
  (hg : CartesianMonoidalCategory.lift (const y) (𝟙 _) ≫ H = yonedaEquiv.symm g)

/-- A homotopy `H : K ⊗ Δ[1] ⟶ X` sends a cone `Z ⋆ Δ[0] ⟶ K` over a vertex `y` to the cone
`Z ⋆ Δ[1] ⟶ (Z ⋆ Δ[0]) ⊗ Δ[1] ⟶ K ⊗ Δ[1] ⟶ X` over the edge `H (y, -)`. -/
noncomputable def cylinder : slice (yonedaEquiv.symm y) ⟶ slice (yonedaEquiv.symm g) :=
  homEquiv.symm ⟨join.map (𝟙 _) (CartesianMonoidalCategory.lift
      (stdSimplex.isTerminalObj₀.from _) (𝟙 _)) ≫ join.rightCylinder _ _ ≫
        (homEquiv (𝟙 _)).val ▷ Δ[1] ≫ H, by
    rw [join.inr_map_assoc, join.inr_rightCylinder_assoc, ← comp_whiskerRight_assoc,
      (homEquiv (𝟙 (slice (yonedaEquiv.symm y)))).property, lift_whiskerRight_assoc,
      yonedaEquiv_symm_zero, comp_const, hg]⟩

/-- Restricting along the source of the edge gives the image of the cone under the start of `H`. -/
lemma cylinder_comp_map_δ_one {a : K ⟶ X} (ha : ι₀ ≫ H = a)
    (h₁ : stdSimplex.δ 1 ≫ yonedaEquiv.symm g ≫ 𝟙 X = yonedaEquiv.symm (a.app _ y)) :
    cylinder H y hg ≫ map (stdSimplex.δ 1) (𝟙 X) h₁ =
      map (𝟙 _) a (by rw [Category.id_comp, yonedaEquiv_symm_comp]) := by
  have hδ : stdSimplex.δ 1 ≫ CartesianMonoidalCategory.lift
      (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 _) = (ι₀ : (Δ[0] : SSet.{u}) ⟶ _) :=
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by simp [stdSimplex.δ_one_eq_const])
  refine hom_ext ?_
  rw [homEquiv_comp_map_coe, homEquiv_map_coe, cylinder, Equiv.apply_symm_apply, Category.comp_id,
    ← join.map_comp_assoc, Category.id_comp, hδ, join.map_id_ι₀_rightCylinder_assoc,
    ι₀_comp_assoc, ha, join.map_id, Category.id_comp]

/-- Restricting along the target of the edge gives the restriction of `H` along the graph of the
projection of the join to `Δ[1]`. -/
lemma homEquiv_cylinder_comp_map_δ_zero_coe {z : X _⦋0⦌}
    (h₀ : stdSimplex.δ 0 ≫ yonedaEquiv.symm g ≫ 𝟙 X = yonedaEquiv.symm z) :
    (homEquiv (cylinder H y hg ≫ map (stdSimplex.δ 0) (𝟙 X) h₀)).val =
      CartesianMonoidalCategory.lift (homEquiv (𝟙 _)).val (join.π _ _) ≫ H := by
  have hδ : stdSimplex.δ 0 ≫ CartesianMonoidalCategory.lift
      (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 _) = (ι₁ : (Δ[0] : SSet.{u}) ⟶ _) :=
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by simp [stdSimplex.δ_zero_eq_const])
  rw [homEquiv_comp_map_coe, cylinder, Equiv.apply_symm_apply, Category.comp_id,
    ← join.map_comp_assoc, Category.id_comp, hδ, join.map_id_ι₁_rightCylinder_assoc,
    lift_whiskerRight_assoc, Category.id_comp]

end slice

namespace rightMappingSpace

/-- The simplices of a map to an internal hom are the restrictions of its transpose. -/
private lemma ihomObjEquiv_app {L Z Y : SSet.{u}} (φ : Z ⟶ (ihom L).obj Y) {n : ℕ} (t : Z _⦋n⦌) :
    ihomObjEquiv L Y (φ.app _ t) = L ◁ yonedaEquiv.symm t ≫ uncurry φ := by
  rw [ihomObjEquiv_apply, ← yonedaEquiv_symm_comp, uncurry_natural_left]

private lemma exists_cylinder_postcompSpace_aux {a b : K ⟶ X} (ha : ι₀ ≫ H = a) (x y : K _⦋0⦌)
    (g : Edge (a.app _ y) (b.app _ y))
    (hg : CartesianMonoidalCategory.lift (const y) (𝟙 _) ≫ H = yonedaEquiv.symm g.edge) :
    ∃ s : (K.rightMappingSpace x y : SSet.{u}) ⟶ (postcompSpace (a.app _ x) g : SSet.{u}),
      s ≫ postcompSpace.src (a.app _ x) g = rightMappingSpace.map x y a ∧
        uncurry ((s ≫ postcompSpace.tgt (a.app _ x) g ≫ toMappingSpace _ _) ≫
            (X.mappingSpace _ _).ι) =
          CartesianMonoidalCategory.lift (uncurry (toMappingSpace x y ≫ (K.mappingSpace x y).ι))
            (fst _ _) ≫ H := by
  let j := (sliceFiberIso x y).inv ≫ (fiber (slice.π (yonedaEquiv.symm y)) x).ι
  -- The source of the cones attached to `H` lies in the right mapping space.
  have hj : (j ≫ slice.cylinder H y hg) ≫ slice.map (stdSimplex.δ 1) (𝟙 X) (by simp) =
      rightMappingSpace.map x y a ≫ (sliceFiberIso (a.app _ x) (a.app _ y)).inv ≫
        (fiber (slice.π (yonedaEquiv.symm (a.app _ y))) (a.app _ x)).ι := by
    rw [Category.assoc, slice.cylinder_comp_map_δ_one H y hg ha, Category.assoc,
      sliceFiberIso_inv_comp_map]
  have hr : Subcomplex.range (j ≫ slice.cylinder H y hg) ≤ postcompSpace (a.app _ x) g := by
    rw [postcompSpace_eq_fiber, range_le_fiber_iff, ← Category.comp_id (slice.π _),
      ← slice.map_π (q := yonedaEquiv.symm (a.app _ y)) (stdSimplex.δ 1) (𝟙 X) (by simp),
      ← Category.assoc, hj, Category.assoc, Category.assoc, fiber.ι_comp, comp_const, comp_const]
  refine ⟨Subcomplex.lift _ hr, ?_, ?_⟩
  · rw [← cancel_mono ((sliceFiberIso (a.app _ x) (a.app _ y)).inv ≫ (fiber _ _).ι),
      Category.assoc, postcompSpace.src_comp_sliceFiberIso_inv_ι, Subcomplex.lift_ι_assoc]
    exact hj
  · refine curry_injective ?_
    rw [curry_uncurry]
    refine NatTrans.ext (funext fun ⟨⟨n⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun t ↦
      (ihomObjEquiv Δ[1] X).injective ?_)
    rw [ihomObjEquiv_app (curry _), uncurry_curry, comp_lift_assoc, ← ihomObjEquiv_app,
      whiskerLeft_fst]
    refine (ihomObjEquiv_toMappingSpace_app_coe _).trans ?_
    refine Eq.trans ?_ (congrArg (fun φ ↦ CartesianMonoidalCategory.lift φ (fst _ _) ≫ H)
      (ihomObjEquiv_toMappingSpace_app_coe t)).symm
    -- The long edge of the triangle is the restriction of `H` along the graph of `Δ[n + 1] ⟶ Δ[1]`.
    have hz : stdSimplex.δ 0 ≫ yonedaEquiv.symm g.edge ≫ 𝟙 X = yonedaEquiv.symm (b.app _ y) := by
      simp
    have hc := slice.objEquiv_app_coe (slice.cylinder H y hg ≫ slice.map (stdSimplex.δ 0) (𝟙 X) hz)
      (j.app _ t)
    rw [slice.homEquiv_cylinder_comp_map_δ_zero_coe H y hg hz, comp_lift_assoc, join.map_π,
      ← slice.objEquiv_app_coe, NatTrans.id_app, ConcreteCategory.id_apply] at hc
    have ht : (slice.objEquiv (j.app _ t)).val =
        (join.joinVertexIso ⦋n⦌).hom ≫ yonedaEquiv.symm t.val :=
      sliceFiberIso_inv_app_coe x y t
    rw [ht] at hc
    have hc' : join.map (𝟙 _) (stdSimplex.δ 0) ≫
        (slice.objEquiv ((j ≫ slice.cylinder H y hg).app _ t)).val =
          CartesianMonoidalCategory.lift ((join.joinVertexIso ⦋n⦌).hom ≫ yonedaEquiv.symm t.val)
            (join.π _ _) ≫ H := by
      rw [← hc, NatTrans.comp_app_apply j,
        NatTrans.comp_app_apply (slice.cylinder H y hg), slice.objEquiv_map_app_coe,
        Category.comp_id]
    have key (J : Δ[1] ⊗ Δ[n] ⟶ stdSimplex.obj (joinVertex.obj ⦋n⦌))
        (k : stdSimplex.obj (joinVertex.obj ⦋n⦌) ⟶ K)
        (hJ : J ≫ (join.joinVertexIso ⦋n⦌).inv ≫ join.π Δ[n] Δ[0] = fst _ _) :
        J ≫ (join.joinVertexIso ⦋n⦌).inv ≫
          CartesianMonoidalCategory.lift ((join.joinVertexIso ⦋n⦌).hom ≫ k) (join.π _ _) ≫ H =
            CartesianMonoidalCategory.lift (J ≫ k) (fst _ _) ≫ H := by
      rw [comp_lift_assoc, Iso.inv_hom_id_assoc, comp_lift_assoc, hJ]
    refine (congrArg (fun v ↦ prodStdSimplex.toJoinVertex n ≫ yonedaEquiv.symm v)
      (postcompSpace.tgt_app_coe g
        ((Subcomplex.lift (j ≫ slice.cylinder H y hg) hr).app _ t))).trans ?_
    refine (congrArg (prodStdSimplex.toJoinVertex n ≫ ·) (Equiv.symm_apply_apply _ _)).trans ?_
    exact (congrArg (fun k ↦ prodStdSimplex.toJoinVertex n ≫ (join.joinVertexIso ⦋n⦌).inv ≫ k)
      hc').trans (key _ _ (join.toJoinVertex_comp_joinVertexIso_inv_π n))

/-- **Composition triangles of a natural transformation.** Let `H : K ⊗ Δ[1] ⟶ X` be a homotopy
starting at `a`, and `g : y' ⟶ z'` its edge at a vertex `y`. There is a map from `Hom^R_K(x, y)` to
the space of composites with `g`, which sends `f` to a composition triangle of `a f` and `g` whose
long edge is the diagonal of the square `H (f, -)`. The source condition is stated after the
inclusion of the right mapping space in the shifted simplicial set. -/
theorem exists_cylinder_postcompSpace {a : K ⟶ X} (ha : ι₀ ≫ H = a) (x y : K _⦋0⦌)
    {x' y' z' : X _⦋0⦌} (hx : a.app _ x = x') (hy : a.app _ y = y') (g : Edge y' z')
    (hg : CartesianMonoidalCategory.lift (const y) (𝟙 _) ≫ H = yonedaEquiv.symm g.edge) :
    ∃ s : (K.rightMappingSpace x y : SSet.{u}) ⟶ (postcompSpace x' g : SSet.{u}),
      s ≫ postcompSpace.src x' g ≫ (X.rightMappingSpace x' y').ι =
        (K.rightMappingSpace x y).ι ≫ Functor.whiskerLeft joinVertex.op a ∧
        uncurry ((s ≫ postcompSpace.tgt x' g ≫ toMappingSpace x' z') ≫
            (X.mappingSpace x' z').ι) =
          CartesianMonoidalCategory.lift (uncurry (toMappingSpace x y ≫ (K.mappingSpace x y).ι))
            (fst _ _) ≫ H := by
  obtain rfl : (ι₁ ≫ H).app _ y = z' := by
    rw [← g.yonedaEquiv_symm_edge_app_one, ← hg, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
    refine congrArg (H.app _) (Prod.ext ?_ rfl)
    exact (by simp [SimplexCategory.const_eq_id] : y =
      (const y : Δ[1] ⟶ K).app _ (stdSimplex.obj₀Equiv.symm 1))
  subst hx hy
  obtain ⟨s, h₁, h₂⟩ := exists_cylinder_postcompSpace_aux H ha x y g hg
  exact ⟨s, by rw [reassoc_of% h₁, rightMappingSpace.map_ι], h₂⟩

end rightMappingSpace

end SSet
