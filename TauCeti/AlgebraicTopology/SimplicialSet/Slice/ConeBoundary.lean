/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits
public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice
import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex

/-!
# Lifting problems of boundaries against coslices under a vertex

Let `p : X ⟶ S` be a map of simplicial sets and `σ` a vertex of `X`. A lifting problem of
`∂Δ[n] ⟶ Δ[n]` against `X_{σ/} ⟶ X ×_S S_{p σ/}` is a lifting problem of `∂Δ[m + 1] ⟶ Δ[m + 1]`
against `p` whose first vertex is `σ`, by the isomorphism
`(∂Δ[0] ⋆ Δ[n]) ∪ (Δ[0] ⋆ ∂Δ[n]) ≅ ∂Δ[n + 1]`. We record this correspondence together with the
first and last vertices of the resulting map `∂Δ[m + 1] ⟶ X`. This allows to solve the lifting
problem when `p` only has the lifting property for the maps with prescribed first and last vertex.

## Main results

* `SSet.coslice.exists_lift_boundary_of_endpoints`.

## References

* J. Lurie, *Higher Topos Theory*, §2.1.2.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.coslice

variable {X S : SSet.{u}}

/-- **Lifting boundaries against the coslice under a vertex.** Let `p : X ⟶ S` be a map and `σ` a
vertex of `X`. Consider a lifting problem of `∂Δ[n] ⟶ Δ[n]` against `X_{σ/} ⟶ X ×_S S_{p σ/}`, with
bottom map `(t, b)`. It has a solution as soon as the lifting problems of the maps
`∂Δ[m + 1] ⟶ Δ[m + 1]` against `p` have solutions for the maps `∂Δ[m + 1] ⟶ X` with first vertex
`σ` and with the same last vertex as `t`. -/
theorem exists_lift_boundary_of_endpoints {p : X ⟶ S} {σ : Δ[0] ⟶ X} {n : ℕ} (t : Δ[n] ⟶ X)
    (H : ∀ (m : ℕ) (τ : (∂Δ[m + 1] : SSet.{u}) ⟶ X) (β : Δ[m + 1] ⟶ S), τ ≫ p = ∂Δ[m + 1].ι ≫ β →
      τ.app _ (boundary.vertex m 0) = yonedaEquiv σ →
      τ.app _ (boundary.vertex m (Fin.last _)) =
        t.app _ (stdSimplex.obj₀Equiv.symm (Fin.last n)) →
      ∃ l : Δ[m + 1] ⟶ X, ∂Δ[m + 1].ι ≫ l = τ ∧ l ≫ p = β)
    {q : Δ[0] ⟶ S} (h : 𝟙 _ ≫ σ ≫ p = q) (a : (∂Δ[n] : SSet.{u}) ⟶ coslice σ)
    (b : Δ[n] ⟶ coslice q) (h₁ : a ≫ π σ = ∂Δ[n].ι ≫ t) (h₂ : b ≫ π q = t ≫ p)
    (h₃ : a ≫ map (𝟙 _) p h = ∂Δ[n].ι ≫ b) :
    ∃ l : Δ[n] ⟶ coslice σ, ∂Δ[n].ι ≫ l = a ∧ l ≫ π σ = t ∧ l ≫ map (𝟙 _) p h = b := by
  have hn := not_nonempty_boundary_zero.{u}
  have := join.isIso_inr (L := (Δ[n] : SSet.{u})) hn
  have := join.isIso_inr (L := (∂Δ[n] : SSet.{u})) hn
  -- Glue the cone of `a` with `t` on `∂Δ[0] ⋆ Δ[n] ≅ Δ[n]`.
  have hc : join.map (𝟙 _) ∂Δ[n].ι ≫ inv (join.inr (∂Δ[0] : SSet.{u}) Δ[n]) ≫ t =
      join.map ∂Δ[0].ι (𝟙 _) ≫ (homEquiv a).val := by
    rw [← cancel_epi (join.inr _ _), join.inr_map_assoc, IsIso.hom_inv_id_assoc,
      join.inr_map_assoc, Category.id_comp, ← comp_π, h₁]
  let U := Subcomplex.unionJoin (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) ∂Δ[n]
  let g : (U : SSet.{u}) ⟶ X := (Subcomplex.unionJoin.isPushout _ _).desc _ _ hc
  have hg₁ : Subcomplex.unionJoin.ι₁ _ _ ≫ g = inv (join.inr (∂Δ[0] : SSet.{u}) Δ[n]) ≫ t :=
    (Subcomplex.unionJoin.isPushout _ _).inl_desc _ _ _
  have hg₂ : Subcomplex.unionJoin.ι₂ _ _ ≫ g = (homEquiv a).val :=
    (Subcomplex.unionJoin.isPushout _ _).inr_desc _ _ _
  let e := join.stdSimplexIso.{u} 0 n
  have hU : U.preimage e.inv = ∂Δ[0 + n + 1] := join.preimage_unionJoin_boundary_boundary 0 n
  let i := Subcomplex.isoOfPreimageEq e hU
  have hp : g ≫ p = U.ι ≫ (homEquiv b).val := by
    refine (Subcomplex.unionJoin.isPushout _ _).hom_ext ?_ ?_
    · rw [reassoc_of% hg₁, Subcomplex.unionJoin.ι₁_ι_assoc, ← cancel_epi (join.inr _ _),
        IsIso.hom_inv_id_assoc, join.inr_map_assoc, Category.id_comp, ← comp_π, h₂]
    · rw [reassoc_of% hg₂, Subcomplex.unionJoin.ι₂_ι_assoc, ← homEquiv_comp_coe, ← h₃,
        homEquiv_comp_map_coe, join.map_id, Category.id_comp]
  -- The first and the last vertices of the glued map.
  have hv (v : (U : SSet.{u}) _⦋0⦌) (j : Fin (0 + n + 2))
      (hj : e.hom.app _ (U.ι.app _ v) = stdSimplex.obj₀Equiv.symm j) :
      i.inv.app _ (boundary.vertex _ j) = v := by
    have hi : i.hom.app _ v = boundary.vertex _ j := Subtype.ext (by
      rw [boundary.vertex_val, ← hj]
      exact congrArg (fun f ↦ f.app _ v) (Subcomplex.isoOfPreimageEq_hom_ι e hU))
    rw [← hi, ← NatTrans.comp_app_apply, i.hom_inv_id, NatTrans.id_app, types_id_apply]
  have hU₁ : Subcomplex.unionJoin.ι₁ _ _ ≫ U.ι = join.map ∂Δ[0].ι (𝟙 Δ[n]) :=
    Subcomplex.unionJoin.ι₁_ι _ _
  have hU₂ : Subcomplex.unionJoin.ι₂ _ _ ≫ U.ι = join.map (𝟙 Δ[0]) ∂Δ[n].ι :=
    Subcomplex.unionJoin.ι₂_ι _ _
  have hv₀ := hv (yonedaEquiv (join.inl _ _ ≫ Subcomplex.unionJoin.ι₂ _ _)) 0 (by
    rw [← yonedaEquiv_comp, ← yonedaEquiv_comp, Category.assoc, Category.assoc, reassoc_of% hU₂,
      join.inl_map_assoc, Category.id_comp]
    refine stdSimplex.ext _ _ fun j ↦ ?_
    rw [join.yonedaEquiv_inl_comp_stdSimplexIso_hom]
    ext
    fin_cases j
    rfl)
  let z : Δ[0] ⟶ Δ[n] := yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (Fin.last n))
  have hv₁ := hv (yonedaEquiv (z ≫ join.inr _ _ ≫ Subcomplex.unionJoin.ι₁ _ _)) (Fin.last _) (by
    rw [← yonedaEquiv_comp, ← yonedaEquiv_comp, Category.assoc, Category.assoc, Category.assoc,
      reassoc_of% hU₁, join.inr_map_assoc, Category.id_comp]
    refine stdSimplex.ext _ _ fun j ↦ ?_
    rw [stdSimplex.yonedaEquiv_comp_apply, join.yonedaEquiv_inr_comp_stdSimplexIso_hom,
      Equiv.apply_symm_apply]
    ext
    fin_cases j
    change 0 + 1 + n = 0 + n + 1
    omega)
  obtain ⟨l, hl₁, hl₂⟩ := H (0 + n) (i.inv ≫ g) (e.inv ≫ (homEquiv b).val) (by
      rw [Category.assoc, hp, Subcomplex.isoOfPreimageEq_inv_ι_assoc])
    (by
      rw [NatTrans.comp_app_apply, hv₀, ← yonedaEquiv_comp, Category.assoc, hg₂,
        (homEquiv a).property])
    (by
      rw [NatTrans.comp_app_apply, hv₁, ← yonedaEquiv_comp, Category.assoc, Category.assoc, hg₁,
        IsIso.hom_inv_id_assoc, yonedaEquiv_comp, Equiv.apply_symm_apply])
  have key : U.ι ≫ e.hom ≫ l = g := by
    rw [← Subcomplex.isoOfPreimageEq_hom_ι_assoc e hU, hl₁, i.hom_inv_id_assoc]
  have key₁ : join.map ∂Δ[0].ι (𝟙 Δ[n]) ≫ e.hom ≫ l =
      inv (join.inr (∂Δ[0] : SSet.{u}) Δ[n]) ≫ t := by
    rw [← Subcomplex.unionJoin.ι₁_ι, Category.assoc, key, hg₁]
  have key₂ : join.map (𝟙 Δ[0]) ∂Δ[n].ι ≫ e.hom ≫ l = (homEquiv a).val := by
    rw [← Subcomplex.unionJoin.ι₂_ι, Category.assoc, key, hg₂]
  have hl₀ : join.inl Δ[0] Δ[n] ≫ e.hom ≫ l = σ := by
    rw [← (homEquiv a).property, ← key₂, join.inl_map_assoc, Category.id_comp]
  refine ⟨homEquiv.symm ⟨e.hom ≫ l, hl₀⟩, hom_ext ?_, ?_, hom_ext ?_⟩
  · rw [homEquiv_comp_coe, Equiv.apply_symm_apply, key₂]
  · rw [comp_π, Equiv.apply_symm_apply, ← Category.id_comp (join.inr _ _), ← join.inr_map ∂Δ[0].ι,
      Category.assoc, key₁, IsIso.hom_inv_id_assoc]
  · rw [homEquiv_comp_map_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp,
      Category.assoc, hl₂, e.hom_inv_id_assoc]

end SSet.coslice
