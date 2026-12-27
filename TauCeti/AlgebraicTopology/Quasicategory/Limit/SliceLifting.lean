/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Precomposition
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.HornFilling

/-!
# Lifting against restrictions of cones, over a fixed diagram

Let `i : A ⟶ B` and `j : L ⟶ K` be maps of simplicial sets and let `τ : K ⟶ C`. A lifting problem
for `i` against the restriction of cones `C_{/τ} ⟶ C_{/τ j}` in which the projection `B ⟶ C` is a
fixed map `b` is the same as a lifting problem for `j` against the restriction of cocones
`C_{b/} ⟶ C_{b i/}` over `τ` (`SSet.slice.hasLift_of_coslice`): both ask to extend a map to `C` from
`A ⋆ K ∪ B ⋆ L` to `B ⋆ K`.

This gives lifts of maps `i` which are not right anodyne, but which become so from the point of view
of `C` over particular diagrams `b`:

* the inclusion of a simplicial set `Y` in its cone `Y ⋆ Δ[0]`, over a colimit cocone `b`;
* a horn `Λ[n + 2, 0] ⟶ Δ[n + 2]`, over a simplex `b` whose first edge induces weak homotopy
  equivalences on the mapping spaces to the last vertex of a simplex `τ`.

These are the lifts used to construct reflections onto the full subcategory of local objects.

## Main results

* `SSet.slice.hasLift_of_coslice`, `SSet.coslice.hasLift_of_slice`: the exchange of lifting
  problems.
* `SSet.slice.hasLift_inl_of_isColimit`: the case of a colimit cocone.
* `SSet.slice.hasLift_horn_zero_of_precomp`: the case of an outer horn.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.9, §5.5.4.
-/

public section

open CategoryTheory MorphismProperty Opposite Simplicial

universe u

namespace SSet.slice

open Subcomplex

variable {A B K L C : SSet.{u}}

/-- **Exchange of lifting problems between slices and coslices.** A lifting problem for `i : A ⟶ B`
against the restriction of cones along `j : L ⟶ K` whose bottom map lies over `b : B ⟶ C` has a
solution if every lifting problem over `τ` for `j` against the restriction along `i` of cocones
under `b` has one. -/
theorem hasLift_of_coslice (i : A ⟶ B) (j : L ⟶ K) {τ : K ⟶ C} (b : B ⟶ C)
    (h : ∀ (s : L ⟶ coslice b) (t : K ⟶ coslice (i ≫ b))
      (sq : CommSq s j (coslice.map i (𝟙 C) (by simp)) t), t ≫ coslice.π _ = τ → sq.HasLift)
    {s : A ⟶ slice τ} {t : B ⟶ slice (j ≫ τ)} (sq : CommSq s i (slice.map j (𝟙 C) (by simp)) t)
    (ht : t ≫ slice.π _ = b) : sq.HasLift := by
  subst ht
  have hw := congrArg (fun F ↦ (slice.homEquiv F).val) sq.w
  beta_reduce at hw
  rw [slice.homEquiv_comp_map_coe, slice.homEquiv_comp_coe, Category.comp_id] at hw
  let s' : L ⟶ coslice (t ≫ slice.π _) :=
    coslice.homEquiv.symm ⟨(slice.homEquiv t).val, (slice.comp_π t).symm⟩
  let t' : K ⟶ coslice (i ≫ t ≫ slice.π _) :=
    coslice.homEquiv.symm ⟨(slice.homEquiv s).val, by
      rw [← slice.comp_π, ← sq.w_assoc, slice.map_π, Category.comp_id]⟩
  have sq' : CommSq s' j (coslice.map i (𝟙 C) (by simp)) t' := ⟨coslice.hom_ext (by
    rw [coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_coe, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Category.comp_id]
    exact hw.symm)⟩
  have := h s' t' sq' (by
    rw [coslice.comp_π, Equiv.apply_symm_apply]
    exact (slice.homEquiv s).property)
  have h₁ := congrArg (fun F ↦ (coslice.homEquiv F).val) sq'.fac_left
  have h₂ := congrArg (fun F ↦ (coslice.homEquiv F).val) sq'.fac_right
  beta_reduce at h₁ h₂
  rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply] at h₁
  rw [coslice.homEquiv_comp_map_coe, Category.comp_id, Equiv.apply_symm_apply] at h₂
  let T := (coslice.homEquiv sq'.lift).val
  have hT : join.inr B K ≫ T = τ := by
    have := (join.inr A K) ≫= h₂
    rwa [join.inr_map_assoc, Category.id_comp, (slice.homEquiv s).property] at this
  exact ⟨⟨slice.homEquiv.symm ⟨T, hT⟩,
    slice.hom_ext (by rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply]; exact h₂),
    slice.hom_ext (by
      rw [slice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id]; exact h₁)⟩⟩

/-- **Exchange of lifting problems between coslices and slices**, the converse of
`SSet.slice.hasLift_of_coslice`. A lifting problem for `j : L ⟶ K` against the restriction along
`i : A ⟶ B` of cocones under `b : B ⟶ C` whose bottom map lies over `τ : K ⟶ C` has a solution if
every lifting problem over `b` for `i` against the restriction of cones along `j` has one. -/
theorem _root_.SSet.coslice.hasLift_of_slice (i : A ⟶ B) (j : L ⟶ K) {b : B ⟶ C} (τ : K ⟶ C)
    (h : ∀ (s : A ⟶ slice τ) (t : B ⟶ slice (j ≫ τ))
      (sq : CommSq s i (slice.map j (𝟙 C) (by simp)) t), t ≫ slice.π _ = b → sq.HasLift)
    {s : L ⟶ coslice b} {t : K ⟶ coslice (i ≫ b)}
    (sq : CommSq s j (coslice.map i (𝟙 C) (by simp)) t) (ht : t ≫ coslice.π _ = τ) :
    sq.HasLift := by
  subst ht
  have hw := congrArg (fun F ↦ (coslice.homEquiv F).val) sq.w
  beta_reduce at hw
  rw [coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_coe, Category.comp_id] at hw
  let s' : A ⟶ slice (t ≫ coslice.π _) :=
    slice.homEquiv.symm ⟨(coslice.homEquiv t).val, (coslice.comp_π t).symm⟩
  let t' : B ⟶ slice (j ≫ t ≫ coslice.π _) :=
    slice.homEquiv.symm ⟨(coslice.homEquiv s).val, by
      rw [← coslice.comp_π, ← sq.w_assoc, coslice.map_π, Category.comp_id]⟩
  have sq' : CommSq s' i (slice.map j (𝟙 C) (by simp)) t' := ⟨slice.hom_ext (by
    rw [slice.homEquiv_comp_map_coe, slice.homEquiv_comp_coe, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Category.comp_id]
    exact hw.symm)⟩
  have := h s' t' sq' (by
    rw [slice.comp_π, Equiv.apply_symm_apply]
    exact (coslice.homEquiv s).property)
  have h₁ := congrArg (fun F ↦ (slice.homEquiv F).val) sq'.fac_left
  have h₂ := congrArg (fun F ↦ (slice.homEquiv F).val) sq'.fac_right
  beta_reduce at h₁ h₂
  rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply] at h₁
  rw [slice.homEquiv_comp_map_coe, Category.comp_id, Equiv.apply_symm_apply] at h₂
  let T := (slice.homEquiv sq'.lift).val
  have hT : join.inl B K ≫ T = b := by
    have := (join.inl B L) ≫= h₂
    rwa [join.inl_map_assoc, Category.id_comp, (coslice.homEquiv s).property] at this
  exact ⟨⟨coslice.homEquiv.symm ⟨T, hT⟩,
    coslice.hom_ext (by rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply]; exact h₂),
    coslice.hom_ext (by
      rw [coslice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id]; exact h₁)⟩⟩

/-- The restriction of cones along a monomorphism has the lifting property against the inclusion of
a simplicial set in its cone, over a colimit cocone. -/
theorem hasLift_inl_of_isColimit (j : L ⟶ K) [Mono j] {Y : SSet.{u}} {τ : K ⟶ C}
    (b : Y.join Δ[0] ⟶ C)
    (hb : coslice.IsColimit (join.inl Y Δ[0] ≫ b) (coslice.objEquiv.symm ⟨b, rfl⟩))
    {s : Y ⟶ slice τ} {t : Y.join Δ[0] ⟶ slice (j ≫ τ)}
    (sq : CommSq s (join.inl Y Δ[0]) (slice.map j (𝟙 C) (by simp)) t)
    (ht : t ≫ slice.π _ = b) : sq.HasLift := by
  refine hasLift_of_coslice _ j b (fun s' t' sq' _ ↦ ?_) sq ht
  have h : (monomorphisms SSet.{u}).rlp (coslice.map (p := b) (q := join.inl Y Δ[0] ≫ b)
      (join.inl Y Δ[0]) (𝟙 C) (by simp)) :=
    (coslice.rlp_map_iff_of_eq _ _ (by rw [Equiv.apply_symm_apply]) _ _).1
      ((coslice.isColimit_iff_rlp_map_inl _).1 hb)
  have := h _ (monomorphisms.infer_property j)
  infer_instance

/-- `SSet.exists_extension_horn_zero_of_precomp` for a horn `Λ[N, 0]` with `2 ≤ N`. -/
private lemma exists_extension_horn_zero [Quasicategory C] {N : ℕ} (hN : 2 ≤ N)
    (σ₀ : (Λ[N, 0] : SSet.{u}) ⟶ C) {x y z : C _⦋0⦌} (e : C.Edge x y)
    (he : ∀ v : (Λ[N, 0] : SSet.{u}) _⦋1⦌, v.val = stdSimplex.edge N 0 1 (Fin.zero_le _) →
      σ₀.app _ v = e.edge)
    (hz : ∀ v : (Λ[N, 0] : SSet.{u}) _⦋0⦌, v.val = stdSimplex.obj₀Equiv.symm (Fin.last _) →
      σ₀.app _ v = z)
    (h : IsWeakHomotopyEquivalence (rightMappingSpace.precomp z e)) :
    ∃ σ : Δ[N] ⟶ C, σ₀ = Λ[N, 0].ι ≫ σ := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  exact exists_extension_horn_zero_of_precomp σ₀ e (he _ rfl) hz h

/-- The restriction of cones from a simplex `τ : Δ[m] ⟶ C` to its boundary has the lifting property
against the horn `Λ[n + 1, 0]`, over a simplex `b` whose first edge induces a weak
homotopy equivalence on the mapping spaces to the last vertex of `τ`. -/
theorem hasLift_horn_zero_of_precomp [Quasicategory C] {n m : ℕ} {τ : Δ[m] ⟶ C}
    (b : Δ[n + 1] ⟶ C) {x y : C _⦋0⦌} (e : C.Edge x y)
    (he : b.app _ (stdSimplex.edge (n + 1) 0 1 (Fin.zero_le _)) = e.edge)
    (h : IsWeakHomotopyEquivalence
      (rightMappingSpace.precomp (τ.app _ (stdSimplex.obj₀Equiv.symm (Fin.last m))) e))
    {s : (Λ[n + 1, 0] : SSet.{u}) ⟶ slice τ} {t : Δ[n + 1] ⟶ slice (∂Δ[m].ι ≫ τ)}
    (sq : CommSq s Λ[n + 1, 0].ι (slice.map ∂Δ[m].ι (𝟙 C) (by simp)) t)
    (ht : t ≫ slice.π _ = b) : sq.HasLift := by
  have hpush := unionJoin.isPushout Λ[n + 1, 0] ∂Δ[m]
  have hw := congrArg (fun F ↦ (slice.homEquiv F).val) sq.w
  beta_reduce at hw
  rw [slice.homEquiv_comp_map_coe, slice.homEquiv_comp_coe, Category.comp_id] at hw
  let g : (unionJoin Λ[n + 1, 0] ∂Δ[m] : SSet.{u}) ⟶ C := hpush.desc _ _ hw
  have hg₁ : unionJoin.ι₁ _ _ ≫ g = (slice.homEquiv s).val := hpush.inl_desc _ _ _
  have hg₂ : unionJoin.ι₂ _ _ ≫ g = (slice.homEquiv t).val := hpush.inr_desc _ _ _
  let E := join.stdSimplexIso.{u} (n + 1) m
  have hU : (unionJoin Λ[n + 1, 0] ∂Δ[m]).preimage E.inv = Λ[n + 1 + m + 1, 0] := by
    rw [join.preimage_unionJoin_horn_boundary m (Nat.succ_ne_zero n) 0, Fin.castLE_zero]
  let I := Subcomplex.isoOfPreimageEq E hU
  have hI : I.hom ≫ Λ[n + 1 + m + 1, 0].ι = (unionJoin Λ[n + 1, 0] ∂Δ[m]).ι ≫ E.hom :=
    Subcomplex.isoOfPreimageEq_hom_ι E hU
  -- A simplex of the horn which comes from the union of joins is sent to the value of `g`.
  have key {d : ℕ} (v : (Λ[n + 1 + m + 1, 0] : SSet.{u}) _⦋d⦌)
      (a : Δ[d] ⟶ (unionJoin Λ[n + 1, 0] ∂Δ[m] : SSet.{u}))
      (ha : v.val = yonedaEquiv (a ≫ (unionJoin Λ[n + 1, 0] ∂Δ[m]).ι ≫ E.hom)) :
      (I.inv ≫ g).app _ v = yonedaEquiv (a ≫ g) := by
    obtain rfl : v = yonedaEquiv (a ≫ I.hom) := Subtype.ext (by
      rw [ha, ← hI, ← Category.assoc, yonedaEquiv_comp (a ≫ I.hom)]
      rfl)
    rw [← yonedaEquiv_comp, Category.assoc, I.hom_inv_id_assoc]
  obtain ⟨T, hT⟩ := exists_extension_horn_zero (by omega) (I.inv ≫ g) e
    (fun v hv ↦ by
      rw [key v (yonedaEquiv.symm (stdSimplex.edge (n + 1) 0 1 (Fin.zero_le _)) ≫ join.inl _ _ ≫
        unionJoin.ι₂ _ _), ← he, ← ht, Category.assoc, Category.assoc, hg₂, slice.comp_π,
        yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hv, Category.assoc, Category.assoc, unionJoin.ι₂_ι_assoc, join.inl_map_assoc,
        Category.id_comp]
      refine stdSimplex.ext _ _ fun j ↦ Fin.ext ?_
      rw [join.val_yonedaEquiv_comp_inl_comp_stdSimplexIso_hom, Equiv.apply_symm_apply]
      fin_cases j <;> rfl)
    (fun v hv ↦ by
      rw [key v (yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (Fin.last m)) ≫ join.inr _ _ ≫
        unionJoin.ι₁ _ _), Category.assoc, Category.assoc, hg₁, (slice.homEquiv s).property,
        yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hv, Category.assoc, Category.assoc, unionJoin.ι₁_ι_assoc, join.inr_map_assoc,
        Category.id_comp]
      refine stdSimplex.ext _ _ fun j ↦ Fin.ext ?_
      rw [join.val_yonedaEquiv_comp_inr_comp_stdSimplexIso_hom, Equiv.apply_symm_apply]
      simp
      omega) h
  have hT' : (unionJoin Λ[n + 1, 0] ∂Δ[m]).ι ≫ E.hom ≫ T = g := by
    rw [← reassoc_of% hI, ← hT, I.hom_inv_id_assoc]
  have h₁ : join.map Λ[n + 1, 0].ι (𝟙 _) ≫ E.hom ≫ T = (slice.homEquiv s).val := by
    rw [← unionJoin.ι₁_ι_assoc, hT', hg₁]
  have h₂ : join.map (𝟙 _) ∂Δ[m].ι ≫ E.hom ≫ T = (slice.homEquiv t).val := by
    rw [← unionJoin.ι₂_ι_assoc, hT', hg₂]
  have hτ : join.inr _ _ ≫ E.hom ≫ T = τ := by
    have := join.inr _ _ ≫= h₁
    rwa [join.inr_map_assoc, Category.id_comp, (slice.homEquiv s).property] at this
  exact ⟨⟨slice.homEquiv.symm ⟨E.hom ≫ T, hτ⟩,
    slice.hom_ext (by rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply]; exact h₁),
    slice.hom_ext (by
      rw [slice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id]; exact h₂)⟩⟩

end SSet.slice
