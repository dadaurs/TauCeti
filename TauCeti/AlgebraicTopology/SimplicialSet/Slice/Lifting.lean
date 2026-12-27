/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Slice.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex

/-!
# Single lifting problems for relative slices

Let `j : A ⟶ B`, `i : L ⟶ K` and `p : X ⟶ S`, and let `u : P ⟶ B ⋆ K` be the map induced on a
pushout `P` of `A ⋆ K ← A ⋆ L → B ⋆ L`. The lifting problems of `u` against `p` correspond to the
lifting problems of `j` against the relative slice maps
`X_{/σ} ⟶ X_{/i ≫ σ} ×_{S_{/i ≫ σ ≫ p}} S_{/σ ≫ p}`. The theorem
`SSet.slice.forall_hasLiftingProperty_restrictionMap_iff_of_isPushout` compares all lifting problems
at once. Here the correspondence is stated for one lifting problem at a time, together with the
effect on the base `B ⟶ X` of the family of cones.

## Main results

* `SSet.slice.hasLift_of_hasLift_restrictionMap`.
* `SSet.slice.hasLift_restrictionMap_of_hasLift`.
* `SSet.slice.hasLift_boundary_of_hasLift_restrictionMap`,
  `SSet.slice.hasLift_restrictionMap_of_hasLift_boundary`: the case of two boundary inclusions,
  whose pushout-join is a boundary inclusion.
-/

public section

open CategoryTheory Limits Simplicial

universe u

namespace SSet.slice

variable {A B K L P X S : SSet.{u}} {j : A ⟶ B} {i : L ⟶ K} {p : X ⟶ S} {f : join A K ⟶ P}
  {g : join B L ⟶ P} {u : P ⟶ join B K}

/-- A lifting problem of a pushout-join against `p` has a solution if the corresponding lifting
problem against the relative slice map has one. The latter has base `B ⋆ ∅ ⟶ B ⋆ L ⟶ P ⟶ X`. -/
theorem hasLift_of_hasLift_restrictionMap
    (h : IsPushout (join.map (𝟙 A) i) (join.map j (𝟙 L)) f g)
    (hf : f ≫ u = join.map j (𝟙 K)) (hg : g ≫ u = join.map (𝟙 B) i) {t : P ⟶ X} {b : join B K ⟶ S}
    (sq : CommSq t u p b)
    (H : ∀ {a' : A ⟶ slice (join.inr A K ≫ f ≫ t)} {b'}
      (sq' : CommSq a' j (restrictionMap i p (join.inr A K ≫ f ≫ t)) b'),
      b' ≫ pullback.fst _ _ ≫ π _ = join.inl B L ≫ g ≫ t → sq'.HasLift) : sq.HasLift := by
  let σ : K ⟶ X := join.inr A K ≫ f ≫ t
  have hβ : join.inr B L ≫ g ≫ t = i ≫ σ :=
    calc join.inr B L ≫ g ≫ t = join.inr A L ≫ join.map j (𝟙 L) ≫ g ≫ t := by
          rw [join.inr_map_assoc, Category.id_comp]
      _ = i ≫ σ := by rw [← h.w_assoc, join.inr_map_assoc]
  have hγ : join.inr B K ≫ b = σ ≫ p := by
    rw [Category.assoc, Category.assoc, sq.w, reassoc_of% hf, join.inr_map_assoc,
      Category.id_comp]
  have sq' : CommSq (homEquiv.symm ⟨f ≫ t, rfl⟩) j (restrictionMap i p σ)
      (pullback.lift (homEquiv.symm ⟨g ≫ t, hβ⟩) (homEquiv.symm ⟨b, hγ⟩)
        (hom_ext (by simp [sq.w, reassoc_of% hg]))) :=
    ⟨pullback.hom_ext (hom_ext (by simp [h.w_assoc]))
      (hom_ext (by simp [sq.w, reassoc_of% hf]))⟩
  have := H sq' (by rw [pullback.lift_fst_assoc, comp_π, Equiv.apply_symm_apply])
  have hl₁ := congrArg (fun F ↦ (homEquiv F).val) sq'.fac_left
  have hl₂ := congrArg (fun F ↦ (homEquiv F).val) (sq'.fac_right =≫ pullback.fst _ _)
  have hl₃ := congrArg (fun F ↦ (homEquiv F).val) (sq'.fac_right =≫ pullback.snd _ _)
  simp only [Category.assoc, homEquiv_comp_restrictionMap_fst_coe,
    homEquiv_comp_restrictionMap_snd_coe, pullback.lift_fst, pullback.lift_snd,
    Equiv.apply_symm_apply] at hl₂ hl₃
  simp only [homEquiv_comp_coe, Equiv.apply_symm_apply] at hl₁
  exact ⟨⟨⟨(homEquiv sq'.lift).val, h.hom_ext (by rw [reassoc_of% hf, hl₁])
    (by rw [reassoc_of% hg, hl₂]), hl₃⟩⟩⟩

/-- A lifting problem against a relative slice map with base `v : B ⟶ X` has a solution if the
corresponding lifting problem of the pushout-join, whose restriction along `B ⟶ B ⋆ L ⟶ P` is `v`,
has one. -/
theorem hasLift_restrictionMap_of_hasLift
    (h : IsPushout (join.map (𝟙 A) i) (join.map j (𝟙 L)) f g)
    (hf : f ≫ u = join.map j (𝟙 K)) (hg : g ≫ u = join.map (𝟙 B) i) {σ : K ⟶ X}
    {a : A ⟶ slice σ} {b} (sq : CommSq a j (restrictionMap i p σ) b)
    (H : ∀ {t : P ⟶ X} {c : join B K ⟶ S} (sq' : CommSq t u p c),
      join.inl B L ≫ g ≫ t = b ≫ pullback.fst _ _ ≫ π _ → sq'.HasLift) : sq.HasLift := by
  obtain ⟨b₁, b₂, hb, rfl⟩ : ∃ b₁ b₂ hb, b = pullback.lift b₁ b₂ hb :=
    ⟨b ≫ pullback.fst _ _, b ≫ pullback.snd _ _, by simp [pullback.condition],
      pullback.hom_ext (by simp) (by simp)⟩
  have h₁ := congrArg (fun F ↦ (homEquiv F).val) (sq.w =≫ pullback.fst _ _)
  have h₂ := congrArg (fun F ↦ (homEquiv F).val) (sq.w =≫ pullback.snd _ _)
  have h₃ := congrArg (fun F ↦ (homEquiv F).val) hb
  simp only [Category.assoc, homEquiv_comp_restrictionMap_fst_coe,
    homEquiv_comp_restrictionMap_snd_coe, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
  simp only [homEquiv_comp_coe] at h₁ h₂
  simp only [homEquiv_comp_map_coe, join.map_id, Category.id_comp, Category.comp_id] at h₃
  have sq' : CommSq (h.desc (homEquiv a).val (homEquiv b₁).val h₁) u p (homEquiv b₂).val :=
    ⟨h.hom_ext (by simp [reassoc_of% hf, h₂]) (by simp [reassoc_of% hg, h₃])⟩
  have := H sq' (by rw [IsPushout.inr_desc, pullback.lift_fst_assoc, comp_π])
  have hl₁ : join.map j (𝟙 K) ≫ sq'.lift = (homEquiv a).val := by
    rw [← hf, Category.assoc, sq'.fac_left, IsPushout.inl_desc]
  have hl₂ : join.map (𝟙 B) i ≫ sq'.lift = (homEquiv b₁).val := by
    rw [← hg, Category.assoc, sq'.fac_left, IsPushout.inr_desc]
  refine ⟨⟨⟨homEquiv.symm ⟨sq'.lift, ?_⟩, hom_ext (by simp [hl₁]), pullback.hom_ext
    (hom_ext (by simp only [Category.assoc, homEquiv_comp_restrictionMap_fst_coe]; simp [hl₂]))
    (hom_ext (by simp only [Category.assoc, homEquiv_comp_restrictionMap_snd_coe]; simp))⟩⟩⟩
  exact (join.inr_comp_eq_of_map_id_comp_eq hl₁).trans (homEquiv a).property

section boundary

variable {n m : ℕ}

/-- The isomorphism between `∂Δ[n + m + 1]` and the pushout-join of `∂Δ[n]` and `∂Δ[m]`. -/
private noncomputable def boundaryIso (n m : ℕ) :
    (Subcomplex.unionJoin ∂Δ[n] ∂Δ[m] : SSet.{u}) ≅ (∂Δ[n + m + 1] : SSet.{u}) :=
  Subcomplex.isoOfPreimageEq (join.stdSimplexIso.{u} n m)
    (join.preimage_unionJoin_boundary_boundary n m)

private lemma boundaryIso_hom_ι (n m : ℕ) : (boundaryIso.{u} n m).hom ≫ ∂Δ[n + m + 1].ι =
    (Subcomplex.unionJoin ∂Δ[n] ∂Δ[m]).ι ≫ (join.stdSimplexIso n m).hom :=
  Subcomplex.isoOfPreimageEq_hom_ι _ _

private lemma boundaryIso_hom_app_zero (n m : ℕ) :
    (join.inl Δ[n] ∂Δ[m] ≫ Subcomplex.unionJoin.ι₂ ∂Δ[n] ∂Δ[m] ≫ (boundaryIso.{u} n m).hom).app _
      (stdSimplex.obj₀Equiv.symm 0) = boundary.vertex (n + m) 0 := by
  refine Subtype.ext ?_
  change (((join.inl Δ[n] ∂Δ[m] ≫ Subcomplex.unionJoin.ι₂ ∂Δ[n] ∂Δ[m] ≫
    (boundaryIso.{u} n m).hom) ≫ ∂Δ[n + m + 1].ι).app _ _) = _
  rw [Category.assoc, Category.assoc, boundaryIso_hom_ι, Subcomplex.unionJoin.ι₂_ι_assoc,
    join.inl_map_assoc, Category.id_comp, boundary.vertex_val]
  refine stdSimplex.ext _ _ fun j ↦ Fin.ext ?_
  have hj := join.val_yonedaEquiv_comp_inl_comp_stdSimplexIso_hom (m := m)
    (yonedaEquiv.symm (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin (n + 1)))) j
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at hj
  exact hj.trans (by simp)

/-- A lifting problem of `∂Δ[n + m + 1] ⟶ Δ[n + m + 1]` against `p` has a solution if the
corresponding lifting problem of `∂Δ[n] ⟶ Δ[n]` against the relative slice map of `∂Δ[m] ⟶ Δ[m]`
has one. The initial vertex of the base `Δ[n] ⟶ X` of the latter is that of `∂Δ[n + m + 1]`. -/
theorem hasLift_boundary_of_hasLift_restrictionMap {t : (∂Δ[n + m + 1] : SSet.{u}) ⟶ X}
    {b : Δ[n + m + 1] ⟶ S} (sq : CommSq t ∂Δ[n + m + 1].ι p b)
    (H : ∀ {σ : Δ[m] ⟶ X} {a' : (∂Δ[n] : SSet.{u}) ⟶ slice σ} {b'}
      (sq' : CommSq a' ∂Δ[n].ι (restrictionMap ∂Δ[m].ι p σ) b'),
      (b' ≫ pullback.fst _ _ ≫ π _).app _ (stdSimplex.obj₀Equiv.symm 0) =
        t.app _ (boundary.vertex (n + m) 0) → sq'.HasLift) : sq.HasLift := by
  have sq₁ : CommSq ((boundaryIso n m).hom ≫ t) (Subcomplex.unionJoin ∂Δ[n] ∂Δ[m]).ι p
      ((join.stdSimplexIso n m).hom ≫ b) :=
    ⟨by rw [Category.assoc, sq.w, reassoc_of% boundaryIso_hom_ι]⟩
  have := hasLift_of_hasLift_restrictionMap (Subcomplex.unionJoin.isPushout _ _)
    (Subcomplex.unionJoin.ι₁_ι _ _) (Subcomplex.unionJoin.ι₂_ι _ _) sq₁ fun sq' h ↦ H sq' (by
      rw [h, ← boundaryIso_hom_app_zero, ← NatTrans.comp_app_apply]
      simp only [Category.assoc])
  refine ⟨⟨⟨(join.stdSimplexIso n m).inv ≫ sq₁.lift, ?_, by simp⟩⟩⟩
  rw [← cancel_epi (boundaryIso n m).hom, reassoc_of% boundaryIso_hom_ι, Iso.hom_inv_id_assoc,
    sq₁.fac_left]

/-- A lifting problem of `∂Δ[n] ⟶ Δ[n]` against the relative slice map of `∂Δ[m] ⟶ Δ[m]` has a
solution if the corresponding lifting problem of `∂Δ[n + m + 1] ⟶ Δ[n + m + 1]` has one. -/
theorem hasLift_restrictionMap_of_hasLift_boundary {σ : Δ[m] ⟶ X}
    {a : (∂Δ[n] : SSet.{u}) ⟶ slice σ} {b} (sq : CommSq a ∂Δ[n].ι (restrictionMap ∂Δ[m].ι p σ) b)
    (H : ∀ {t : (∂Δ[n + m + 1] : SSet.{u}) ⟶ X} {c : Δ[n + m + 1] ⟶ S}
      (sq' : CommSq t ∂Δ[n + m + 1].ι p c), t.app _ (boundary.vertex (n + m) 0) =
        (b ≫ pullback.fst _ _ ≫ π _).app _ (stdSimplex.obj₀Equiv.symm 0) → sq'.HasLift) :
    sq.HasLift := by
  refine hasLift_restrictionMap_of_hasLift (Subcomplex.unionJoin.isPushout _ _)
    (Subcomplex.unionJoin.ι₁_ι _ _) (Subcomplex.unionJoin.ι₂_ι _ _) sq fun {t c} sq' h ↦ ?_
  have sq₁ : CommSq ((boundaryIso n m).inv ≫ t) ∂Δ[n + m + 1].ι p
      ((join.stdSimplexIso n m).inv ≫ c) := ⟨by
    rw [← cancel_epi (boundaryIso n m).hom, Category.assoc, Iso.hom_inv_id_assoc, sq'.w,
      reassoc_of% boundaryIso_hom_ι, Iso.hom_inv_id_assoc]⟩
  have := H sq₁ (by
    rw [← h, ← boundaryIso_hom_app_zero, ← NatTrans.comp_app_apply]
    simp only [Category.assoc, Iso.hom_inv_id_assoc])
  refine ⟨⟨⟨(join.stdSimplexIso n m).hom ≫ sq₁.lift, ?_, by simp⟩⟩⟩
  rw [← reassoc_of% boundaryIso_hom_ι, sq₁.fac_left, Iso.hom_inv_id_assoc]

end boundary

end SSet.slice
