/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
public import TauCeti.AlgebraicTopology.SimplicialSet.CoherentIso
import TauCeti.AlgebraicTopology.Quasicategory.CoherentIso

/-!
# Families of cocones parametrized by an isomorphism

Two colimit cocones on the same diagram `K ⟶ X` in a quasicategory extend to a map
`K ⋆ E ⟶ X`, where `E` is the 2-skeleton of the free-living isomorphism. Conversely, if one of the
two cocones given by a map `K ⋆ E ⟶ X` is a colimit cocone, then so is the other one. So the
closure of the colimit cocones under equivalence is a condition on maps out of the
finite-dimensional simplicial set `K ⋆ E`.

## Main definitions

* `SSet.isoCell`: the 2-skeleton of the free-living isomorphism, with its two vertices
  `SSet.isoCellPt`.
* `SSet.isoCellCone`: the two inclusions of `K ⋆ Δ[0]` into `K ⋆ E`.

## Main results

* `SSet.exists_isoCellCone_comp_eq`: two colimit cocones on the same diagram extend.
* `SSet.isColimitCocone_isoCellCone_comp`: the two cocones are colimit cocones simultaneously.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.2.12.9.
-/

public section

open CategoryTheory Simplicial Opposite

universe u

namespace SSet

/-- The 2-skeleton of the free-living isomorphism. -/
noncomputable abbrev isoCell : SSet.{u} := (coherentIso.{u}.skeleton 3 : SSet.{u})

/-- The two vertices of `SSet.isoCell`. -/
noncomputable def isoCellPt (b : Bool) : Δ[0] ⟶ isoCell.{u} :=
  yonedaEquiv.symm ⟨bif b then coherentIso.x₁ else coherentIso.x₀, mem_skeleton _ _⟩

/-- The two inclusions of the cone on `K` into `K ⋆ E`. -/
noncomputable def isoCellCone (K : SSet.{u}) (b : Bool) : join K Δ[0] ⟶ join K isoCell.{u} :=
  join.map (𝟙 K) (isoCellPt b)

@[reassoc]
lemma inl_isoCellCone (K : SSet.{u}) (b : Bool) :
    join.inl _ _ ≫ isoCellCone K b = join.inl K isoCell := by
  rw [isoCellCone, join.inl_map, Category.id_comp]

variable {K X : SSet.{u}} [Quasicategory X]

/-- Two colimit cocones on the same diagram extend to a family of cocones parametrized by an
isomorphism. -/
theorem exists_isoCellCone_comp_eq {φ ψ : join K Δ[0] ⟶ X} (hφ : IsColimitCocone φ)
    (hψ : IsColimitCocone ψ) (h : join.inl _ _ ≫ φ = join.inl _ _ ≫ ψ) :
    ∃ G : join K isoCell ⟶ X, isoCellCone K false ≫ G = φ ∧ isoCellCone K true ≫ G = ψ := by
  let p := join.inl _ _ ≫ φ
  let c : (coslice p) _⦋0⦌ := coslice.objEquiv.symm ⟨φ, rfl⟩
  let d : (coslice p) _⦋0⦌ := coslice.objEquiv.symm ⟨ψ, h.symm⟩
  have hc : coslice.IsColimit p c := (isColimitCocone_iff_of_eq rfl).1 hφ
  have hd : coslice.IsColimit p d := (isColimitCocone_iff_of_eq h.symm).1 hψ
  obtain ⟨e⟩ := hc.nonempty_edge d
  obtain ⟨g, hg⟩ := (exists_extension_coherentIso_iff (yonedaEquiv.symm e.edge)).2
    ((Edge.isEquivalence_iff_of_edge_eq (by simp)).2 (hc.isEquivalence hd e))
  have hg' : g.app _ coherentIso.hom.edge = e.edge := by
    rw [← coherentIso.yonedaEquiv_edgeInclusion, ← yonedaEquiv_comp, hg, Equiv.apply_symm_apply]
  have h₀ : g.app _ coherentIso.x₀ = c := by
    rw [← coherentIso.hom.src_eq, ← e.src_eq, ← hg']
    exact (δ_naturality_apply g 1 _)
  have h₁ : g.app _ coherentIso.x₁ = d := by
    rw [← coherentIso.hom.tgt_eq, ← e.tgt_eq, ← hg']
    exact (δ_naturality_apply g 0 _)
  let k : isoCell ⟶ coslice p := (coherentIso.skeleton 3).ι ≫ g
  have hk (b : Bool) : isoCellPt b ≫ k =
      yonedaEquiv.symm (g.app _ (bif b then coherentIso.x₁ else coherentIso.x₀)) :=
    yonedaEquiv_symm_comp _ _
  refine ⟨(coslice.homEquiv k).val, ?_, ?_⟩
  · rw [isoCellCone, ← coslice.homEquiv_comp_coe, hk]
    refine (congrArg (fun a ↦ (coslice.homEquiv (yonedaEquiv.symm a)).val) h₀).trans ?_
    exact congrArg Subtype.val ((coslice.objEquiv_apply c).symm.trans
      (Equiv.apply_symm_apply coslice.objEquiv _))
  · rw [isoCellCone, ← coslice.homEquiv_comp_coe, hk]
    refine (congrArg (fun a ↦ (coslice.homEquiv (yonedaEquiv.symm a)).val) h₁).trans ?_
    exact congrArg Subtype.val ((coslice.objEquiv_apply d).symm.trans
      (Equiv.apply_symm_apply coslice.objEquiv _))

/-- In a family of cocones parametrized by an isomorphism, if one of the cocones is a colimit
cocone, then so is the other one. -/
theorem isColimitCocone_isoCellCone_comp (G : join K isoCell ⟶ X)
    (h : IsColimitCocone (isoCellCone K false ≫ G)) :
    IsColimitCocone (isoCellCone K true ≫ G) := by
  let p := join.inl _ _ ≫ G
  let g : isoCell ⟶ coslice p := coslice.homEquiv.symm ⟨G, rfl⟩
  have hg : (coslice.homEquiv g).val = G := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv (b : Bool) : (coslice.objEquiv (g.app _ (yonedaEquiv (isoCellPt b)))).val =
      isoCellCone K b ≫ G := by
    rw [coslice.objEquiv_app_coe, hg, Equiv.symm_apply_apply]
    rfl
  let v (b : Bool) : isoCell _⦋0⦌ := yonedaEquiv (isoCellPt b)
  have hv' (b : Bool) : (v b).val = bif b then coherentIso.x₁ else coherentIso.x₀ :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  let a : Edge (v false) (v true) :=
    ⟨⟨coherentIso.hom.edge, mem_skeleton _ _⟩,
      Subtype.ext (coherentIso.hom.src_eq.trans (hv' false).symm),
      Subtype.ext (coherentIso.hom.tgt_eq.trans (hv' true).symm)⟩
  let a' : Edge (v true) (v false) :=
    ⟨⟨coherentIso.inv.edge, mem_skeleton _ _⟩,
      Subtype.ext (coherentIso.inv.src_eq.trans (hv' true).symm),
      Subtype.ext (coherentIso.inv.tgt_eq.trans (hv' false).symm)⟩
  have hid (b : Bool) : ((Edge.id (v b)).edge).val =
      (Edge.id (bif b then coherentIso.x₁ else coherentIso.x₀)).edge :=
    congrArg (coherentIso.σ 0) (hv' b)
  have ha : a.IsEquivalence := Edge.InvStruct.isEquivalence {
    inv := a'
    homInvId :=
      { simplex := ⟨coherentIso.homInvId.simplex, mem_skeleton _ _⟩
        d₂ := Subtype.ext coherentIso.homInvId.d₂
        d₀ := Subtype.ext coherentIso.homInvId.d₀
        d₁ := Subtype.ext (coherentIso.homInvId.d₁.trans (hid false).symm) }
    invHomId :=
      { simplex := ⟨coherentIso.invHomId.simplex, mem_skeleton _ _⟩
        d₂ := Subtype.ext coherentIso.invHomId.d₂
        d₀ := Subtype.ext coherentIso.invHomId.d₀
        d₁ := Subtype.ext (coherentIso.invHomId.d₁.trans (hid true).symm) } }
  rw [← hv, isColimitCocone_iff] at h ⊢
  exact (coslice.isColimit_iff _).2 ((ha.map g).isInitialVertex_iff.1
    ((coslice.isColimit_iff _).1 h))

end SSet
