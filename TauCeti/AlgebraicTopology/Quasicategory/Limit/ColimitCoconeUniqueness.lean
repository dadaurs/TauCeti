/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.Quasicategory.CoherentIso
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits

/-!
# Colimit cocones over equivalent diagrams

Two colimit cocones in a quasicategory over equivalent diagrams are equivalent as cocones: an
equivalence between the diagrams extends to an equivalence in the quasicategory of maps
`K ⋆ Δ[0] ⟶ Y`.

## Main results

* `SSet.IsColimitCocone.exists_isEquivalence`,
  `SSet.IsColimitCocone.exists_isEquivalence_of_homotopy`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.3.2.15.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial

universe u

namespace SSet

variable {K Y : SSet.{u}} [Quasicategory Y]

omit [Quasicategory Y] in
/-- A property of the two vertices of `∂Δ[1]`. -/
private lemma forall_boundary_one {P : (∂Δ[1] : SSet.{u}) _⦋0⦌ → Prop}
    (h₀ : P (yonedaEquiv (boundary.ι 1))) (h₁ : P (yonedaEquiv (boundary.ι 0))) (x) : P x := by
  obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := Limits.Types.eq_or_eq_of_isPushout
    (boundary.isPushout_ι_one_ι_zero.app (.op ⦋0⦌)) x
  · obtain rfl : y = yonedaEquiv (𝟙 _) :=
      yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rwa [← yonedaEquiv_comp, Category.id_comp]
  · obtain rfl : y = yonedaEquiv (𝟙 _) :=
      yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rwa [← yonedaEquiv_comp, Category.id_comp]

/-- **Uniqueness of colimit cocones.** An equivalence between two diagrams extends to an equivalence
between their colimit cocones. -/
theorem IsColimitCocone.exists_isEquivalence {φ ψ : join K Δ[0] ⟶ Y} (hφ : IsColimitCocone φ)
    (hψ : IsColimitCocone ψ)
    {a : Edge ((ihomObj₀Equiv _ _).symm (join.inl _ _ ≫ φ))
      ((ihomObj₀Equiv _ _).symm (join.inl _ _ ≫ ψ))} (ha : a.IsEquivalence) :
    ∃ b : Edge ((ihomObj₀Equiv _ _).symm φ) ((ihomObj₀Equiv _ _).symm ψ), b.IsEquivalence := by
  obtain ⟨g, hg⟩ := (exists_extension_coherentIso_iff (yonedaEquiv.symm a.edge)).2
    ((Edge.isEquivalence_iff_of_edge_eq (by simp)).2 ha)
  let i : (∂Δ[1] : SSet.{u}) ⟶ coherentIso := ∂Δ[1].ι ≫ coherentIso.edgeInclusion
  have : Mono i := mono_comp _ _
  let t : (∂Δ[1] : SSet.{u}) ⟶ (ihom (join K Δ[0])).obj Y :=
    boundary.descOne ((ihomObj₀Equiv _ _).symm φ) ((ihomObj₀Equiv _ _).symm ψ)
  have ht₀ : t.app _ (yonedaEquiv (boundary.ι 1)) = (ihomObj₀Equiv _ _).symm φ := by
    rw [← yonedaEquiv_comp, boundary.ι_one_comp_descOne, Equiv.apply_symm_apply]
  have ht₁ : t.app _ (yonedaEquiv (boundary.ι 0)) = (ihomObj₀Equiv _ _).symm ψ := by
    rw [← yonedaEquiv_comp, boundary.ι_zero_comp_descOne, Equiv.apply_symm_apply]
  have h : t ≫ (pre (join.inl K Δ[0])).app Y = i ≫ g := by
    refine boundary.isPushout_ι_one_ι_zero.hom_ext ?_ ?_ <;> apply yonedaEquiv.injective
    · rw [yonedaEquiv_comp, NatTrans.comp_app_apply, ht₀, Category.assoc, hg, boundary.ι_ι_assoc,
        stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
      exact Eq.trans (by simp) a.src_eq.symm
    · rw [yonedaEquiv_comp, NatTrans.comp_app_apply, ht₁, Category.assoc, hg, boundary.ι_ι_assoc,
        stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
      exact Eq.trans (by simp) a.tgt_eq.symm
  let f : K ⟶ (ihom coherentIso).obj Y := ihomSwapEquiv _ _ _ g
  let ψ' : join K Δ[0] ⟶ (ihom (∂Δ[1] : SSet.{u})).obj Y := ihomSwapEquiv _ _ _ t
  have hf : join.inl _ _ ≫ ψ' = f ≫ (pre i).app Y := by
    rw [← ihomSwapEquiv_comp_pre_app, ← ihomSwapEquiv_comp, h]
  have hψ' : ∀ x, IsColimitCocone (ψ' ≫ evalAt x Y) := forall_boundary_one
    (by rw [ihomSwapEquiv_evalAt, ht₀, Equiv.apply_symm_apply]; exact hφ)
    (by rw [ihomSwapEquiv_evalAt, ht₁, Equiv.apply_symm_apply]; exact hψ)
  have he : coherentIso.edgeInclusion.{u} = yonedaEquiv.symm coherentIso.hom.edge :=
    (Equiv.eq_symm_apply _).2 coherentIso.yonedaEquiv_edgeInclusion
  have hi₀ : i.app _ (yonedaEquiv (boundary.ι 1)) = coherentIso.x₀ := by
    rw [← yonedaEquiv_comp, boundary.ι_ι_assoc, he,
      stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
    exact coherentIso.hom.src_eq
  have hi₁ : i.app _ (yonedaEquiv (boundary.ι 0)) = coherentIso.x₁ := by
    rw [← yonedaEquiv_comp, boundary.ι_ι_assoc, he,
      stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
    exact coherentIso.hom.tgt_eq
  have hc : ∀ s : (coherentIso : SSet.{u}) _⦋0⦌, ∃ c, coslice.IsColimit (f ≫ evalAt s Y) c := by
    have key (x : (∂Δ[1] : SSet.{u}) _⦋0⦌) :
        ∃ c, coslice.IsColimit (f ≫ evalAt (i.app _ x) Y) c :=
      (exists_isColimitCocone_iff _).1 ⟨_, by
        rw [← Category.assoc, hf, Category.assoc, pre_app_comp_evalAt], hψ' x⟩
    intro s
    obtain ⟨⟨⟨_ | _⟩⟩, rfl⟩ := nerveEquiv.symm.surjective s
    · have := key (yonedaEquiv (boundary.ι 1))
      rwa [hi₀] at this
    · have := key (yonedaEquiv (boundary.ι 0))
      rwa [hi₁] at this
  obtain ⟨c, hc⟩ := coslice.exists_forall_isColimit_evalAt hc
  have hc' (s) : IsColimitCocone ((coslice.objEquiv c).val ≫ evalAt s Y) :=
    (isColimitCocone_comp_iff c _ _).2 (hc s)
  obtain ⟨l, -, -, hl⟩ := exists_isColimitCocone_lift (p := (pre i).app Y)
    (coslice.objEquiv c).property (isColimitCocone_of_forall_evalAt _ hc')
    (isColimitCocone_of_forall_evalAt _ fun s ↦ by
      rw [Category.assoc, pre_app_comp_evalAt]; exact hc' _)
    (isColimitCocone_of_forall_evalAt _ hψ') hf
  let L := ihomSwapEquiv _ _ _ l
  have hL : i ≫ L = t := by
    rw [← ihomSwapEquiv_comp_pre_app, hl, ← ihomSwapEquiv_symm, Equiv.symm_apply_apply]
  have hL' := isEquivalence_of_extension_coherentIso (g := L) rfl
  have hs : ((ihom (join K Δ[0])).obj Y).δ 1 (yonedaEquiv (coherentIso.edgeInclusion ≫ L)) =
      (ihomObj₀Equiv _ _).symm φ := by
    rw [← ht₀, ← hL, NatTrans.comp_app_apply, hi₀, yonedaEquiv_comp,
      coherentIso.yonedaEquiv_edgeInclusion]
    exact (δ_naturality_apply L 1 _).symm.trans (congrArg _ coherentIso.hom.src_eq)
  have ht : ((ihom (join K Δ[0])).obj Y).δ 0 (yonedaEquiv (coherentIso.edgeInclusion ≫ L)) =
      (ihomObj₀Equiv _ _).symm ψ := by
    rw [← ht₁, ← hL, NatTrans.comp_app_apply, hi₁, yonedaEquiv_comp,
      coherentIso.yonedaEquiv_edgeInclusion]
    exact (δ_naturality_apply L 0 _).symm.trans (congrArg _ coherentIso.hom.tgt_eq)
  let b : Edge ((ihomObj₀Equiv _ _).symm φ) ((ihomObj₀Equiv _ _).symm ψ) := ⟨_, hs, ht⟩
  exact ⟨b, (Edge.isEquivalence_iff_of_edge_eq (e := b) (e' := Edge.mk' _) rfl).2 hL'⟩

/-- Two colimit cocones over diagrams that are related by a pointwise equivalence are equivalent. -/
theorem IsColimitCocone.exists_isEquivalence_of_homotopy {φ ψ : join K Δ[0] ⟶ Y}
    (hφ : IsColimitCocone φ) (hψ : IsColimitCocone ψ)
    (h : ∃ H : Homotopy (join.inl _ _ ≫ φ) (join.inl _ _ ≫ ψ),
      ∀ k, (H.component k).IsEquivalence) :
    ∃ b : Edge ((ihomObj₀Equiv _ _).symm φ) ((ihomObj₀Equiv _ _).symm ψ), b.IsEquivalence := by
  obtain ⟨H, hH⟩ := h
  refine hφ.exists_isEquivalence hψ (a := (ihomEdgeEquiv _ _).symm H)
    ((Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun k ↦ ?_)
  simpa only [Homotopy.component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff] using hH k

end SSet
