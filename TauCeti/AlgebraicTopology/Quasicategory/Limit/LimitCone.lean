/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyColimit
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberColimit
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Op
import TauCeti.AlgebraicTopology.Quasicategory.Limit.PresentationInduction
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.OppositeCocone

/-!
# Limit cones as maps from the opposite of a cocone shape

Many constructions with colimits are formulated with cocones `J ⋆ Δ[0] ⟶ X`. To use them for limits
we express a cone of shape `Jᵒᵖ` in `X` as a map `χ : (J ⋆ Δ[0])ᵒᵖ ⟶ X`, and call it a limit cone if
the corresponding map `J ⋆ Δ[0] ⟶ Xᵒᵖ` is a colimit cocone. This is compatible with
`SSet.slice.IsLimit`.

## Main definitions

* `SSet.opTranspose`: maps `Aᵒᵖ ⟶ X` are the maps `A ⟶ Xᵒᵖ`.
* `SSet.IsLimitCone`: limit cones.
* `SSet.HasFiberwiseLimits J p`: every diagram of shape `Jᵒᵖ` in a fibre of `p` has a limit in this
  fibre, which is also a limit in the total space.

## Main results

* `SSet.IsLimitCone.comp_of_comp`: a functor which preserves one limit cone of a diagram preserves
  all of them.
* `SSet.IsColimitCocone.isEquivalence_of_homotopy`, `SSet.IsLimitCone.isEquivalence_of_homotopy`: a
  natural transformation between limit cones, of weakly contractible shape, is an equivalence at the
  cone point if it is an equivalence on the diagrams.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace SSet

variable {A A' J X Y : SSet.{u}}

/-- Maps `Aᵒᵖ ⟶ X` are the same as maps `A ⟶ Xᵒᵖ`. -/
noncomputable def opTranspose : (A.op ⟶ X) ≃ (A ⟶ X.op) :=
  opEquivalence.toAdjunction.homEquiv A X

lemma opTranspose_app (χ : A.op ⟶ X) {n : SimplexCategoryᵒᵖ} (a : A.obj n) :
    (opTranspose χ).app n a = opObjEquiv.symm (χ.app n (opObjEquiv.symm a)) := (rfl)

@[reassoc]
lemma opTranspose_comp (χ : A.op ⟶ X) (F : X ⟶ Y) :
    opTranspose (χ ≫ F) = opTranspose χ ≫ opFunctor.map F :=
  opEquivalence.toAdjunction.homEquiv_naturality_right χ F

@[reassoc]
lemma opTranspose_map_comp (i : A' ⟶ A) (χ : A.op ⟶ X) :
    opTranspose (opFunctor.map i ≫ χ) = i ≫ opTranspose χ :=
  opEquivalence.toAdjunction.homEquiv_naturality_left i χ

lemma opTranspose_const (x : X _⦋0⦌) :
    opTranspose (const x : A.op ⟶ X) = const (X.opObjEquiv.symm x) := by
  ext n a
  rfl

/-- A cone of shape `Jᵒᵖ`, given as a map `(J ⋆ Δ[0])ᵒᵖ ⟶ X`, is a *limit cone* if the corresponding
cocone in `Xᵒᵖ` is a colimit cocone. -/
def IsLimitCone (χ : (join J Δ[0]).op ⟶ X) : Prop := IsColimitCocone (opTranspose χ)

lemma isLimitCone_iff {χ : (join J Δ[0]).op ⟶ X} :
    IsLimitCone χ ↔ IsColimitCocone (opTranspose χ) := Iff.rfl

/-- A map which preserves one limit cone of a diagram preserves all of them. -/
theorem IsLimitCone.comp_of_comp [X.Quasicategory] [Y.Quasicategory] {F : X ⟶ Y}
    {χ χ' : (join J Δ[0]).op ⟶ X} (hχ : IsLimitCone χ) (hχ' : IsLimitCone χ')
    (h : opFunctor.map (join.inl J Δ[0]) ≫ χ = opFunctor.map (join.inl J Δ[0]) ≫ χ')
    (hF : IsLimitCone (χ ≫ F)) : IsLimitCone (χ' ≫ F) := by
  rw [isLimitCone_iff, opTranspose_comp] at hF ⊢
  exact IsColimitCocone.comp_of_comp hχ hχ'
    (by rw [← opTranspose_map_comp, h, opTranspose_map_comp]) hF

variable (J) in
/-- A map `p : X ⟶ Y` *has fibrewise `Jᵒᵖ`-limits* if every diagram of shape `Jᵒᵖ` in a fibre of `p`
has a limit in this fibre, which is also a limit in `X`. -/
def HasFiberwiseLimits (p : X ⟶ Y) : Prop :=
  ∀ (y : Y _⦋0⦌) (d : J.op ⟶ X), d ≫ p = const y →
    ∃ χ : (join J Δ[0]).op ⟶ X,
      opFunctor.map (join.inl _ _) ≫ χ = d ∧ IsLimitCone χ ∧ χ ≫ p = const y

lemma hasFiberwiseLimits_iff {p : X ⟶ Y} : HasFiberwiseLimits J p ↔
    ∀ (y : Y _⦋0⦌) (d : J.op ⟶ X), d ≫ p = const y →
      ∃ χ : (join J Δ[0]).op ⟶ X,
        opFunctor.map (join.inl _ _) ≫ χ = d ∧ IsLimitCone χ ∧ χ ≫ p = const y := Iff.rfl

/-- Fibrewise limits of `p` are fibrewise colimits of the opposite of `p`. -/
theorem hasFiberwiseColimits_opFunctor_map_iff {p : X ⟶ Y} :
    HasFiberwiseColimits J (opFunctor.map p) ↔ HasFiberwiseLimits J p := by
  rw [hasFiberwiseColimits_iff, hasFiberwiseLimits_iff, Y.opObjEquiv.symm.surjective.forall]
  refine forall_congr' fun y ↦ (opTranspose.surjective.forall.trans (forall_congr' fun d ↦ ?_))
  rw [← opTranspose_comp, ← opTranspose_const, opTranspose.apply_eq_iff_eq]
  refine imp_congr_right fun _ ↦ (opTranspose.surjective.exists.trans (exists_congr fun χ ↦ ?_))
  rw [← opTranspose_comp, ← opTranspose_map_comp, ← opTranspose_const,
    opTranspose.apply_eq_iff_eq, opTranspose.apply_eq_iff_eq, isLimitCone_iff]

/-- **Natural transformations of colimit cocones** of a weakly contractible shape are equivalences
at the cone point if they are equivalences on the diagrams. -/
theorem IsColimitCocone.isEquivalence_of_homotopy [IsWeaklyContractible J] [X.Quasicategory]
    {φ ψ : join J Δ[0] ⟶ X} (H : Homotopy φ ψ) (hφ : IsColimitCocone φ) (hψ : IsColimitCocone ψ)
    (h : ∀ k, (H.component ((join.inl J Δ[0]).app _ k)).IsEquivalence) :
    (H.component (yonedaEquiv (join.inr J Δ[0]))).IsEquivalence := by
  let Ψ : join J Δ[0] ⟶ (ihom Δ[1]).obj X := curry ((β_ _ _).hom ≫ H.h)
  have hE (x : (join J Δ[0]) _⦋0⦌) :
      yonedaEquiv (ihomObj₀Equiv _ _ (Ψ.app _ x)) = (H.component x).edge := by
    rw [ihomObj₀Equiv_app, uncurry_curry, lift_braiding_hom_assoc, Homotopy.component_edge]
  have hs (s : (Δ[1] : SSet.{u}) _⦋0⦌) : IsColimitCocone (Ψ ≫ evalAt s X) := by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    rw [curry_evalAt, lift_braiding_hom_assoc]
    fin_cases i
    · convert hφ using 1
      exact H.h₀
    · convert hψ using 1
      exact H.h₁
  have : InnerFibration (toUnit X) :=
    (quasicategory_iff_of_isTerminal _ isTerminalTensorUnit).1 inferInstance
  have key := IsColimitCocone.isCoCartesian_of_isColimitCocone_evalAt (p := toUnit X) hs
    (σ := (ihomObj₀Equiv _ _).symm (toUnit _))
    (uncurry_injective (toUnit_unique _ _)) fun k ↦
      ((Edge.isEquivalence_iff_isCoCartesian _ _ isTerminalTensorUnit).1 (h k)).of_edge_eq
        (hE _).symm
  exact (Edge.isEquivalence_iff_isCoCartesian _ (toUnit X) isTerminalTensorUnit).2
    (key.of_edge_eq (hE _))

variable (J) in
/-- The cone point of the shape `(J ⋆ Δ[0])ᵒᵖ` of cones. -/
noncomputable abbrev conePoint : (join J Δ[0]).op _⦋0⦌ :=
  (join J Δ[0]).opObjEquiv.symm (yonedaEquiv (join.inr J Δ[0]))

/-- **Natural transformations of limit cones** of a weakly contractible shape are equivalences at
the cone point if they are equivalences on the diagrams. -/
theorem IsLimitCone.isEquivalence_of_homotopy [IsWeaklyContractible J] [X.Quasicategory]
    {χ χ' : (join J Δ[0]).op ⟶ X} (H : Homotopy χ χ') (hχ : IsLimitCone χ) (hχ' : IsLimitCone χ')
    (h : ∀ k, (H.component ((opFunctor.map (join.inl J Δ[0])).app _ k)).IsEquivalence) :
    (H.component (conePoint J)).IsEquivalence := by
  let H' : Homotopy (opTranspose χ') (opTranspose χ) :=
    H.op.precomp (opFunctorCompOpFunctorIso.inv.app (join J Δ[0]))
  have hc (x : (join J Δ[0]) _⦋0⦌) : (H'.component x).IsEquivalence ↔
      (H.component ((join J Δ[0]).opObjEquiv.symm x)).IsEquivalence := by
    have h₁ := Homotopy.component_precomp H.op
      (opFunctorCompOpFunctorIso.inv.app (join J Δ[0])) x
    rw [Homotopy.component_op] at h₁
    exact (Edge.isEquivalence_iff_of_edge_eq (congrArg Edge.edge h₁)).trans
      ((Edge.isEquivalence_iff_of_edge_eq ((Edge.op_edge _).trans
        (Edge.opEquiv_edge _).symm)).trans (Edge.isEquivalence_opEquiv_iff
        (H.component ((join J Δ[0]).opObjEquiv.symm x))))
  exact (hc _).1 (IsColimitCocone.isEquivalence_of_homotopy H' hχ' hχ fun k ↦
    (hc _).2 (h (J.opObjEquiv.symm k)))

/-- The vertices of the shape of cones are those of the diagram and the cone point. -/
lemma opJoin_eq_inl_or_conePoint (v : (join J Δ[0]).op _⦋0⦌) :
    (∃ k, (opFunctor.map (join.inl J Δ[0])).app _ k = v) ∨ v = conePoint J := by
  obtain ⟨v, rfl⟩ := (join J Δ[0]).opObjEquiv.symm.surjective v
  obtain ⟨k, rfl⟩ | ⟨y, rfl⟩ := join.exists_eq_inl_or_inr v
  · exact .inl ⟨J.opObjEquiv.symm k, rfl⟩
  · obtain rfl : yonedaEquiv (𝟙 _) = y :=
      yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [← yonedaEquiv_comp, Category.id_comp]
    exact .inr rfl

/-- The inclusion of a full subcategory reflects limit cones. -/
theorem isLimitCone_of_comp_fullEnhancedSubcategory_ι (P : X _⦋0⦌ → Prop)
    {χ : (join J Δ[0]).op ⟶ (X.fullEnhancedSubcategory P : SSet)}
    (h : IsLimitCone (χ ≫ (X.fullEnhancedSubcategory P).ι)) : IsLimitCone χ := by
  rw [isLimitCone_iff, ← isColimitCocone_comp_iff_of_isIso _ (fullEnhancedSubcategory.opIso P).hom]
  refine isColimitCocone_of_comp_fullEnhancedSubcategory_ι _ _ ?_
  rw [Category.assoc, fullEnhancedSubcategory.opIso_hom_ι, ← opTranspose_comp]
  exact isLimitCone_iff.1 h

end SSet
