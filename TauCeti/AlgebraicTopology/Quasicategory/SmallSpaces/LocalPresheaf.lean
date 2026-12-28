/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceFrom
public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctorsOp
import TauCeti.AlgebraicTopology.Quasicategory.Core
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.AdjointFunctorTheorem
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Op
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceFrom.Yoneda
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.MappingFunctor

/-!
# Presheaves of spaces which take given colimit cocones to limit cones

Let `A` be a small quasicategory and `y : A ⟶ P(A)` the Yoneda embedding. A cocone `G` in `A` has a
comparison map in `P(A)`, from the colimit of `y ∘ G` to `y` of the cone point. We show that a
presheaf `φ` takes `G` to a limit cone of spaces exactly when `φ` is local with respect to the
comparison map. We regard `φ` as a functor from `A` to the opposite of the quasicategory of spaces,
so that the condition is that it takes `G` to a colimit cocone.

Now let `H : P(A) ⟶ D` be a functor which preserves small colimits, with right adjoint `R`. Then
`H ∘ y` takes `G` to a colimit cocone exactly when every presheaf `R d` takes `G` to a limit cone.

## Main definitions

* `SSet.presheaves.toOp φ`: the presheaf `φ` as a functor from `A` to the opposite of the
  quasicategory of spaces.

## Main results

* `SSet.presheaves.exists_comparison`: the comparison map.
* `SSet.presheaves.isContinuous_iff_forall_rightAdjoint`: the statement about `H` and `R`.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.3.6.2 and 5.5.4.20.
-/

public section

universe w' w

open CategoryTheory Opposite Simplicial

namespace SSet.presheaves

open QCat

variable {A : SSet.{w + 1}}

/-- A presheaf of spaces on `A`, as a functor from `A` to the opposite of the quasicategory of
spaces. -/
@[expose] noncomputable def toOp (φ : (presheaves A) _⦋0⦌) : A ⟶ smallSpaces.{w}.op :=
  (opFunctorCompOpFunctorIso.app A).inv ≫ opFunctor.map (ihomObj₀Equiv A.op smallSpaces.{w} φ)

variable [Quasicategory A] [Small.{w} (Σ n : ℕ, A _⦋n⦌)]

/-- **The comparison map of a cocone.** For a small cocone `G` in `A` there is an edge `v` of the
quasicategory of presheaves of spaces such that a presheaf takes `G` to a limit cone exactly when it
is local with respect to `v`, and a functor `H` which preserves small colimits takes the image of
`G` under the Yoneda embedding to a colimit cocone exactly when it takes `v` to an equivalence. -/
theorem exists_comparison {K : SSet.{w + 1}} [Small.{w} (Σ n : ℕ, K _⦋n⦌)]
    (G : join K Δ[0] ⟶ A) : ∃ v : (presheaves A) _⦋1⦌,
      (∀ φ : (presheaves A) _⦋0⦌, IsColimitCocone (G ≫ toOp φ) ↔
        (Edge.opEquiv (Edge.mk' v)).IsEquivalenceFrom (opObjEquiv.symm φ)) ∧
      ∀ (D : SSet.{w + 1}) [Quasicategory D] (H : presheaves A ⟶ D)
        [PreservesColimitsOfSize.{w, w + 1} H],
          IsColimitCocone (G ≫ yonedaEmbedding A ≫ H) ↔ ((Edge.mk' v).map H).IsEquivalence := by
  let y := yonedaEmbedding A
  obtain ⟨c, hc⟩ := HasColimitsOfSize.exists_isColimit_of_small.{w, w + 1} (C := presheaves A)
      (join.inl K Δ[0] ≫ G ≫ y)
  have hψ := (isColimitCocone_iff c).2 hc
  obtain ⟨v, hv⟩ := hψ.exists_isColimitCocone_comp_iff (φ' := G ≫ y)
    (coslice.objEquiv c).property
  have key (D : SSet.{w + 1}) [Quasicategory D] (H : presheaves A ⟶ D)
      [PreservesColimitsOfSize.{w, w + 1} H] :
      IsColimitCocone (G ≫ y ≫ H) ↔ ((Edge.mk' v).map H).IsEquivalence := by
    rw [← Category.assoc, hv H ?_]
    · exact Edge.isEquivalence_iff_of_edge_eq rfl
    · exact (isColimitCocone_comp_iff c H (Category.id_comp _)).2
        (PreservesColimitsOfSize.isColimit_map_of_small.{w, w + 1} H _ hc)
  refine ⟨v, fun φ ↦ ?_, fun D _ H _ ↦ key D H⟩
  obtain ⟨φ, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective φ
  obtain ⟨M, hM, hMφ, hM'⟩ := yonedaEmbedding.exists_mapping_functor φ
  let o := opFunctorCompOpFunctorIso.app (presheaves A)
  let H : presheaves A ⟶ smallSpaces.{w}.op := o.inv ≫ opFunctor.map M
  have : PreservesColimitsOfSize.{w, w + 1} (opFunctor.map M) :=
    (preservesColimitsOfSize_op_iff M).2 hM
  have h : EquivalentFunctors (y ≫ H) (toOp ((ihomObj₀Equiv _ _).symm φ)) := by
    have h₁ : y ≫ H = (opFunctorCompOpFunctorIso.app A).inv ≫ opFunctor.map (opFunctor.map y ≫ M) :=
      rfl
    rw [h₁, toOp, Equiv.apply_symm_apply]
    exact hMφ.op.comp_left _
  rw [← hM', ← Edge.isEquivalence_opEquiv_iff]
  refine Iff.trans ?_ ((key _ H).trans (Edge.isEquivalence_iff_of_edge_eq ?_))
  · let X : ColimitSketch (fun _ : Unit ↦ K) := ⟨A, fun _ G' ↦ G' = G⟩
    have hX (f : A ⟶ smallSpaces.{w}.op) : X.IsContinuous f ↔ IsColimitCocone (G ≫ f) :=
      ⟨fun h ↦ h () G rfl, fun h _ _ hG ↦ hG ▸ h⟩
    exact (hX _).symm.trans ((h.isContinuous_iff (X := X)).symm.trans (hX _))
  · rw [Edge.map_edge, Edge.opEquiv_edge, Edge.map_edge, Edge.opEquiv_edge]
    simp [H, o, opFunctor_map]

variable {ι : Type w'} {K : ι → SSet.{w + 1}} [∀ i, Small.{w} (Σ n : ℕ, (K i) _⦋n⦌)]
  {X : ColimitSketch K}

/-- Let `X` be a small sketch and `H ⊣ R` an adjunction between the quasicategory of presheaves of
spaces on `X` and `D`. The restriction of `H` to `X` takes the distinguished cocones to colimit
cocones exactly when all presheaves in the image of `R` take them to limit cones. -/
theorem isContinuous_iff_forall_rightAdjoint [Quasicategory X.carrier]
    [Small.{w} (Σ n : ℕ, X.carrier _⦋n⦌)] {D : QCat.{w + 1}} [IsLocallySmall.{w} D.obj]
    {H : (⟨presheaves X.carrier, inferInstance⟩ : QCat.{w + 1}) ⟶ D}
    {R : D ⟶ (⟨presheaves X.carrier, inferInstance⟩ : QCat.{w + 1})}
    (adj : Bicategory.Adjunction H R) :
    X.IsContinuous (yonedaEmbedding X.carrier ≫ H.hom) ↔
      ∀ d : D.obj _⦋0⦌, X.IsContinuous (toOp (R.hom.app _ d)) := by
  have : PreservesColimitsOfSize.{w, w + 1} H.hom :=
    (exists_adjunction_iff_preservesColimitsOfSize H).1 ⟨R, ⟨adj⟩⟩
  obtain ⟨adj'⟩ := nonempty_adjunction_op adj
  refine ⟨fun h d i G hG ↦ ?_, fun h i G hG ↦ ?_⟩
  · obtain ⟨v, hv, hv'⟩ := exists_comparison G
    have h₁ := (Edge.isEquivalence_opEquiv_iff _).2 ((hv' _ H.hom).1 (h i G hG))
    rw [hv]
    refine (Edge.isEquivalenceFrom_iff_of_adjunction adj' _ (opObjEquiv.symm d)).2 ?_
    exact (Edge.isEquivalenceFrom_iff_of_edge_eq (Edge.opEquiv_map_edge _ _) _).1
      (h₁.isEquivalenceFrom _)
  · obtain ⟨v, hv, hv'⟩ := exists_comparison G
    refine (hv' _ H.hom).2 ((Edge.isEquivalence_opEquiv_iff _).1 ?_)
    have h₁ (d : D.obj _⦋0⦌) :
        (Edge.opEquiv ((Edge.mk' v).map H.hom)).IsEquivalenceFrom (opObjEquiv.symm d) :=
      (Edge.isEquivalenceFrom_iff_of_edge_eq (Edge.opEquiv_map_edge _ _) _).2
        ((Edge.isEquivalenceFrom_iff_of_adjunction adj' _ (opObjEquiv.symm d)).1
          ((hv _).1 (h d i G hG)))
    exact Edge.isEquivalence_of_isEquivalenceFrom (h₁ _) (h₁ _)

end SSet.presheaves
