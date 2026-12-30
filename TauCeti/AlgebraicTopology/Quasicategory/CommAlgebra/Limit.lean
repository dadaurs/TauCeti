/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalLimit
public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Underlying
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyLimit
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberLimit
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.LimitEdges
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.InertEdges
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.OfEdge

/-!
# Limits of commutative algebras

Let `q : C^⊗ ⟶ N(Fin_*)` be a symmetric monoidal quasicategory with underlying quasicategory `C`,
and let `J` be a simplicial set with a vertex whose inclusion is left anodyne, for example an
initial vertex. If `C` has limits of shape `Jᵒᵖ`, then so does the quasicategory of commutative
algebras, and they are computed on underlying objects. There is no condition on the tensor product.

## Main results

* `SSet.SymmetricMonoidal.hasFiberwiseLimits`: `C^⊗` has fibrewise limits.
* `SSet.algebraFunctors.exists_isLimitCone`: limits of commutative algebras.

## References

* J. Lurie, *Higher Algebra*, Corollary 3.2.2.5.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.FinPointed

namespace SSet

variable {X J : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} [SymmetricMonoidal q]
  (hq : HasLimitCones J (fiber q (FinPointed.mk 1).vertex)) {x : J _⦋0⦌}

include hq

/-- The fibres of a symmetric monoidal quasicategory have the limits which the underlying
quasicategory has. -/
theorem SymmetricMonoidal.hasLimitCones_fiber (s : (nerve FinPointed.{u}) _⦋0⦌) :
    HasLimitCones J (fiber q s) := by
  obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective s
  exact ((isSegal_iff_isSegalAlong q).1 SymmetricMonoidal.isSegal n).hasLimitCones fun _ ↦ hq

/-- A symmetric monoidal quasicategory has the fibrewise limits which the underlying quasicategory
has. -/
theorem SymmetricMonoidal.hasFiberwiseLimits (hx : leftAnodyneExtensions (const x : Δ[0] ⟶ J)) :
    HasFiberwiseLimits J q := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have : X.Quasicategory := quasicategory_of_innerFibration q
  exact hasFiberwiseLimits_of_fiber q hx fun s ↦
    hasLimitCones_iff.1 (SymmetricMonoidal.hasLimitCones_fiber hq s)

/-- A pointwise limit of functors which send inert maps to coCartesian edges sends inert maps to
coCartesian edges. -/
private lemma preservesMarked_conePoint (hx : leftAnodyneExtensions (const x : Δ[0] ⟶ J))
    {χ : (join J Δ[0]).op ⟶ ihomFamily q algebraShape}
    (hχ : ∀ k, IsLimitCone (χ ≫ ihomFamily.evalAt q algebraShape k))
    (h : ∀ k, ihomFamily.PreservesMarked algebraInertEdges
      ((opFunctor.map (join.inl _ _) ≫ χ).app _ k)) :
    ihomFamily.PreservesMarked algebraInertEdges (χ.app _ (conePoint J)) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have := IsWeaklyContractible.of_leftAnodyneExtensions_const hx
  refine ihomFamily.preservesMarked_of_forall_ρ fun n i ↦ ?_
  have hs := (isSegal_iff_isSegalAlong q).1 SymmetricMonoidal.isSegal n
  obtain ⟨T, -⟩ := (isSegalAlong_iff q _).1 hs
  let e : Edge n.vertex (FinPointed.mk 1).vertex := nerve.edgeMk (ρ i)
  have hev (k : (nerve FinPointed.{u}) _⦋0⦌) :
      (χ ≫ ihomFamily.evalAt q algebraShape k) ≫ q = const k := by
    rw [ihomFamily.comp_evalAt, Category.assoc, ihomFamily.ev_comp, lift_whiskerLeft_assoc]
    exact lift_fst _ _
  let Φ : Homotopy (χ ≫ ihomFamily.evalAt q algebraShape n.vertex)
      (χ ≫ ihomFamily.evalAt q algebraShape (FinPointed.mk 1).vertex) :=
    .mk' (lift (snd _ _ ≫ yonedaEquiv.symm e.edge) (fst _ _ ≫ χ) ≫ ihomFamily.ev q algebraShape)
      (by
        rw [comp_lift_assoc, ihomFamily.comp_evalAt, Edge.ι₀_snd_yonedaEquiv_symm_edge,
          ι₀_fst_assoc])
      (by
        rw [comp_lift_assoc, ihomFamily.comp_evalAt, Edge.ι₁_snd_yonedaEquiv_symm_edge,
          ι₁_fst_assoc])
  have hΦ : Φ.h ≫ q = snd _ _ ≫ yonedaEquiv.symm e.edge := by
    rw [Homotopy.mk'_h, Category.assoc, ihomFamily.ev_comp, lift_whiskerLeft_assoc]
    exact lift_fst _ _
  have hc (v) : (Φ.component v).edge =
      ((e.tensor (Edge.id (χ.app _ v))).map (ihomFamily.ev q algebraShape)).edge := by
    rw [Homotopy.component_edge, Homotopy.mk'_h, comp_lift_assoc, lift_snd_assoc, lift_fst_assoc,
      Category.id_comp, const_comp, yonedaEquiv_comp]
    exact congrArg ((ihomFamily.ev q algebraShape).app _)
      (Prod.ext (yonedaEquiv.apply_symm_apply e.edge) (yonedaEquiv_const_one _))
  let χ₀ := fiber.lift _ q n.vertex (hev n.vertex)
  have hχ₀ : χ₀ ≫ (fiber q n.vertex).ι = _ := fiber.lift_ι _ _ _ _
  have hl : IsLimitCone χ₀ := isLimitCone_of_comp_fiber_ι q (by rw [hχ₀]; exact hχ _)
  have hT := (hs.isLimitCone_comp_transport (fun _ ↦ hq) T hl i).comp_fiber_ι q hx
  refine (IsLimitCone.isCoCartesian_component (T i) Φ hΦ (hχ _) hχ₀
    (by rwa [Category.assoc] at hT) fun k ↦ ?_).of_edge_eq (hc _)
  exact (ihomFamily.preservesMarked_iff.1 (h k) e (isInert_ρ i)).of_edge_eq (hc _).symm

/-- **Limits of commutative algebras.** If the underlying quasicategory has limits of shape `Jᵒᵖ`,
where the inclusion of a vertex of `J` is left anodyne, then so does the quasicategory of
commutative algebras, and the values of a limit are the limits of the values. -/
theorem algebraFunctors.exists_isLimitCone (hx : leftAnodyneExtensions (const x : Δ[0] ⟶ J))
    (d : J.op ⟶ algebraFunctors q) :
    ∃ χ : (join J Δ[0]).op ⟶ algebraFunctors q, opFunctor.map (join.inl _ _) ≫ χ = d ∧
      IsLimitCone χ ∧ ∀ k, IsLimitCone (χ ≫ eval q k) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have := IsWeaklyContractible.of_leftAnodyneExtensions_const hx
  obtain ⟨χ, hχd, hχ, -, hχk⟩ := ihomFamily.exists_isLimitCone_evalAt
    (SymmetricMonoidal.hasFiberwiseLimits hq hx) (d ≫ markedFamily.ι q _ _)
    (z := yonedaEquiv (𝟙 _)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hd (k) : ihomFamily.PreservesMarked algebraInertEdges
      ((opFunctor.map (join.inl _ _) ≫ χ).app _ k) := by
    rw [hχd]
    exact (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (d.app _ k).property
  let χ' : (join J Δ[0]).op ⟶ algebraFunctors q :=
    Subcomplex.lift χ ((range_le_fullEnhancedSubcategory_iff _ _).2 fun v ↦ by
      obtain ⟨k, rfl⟩ | rfl := opJoin_eq_inl_or_conePoint v
      · exact hd k
      · exact preservesMarked_conePoint hq hx hχk hd)
  have hχ' : χ' ≫ markedFamily.ι q _ _ = χ := Subcomplex.lift_ι _ _
  refine ⟨χ', ?_, isLimitCone_of_comp_fullEnhancedSubcategory_ι _ (by rwa [hχ']), fun k ↦ ?_⟩
  · rw [← cancel_mono (markedFamily.ι q algebraShape algebraInertEdges), Category.assoc, hχ', hχd]
  · rw [← Category.assoc, hχ']
    exact hχk k

end SSet
