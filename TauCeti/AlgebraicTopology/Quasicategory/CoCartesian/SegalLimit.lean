/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalCondition
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.LimitCone
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Op
import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberColimit
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FiberwiseRealizations

/-!
# Limits in the fibres of a Segal fibration

Let `p : X ⟶ S` satisfy the Segal condition along edges `e i : s ⟶ r i`, so that the fibre over `s`
is the product of the fibres over the vertices `r i`. If these have limits of a shape, then so does
the fibre over `s`, and the transport functors along the edges `e i` preserve them.

## Main definitions

* `SSet.HasLimitCones J X`: all diagrams of shape `Jᵒᵖ` in `X` have limits.

## Main results

* `SSet.IsSegalAlong.hasLimitCones`: limits in the fibre over `s`.
* `SSet.IsSegalAlong.isLimitCone_comp_transport`: the transports along `e i` preserve them.
-/

public section

universe u

open CategoryTheory Limits Simplicial

namespace SSet

variable {X Y S J : SSet.{u}}

/-- Every diagram of shape `Jᵒᵖ` in `X` has a limit. -/
def HasLimitCones (J X : SSet.{u}) : Prop :=
  ∀ d : J.op ⟶ X, ∃ χ : (join J Δ[0]).op ⟶ X,
    opFunctor.map (join.inl _ _) ≫ χ = d ∧ IsLimitCone χ

lemma hasLimitCones_iff : HasLimitCones J X ↔ ∀ d : J.op ⟶ X, ∃ χ : (join J Δ[0]).op ⟶ X,
    opFunctor.map (join.inl _ _) ≫ χ = d ∧ IsLimitCone χ := Iff.rfl

/-- Categorical equivalences preserve and reflect limit cones. -/
lemma QCat.IsCategoricalEquivalence.isLimitCone_comp_iff {U V : QCat.{u}} {F : U ⟶ V}
    (hF : QCat.IsCategoricalEquivalence F) (χ : (join J Δ[0]).op ⟶ U.obj) :
    IsLimitCone (χ ≫ F.hom) ↔ IsLimitCone χ := by
  rw [isLimitCone_iff, isLimitCone_iff, opTranspose_comp]
  exact hF.op.isColimitCocone_comp_iff _

section Product

variable {ι : Type} {A : ι → SSet.{u}}

private lemma opPi_hom_ext {W : SSet.{u}} {f g : W ⟶ (∏ᶜ A).op}
    (h : ∀ i, f ≫ opFunctor.map (Pi.π A i) = g ≫ opFunctor.map (Pi.π A i)) : f = g := by
  obtain ⟨f, rfl⟩ := opTranspose.surjective f
  obtain ⟨g, rfl⟩ := opTranspose.surjective g
  exact congrArg _ (Pi.hom_ext _ _ fun i ↦ opTranspose.injective (by
    rw [opTranspose_comp, opTranspose_comp, h]))

/-- The opposite of a product is the product of the opposites. -/
private noncomputable def opPiIso (A : ι → SSet.{u}) : (∏ᶜ A).op ≅ piObj fun i ↦ (A i).op where
  hom := piObj.lift fun i ↦ opFunctor.map (Pi.π A i)
  inv := opTranspose (Pi.lift fun i ↦ opTranspose.symm (piObj.proj _ i))
  hom_inv_id := opPi_hom_ext fun i ↦ by
    rw [Category.assoc, ← opTranspose_comp, limit.lift_π, Fan.mk_π_app, Equiv.apply_symm_apply,
      piObj.lift_proj, Category.id_comp]
  inv_hom_id := piObj.hom_ext fun i ↦ by
    rw [Category.assoc, piObj.lift_proj, ← opTranspose_comp]
    simp

/-- A cone in a product is a limit cone if its components are. -/
theorem isLimitCone_of_forall_π {χ : (join J Δ[0]).op ⟶ ∏ᶜ A}
    (h : ∀ i, IsLimitCone (χ ≫ Pi.π A i)) : IsLimitCone χ := by
  rw [isLimitCone_iff, ← isColimitCocone_comp_iff_of_isIso _ (opPiIso A).hom]
  refine isColimitCocone_of_forall_proj fun i ↦ ?_
  rw [Category.assoc, opPiIso, piObj.lift_proj, ← opTranspose_comp]
  exact isLimitCone_iff.1 (h i)

/-- If the factors of a product have limits of a shape, then so does the product, and they are
computed componentwise. -/
theorem hasLimitCones_pi [∀ i, (A i).Quasicategory] (hA : ∀ i, HasLimitCones J (A i)) :
    HasLimitCones J (∏ᶜ A) ∧ ∀ (χ : (join J Δ[0]).op ⟶ ∏ᶜ A), IsLimitCone χ →
      ∀ i, IsLimitCone (χ ≫ Pi.π A i) := by
  have key (d : J.op ⟶ ∏ᶜ A) : ∃ χ : (join J Δ[0]).op ⟶ ∏ᶜ A,
      opFunctor.map (join.inl _ _) ≫ χ = d ∧ IsLimitCone χ ∧ ∀ i, IsLimitCone (χ ≫ Pi.π A i) := by
    choose χ hχ hχ' using fun i ↦ hasLimitCones_iff.1 (hA i) (d ≫ Pi.π A i)
    have h (i) : IsLimitCone (Pi.lift χ ≫ Pi.π A i) := by
      rw [limit.lift_π]
      exact hχ' i
    exact ⟨Pi.lift χ, Pi.hom_ext _ _ fun i ↦ by rw [Category.assoc, limit.lift_π, Fan.mk_π_app, hχ],
      isLimitCone_of_forall_π h, h⟩
  refine ⟨fun d ↦ (key d).imp fun _ h ↦ ⟨h.1, h.2.1⟩, fun χ hχ i ↦ ?_⟩
  obtain ⟨χ', h, hχ', h'⟩ := key (opFunctor.map (join.inl _ _) ≫ χ)
  exact hχ'.comp_of_comp hχ h (h' i)

end Product

namespace IsSegalAlong

variable {ι : Type} {p : X ⟶ S} [InnerFibration p] {s : S _⦋0⦌} {r : ι → S _⦋0⦌}
  {e : ∀ i, Edge s (r i)}

/-- The fibre over the source of a Segal family of edges has limits if the fibres over the targets
do. -/
theorem hasLimitCones (hp : IsSegalAlong p e) (hr : ∀ i, HasLimitCones J (fiber p (r i))) :
    HasLimitCones J (fiber p s) := by
  obtain ⟨T, hT⟩ := (isSegalAlong_iff p e).1 hp
  obtain ⟨h, -⟩ := hasLimitCones_pi hr
  intro d
  obtain ⟨χ, hχ, hχ'⟩ := h (d ≫ CoCartesianTransport.piFunctor T)
  obtain ⟨c, hc, -⟩ := hT.op.exists_isColimit (opTranspose d)
    ⟨_, (isColimitCocone_iff_of_eq (φ := opTranspose χ)
      ((opTranspose_map_comp _ _).symm.trans
        ((congrArg _ hχ).trans (opTranspose_comp _ _)))).1 (isLimitCone_iff.1 hχ')⟩
  obtain ⟨χ', h⟩ := opTranspose.surjective (coslice.objEquiv c).val
  refine ⟨χ', opTranspose.injective ?_, isLimitCone_iff.2 (h ▸ (isColimitCocone_iff c).2 hc)⟩
  rw [opTranspose_map_comp, h]
  exact (coslice.objEquiv c).property

/-- The transports along a Segal family of edges preserve limits. -/
theorem isLimitCone_comp_transport (hp : IsSegalAlong p e)
    (hr : ∀ i, HasLimitCones J (fiber p (r i))) (T : ∀ i, CoCartesianTransport p (e i))
    {χ : (join J Δ[0]).op ⟶ (fiber p s : SSet)} (hχ : IsLimitCone χ) (i : ι) :
    IsLimitCone (χ ≫ (T i).functor) := by
  have hT := hp.isCategoricalEquivalence_piFunctor T
  have h := (hasLimitCones_pi hr).2 _ ((hT.isLimitCone_comp_iff χ).2 hχ) i
  have hi : (χ ≫ CoCartesianTransport.piFunctor T) ≫ Pi.π _ i = χ ≫ (T i).functor := by
    rw [Category.assoc, CoCartesianTransport.piFunctor_π]
  exact hi ▸ h

end IsSegalAlong

end SSet
