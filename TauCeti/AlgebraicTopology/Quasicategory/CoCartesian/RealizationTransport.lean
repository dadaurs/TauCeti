/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyColimit
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RealizationPushforward
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FiberwiseRealizations
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CoCartesianArrows

/-!
# CoCartesian transport preserves realizations

Let `q : X ⟶ S` be a coCartesian fibration which has fibrewise realizations: simplicial objects in
the fibres have colimits, which are also colimits in `X`. Then the transport functors between the
fibres of `q` preserve realizations.

## Main results

* `SSet.HasFiberwiseRealizations.isColimitCocone_comp_transport`

## References

* J. Lurie, *Higher Topos Theory*, Propositions 4.3.1.9 and 4.3.1.10.
-/

public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.HasFiberwiseRealizations

variable {X S : SSet.{u}} {q : X ⟶ S}

/-- **Transport preserves realizations.** -/
theorem isColimitCocone_comp_transport [S.Quasicategory] [CoCartesianFibration q]
    (hq : HasFiberwiseRealizations q) {s t : S _⦋0⦌} {e : Edge s t} (T : CoCartesianTransport q e)
    {φ : join simplicialShape.{u} Δ[0] ⟶ (fiber q s : SSet)} (hφ : IsColimitCocone φ) :
    IsColimitCocone (φ ≫ T.functor) := by
  -- Lift the cocone to the quasicategory of coCartesian arrows over `e`.
  have hs := coCartesianArrows.rlp_source q e
  have sq : CommSq (Limits.initial.to _) (Limits.initial.to _) (coCartesianArrows.source q e) φ :=
    ⟨Limits.initialIsInitial.hom_ext _ _⟩
  have := hs _ (MorphismProperty.monomorphisms.infer_property (Limits.initial.to
    (join simplicialShape.{u} Δ[0])))
  let ψ := sq.lift
  have hψ : ψ ≫ coCartesianArrows.source q e = φ := sq.fac_right
  let F : (⟨coCartesianArrows q e, inferInstance⟩ : QCat.{u}) ⟶ ⟨fiber q s, inferInstance⟩ :=
    ObjectProperty.homMk (coCartesianArrows.source q e)
  have hF : QCat.IsCategoricalEquivalence F := .of_rlp_monomorphisms hs
  have hψ' : IsColimitCocone ψ := (hF.isColimitCocone_comp_iff ψ).1 (hψ.symm ▸ hφ)
  -- The targets form a colimit cocone.
  have h := isColimitCocone_of_comp_fiber_ι
    ((congrArg IsColimitCocone (Category.assoc _ _ _).symm).mp
      (hq.isColimitCocone_comp_eval hψ' _ e.yonedaEquiv_symm_edge_app_one))
  refine (EquivalentFunctors.isColimitCocone_iff ?_).2 h
  refine .trans (.of_eq ?_) ((coCartesianArrows.equivalentFunctors_target q e T).comp_left ψ)
  rw [← Category.assoc, hψ]

end SSet.HasFiberwiseRealizations
