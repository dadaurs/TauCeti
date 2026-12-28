/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexAccessible
import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Retract
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactPartULift
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.GabrielUlmer
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSelfCompact
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexULift
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.ULift

/-!
# Self-compactness of `Pr^L_κ` for successor cardinals

Let `κ` be the successor of an infinite cardinal in the universe `w`. The quasicategory
`Pr^L_κ` of `κ`-presentable quasicategories with ambient universe `w + 1` is an object of the
quasicategory `Pr^L_κ` with ambient universe `w + 2`. We show that it is `κ`-compact there.

By Gabriel–Ulmer duality `Pr^L_κ` is equivalent to `Rex_κ`, and `Rex_κ` does not depend on the
ambient universe. Hence the statement follows from the self-compactness of `Rex_κ`
(`SSet.isCardinalCompact_vertex_compactPart_rexCardinal`).

## Main results

* `SSet.isCardinalCompact_vertex_prLCardinal`: the quasicategory `Pr^L_κ` is a `κ`-compact object
  of `Pr^L_κ`.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Proposition 2.11 and Corollary 2.12.
-/

public section

open CategoryTheory Limits Simplicial Opposite

universe w v

namespace SSet

open CatInftyΔ QCat

variable {κ : Cardinal.{w}}

/-- An object of `Rex_κ` in the smallest universe is `κ`-compact if and only if its universe lift
is. -/
private lemma isCardinalCompact_vertex_ulift_iff (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    {A : QCat.{w}} (hA : IsRexObject.{w, w} κ A) (hA' : IsRexObject.{w, max w v} κ (ulift.{v} A)) :
    IsCardinalCompact (vertex _ _ (ulift.{v} A) hA' : RexCardinal.{w, max w v} κ _⦋0⦌) κ ↔
      IsCardinalCompact (vertex _ _ A hA : RexCardinal.{w, w} κ _⦋0⦌) κ := by
  have := (cardinalPresentableObjects_rexCardinal.{w, w} hκ hκ').1
  rw [← isCardinalCompact_uliftFunctorObjEquiv_iff.{w, max w v + 1, w + 1},
    ← (isCategoricalEquivalence_uliftRex.{w, v} hκ').isCardinalCompact_iff _ κ]
  exact iff_of_eq (congrArg (IsCardinalCompact · κ) (uliftRex_app_vertex.{w, v} hκ' A hA).symm)

/-- Equivalent objects of `Pr^L_κ` are `κ`-compact at the same time. -/
private lemma isCardinalCompact_vertex_prL_iff {X Y : QCat.{max w v}} {f : X ⟶ Y}
    (hf : IsCategoricalEquivalence f) (hX : cardinalPresentableObjects.{w, v} κ X)
    (hY : cardinalPresentableObjects.{w, v} κ Y) :
    IsCardinalCompact (vertex _ _ X hX : PrLCardinal.{w, v} κ _⦋0⦌) κ ↔
      IsCardinalCompact (vertex _ _ Y hY : PrLCardinal.{w, v} κ _⦋0⦌) κ := by
  have h {X Y : QCat.{max w v}} (g : X ⟶ Y) (hg : IsCategoricalEquivalence g) :
      preservesColimitsAndCompactObjects.{w, max w v} κ g := by
    obtain ⟨_, _, ⟨a⟩, _⟩ := hg.exists_mutual_adjunction
    exact ⟨preservesSmallColimits_of_adjunction.{w, max w v} a,
      fun x hx ↦ hg.isCardinalCompact_obj x κ⟩
  exact (isEquivalence_edgeEquiv_symm _ (preservesColimitsAndCompactObjects.{w} κ) hX hY hf (h f hf)
    fun g hg ↦ h g hg).isCardinalCompact_iff

/-- **Self-compactness of `Pr^L_κ`.** Let `κ` be the successor of an infinite cardinal. The
quasicategory `Pr^L_κ` of `κ`-presentable quasicategories, and functors that preserve small colimits
and `κ`-compact objects, is a `κ`-compact object of the quasicategory `Pr^L_κ` for the next
universe. -/
theorem isCardinalCompact_vertex_prLCardinal {ν : Cardinal.{w}} (hν : Cardinal.aleph0 ≤ ν)
    (hκ : κ = Order.succ ν)
    (h : cardinalPresentableObjects.{w, w + 2} κ ⟨PrLCardinal.{w, w + 1} κ, inferInstance⟩) :
    IsCardinalCompact (vertex _ _ ⟨PrLCardinal.{w, w + 1} κ, inferInstance⟩ h :
      PrLCardinal.{w, w + 2} κ _⦋0⦌) κ := by
  have hr : κ.IsRegular := hκ ▸ Cardinal.isRegular_succ hν
  have hκ' : Cardinal.aleph0 < κ := hκ ▸ Order.lt_succ_of_le hν
  let S : QCat.{w + 1} := ⟨RexCardinal.{w, w} κ, inferInstance⟩
  have hS : cardinalPresentableObjects.{w, w + 1} κ S :=
    cardinalPresentableObjects_rexCardinal.{w, w} hr hκ'
  have := hS.1
  have := hS.2
  let C := compactPart S κ
  have hC : IsRexObject.{w, w + 1} κ C := hS.isRexObject_compactPart
  have h₁ : IsCardinalCompact (vertex _ _ C hC : RexCardinal.{w, w + 1} κ _⦋0⦌) κ :=
    isCardinalCompact_vertex_compactPart_rexCardinal hν hκ hS
  -- a small model of the compact part
  obtain ⟨L, _, f, hf, hL⟩ := IsRexObject.exists_small_model.{w, w + 1} hC
  have : Quasicategory L := (quasicategory_uliftFunctor_obj_iff L).1 inferInstance
  let A : QCat.{w} := ⟨L, inferInstance⟩
  have hA : IsRexObject.{w, w} κ A := .of_ulift.{w, w + 1} hκ' hL
  have h₂ : IsCardinalCompact (vertex _ _ (ulift.{w + 2} A) (hA.ulift hκ') :
      RexCardinal.{w, w + 2} κ _⦋0⦌) κ :=
    (isCardinalCompact_vertex_ulift_iff.{w, w + 2} hr hκ' hA _).2
      ((isCardinalCompact_vertex_ulift_iff.{w, w + 1} hr hκ' hA hL).1
        ((isEquivalence_edgeEquiv_rexCardinal hf hL hC).isCardinalCompact_iff.2 h₁))
  -- the compact part of the universe lift
  let U : QCat.{w + 2} := ulift.{w + 2} S
  have hU : cardinalPresentableObjects.{w, w + 2} κ U :=
    ⟨isCardinalAccessible_uliftFunctor_obj.{w, w + 2, w + 1},
      hasColimitsOfSize_uliftFunctor_obj.{w, w + 2, w + 1}⟩
  obtain ⟨g, hg⟩ := exists_isCategoricalEquivalence_ulift_compactPart.{w, w + 2, w + 1} (κ := κ) S
  let i : ulift.{w + 2} A ⟶ ulift.{w + 2} (ulift.{w + 1} A) :=
    ObjectProperty.homMk (uliftFunctorCompIso.app L).inv
  have hi : IsCategoricalEquivalence i := by
    have : IsIso i := ⟨ObjectProperty.homMk (uliftFunctorCompIso.app L).hom,
      ObjectProperty.hom_ext _ (uliftFunctorCompIso.app L).inv_hom_id,
      ObjectProperty.hom_ext _ (uliftFunctorCompIso.app L).hom_inv_id⟩
    exact .of_isIso i
  have h₃ : IsCardinalCompact (vertex _ _ (compactPart U κ) hU.isRexObject_compactPart :
      RexCardinal.{w, w + 2} κ _⦋0⦌) κ :=
    (isEquivalence_edgeEquiv_rexCardinal ((hi.comp (hf.uliftMap.{w + 2})).comp hg) _
      _).isCardinalCompact_iff.1 h₂
  have h₄ : IsCardinalCompact (vertex _ _ U hU : PrLCardinal.{w, w + 2} κ _⦋0⦌) κ := by
    rw [← compactObjectsFunctor_app_vertex κ hU] at h₃
    exact ((isCategoricalEquivalence_compactObjectsFunctor_max.{w, w + 2} hr
      hκ').isCardinalCompact_iff _ κ).1 h₃
  have hR := cardinalPresentableObjects_rexCardinal.{w, w + 1} hr hκ'
  exact (isCardinalCompact_vertex_prL_iff.{w, w + 2}
    (isCategoricalEquivalence_compactObjectsFunctor hr) h hR).2
      ((isCardinalCompact_vertex_prL_iff.{w, w + 2}
        (isCategoricalEquivalence_uliftRex.{w, w + 1} hκ') hU hR).1 h₄)

end SSet
