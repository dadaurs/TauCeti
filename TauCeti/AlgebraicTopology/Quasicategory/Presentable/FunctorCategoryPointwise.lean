/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Accessible
public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
import TauCeti.AlgebraicTopology.Quasicategory.AccessibleFunctor.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SliceFactorization
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.Limit.TerminalDiagram
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FunctorCategoryCompact
import TauCeti.AlgebraicTopology.Quasicategory.Slice.IdVertex
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalPresentable
import TauCeti.AlgebraicTopology.SimplicialSet.SmallFamily

/-!
# Compact objects of functor categories

Let `κ` be an uncountable regular cardinal, `S` a quasicategory with fewer than `κ` simplices and `D`
a `κ`-accessible quasicategory with small colimits. Then `Fun(S, D)` is `κ`-accessible, and its
`κ`-compact objects are the functors with `κ`-compact values (`SSet.isCardinalAccessible_ihom`,
`SSet.isCardinalCompact_ihom_iff`).

Let `F` have `κ`-compact values. Every map `c ⟶ F` from a `κ`-compact object factors at each `s`
through the identity of `F s`, so it factors through a `κ`-compact `c' ⟶ F` which is an equivalence
at every `s` (`SSet.slice.exists_isCardinalCompact_forall`). Hence `F` is `κ`-compact.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.3.5.15 and 5.4.4.3.
-/

public section

universe w

open CategoryTheory MonoidalClosed Limits Simplicial

namespace SSet

variable {κ : Cardinal.{w}} {S D : SSet.{w + 1}} [Quasicategory S] [Quasicategory D]
  [HasColimitsOfSize.{w, w + 1} D] [IsCardinalAccessible D κ]

private lemma isCardinalAccessible_ihom_aux (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    (hS : HasCardinalLT S.N κ) : IsCardinalAccessible ((ihom S).obj D) κ ∧
      ∀ F, IsCardinalCompact F κ → ∀ s : S _⦋0⦌, IsCardinalCompact ((evalAt s D).app _ F) κ := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  have := small_of_hasCardinalLT.{w, w + 1} hS
  have hsm : Small.{w} (Σ n : ℕ, S.op _⦋n⦌) := inferInstanceAs (Small.{w} (Σ n : ℕ, S _⦋n⦌))
  obtain ⟨h₁, h₂⟩ := isCardinalAccessible_ihom_op (D := D) hκ hκ' (A := S.op)
    ((hasCardinalLT_N_op_iff).2 hS)
  let i : S.op.op ≅ S := opFunctorCompOpFunctorIso.app S
  let j : (⟨(ihom S).obj D, inferInstance⟩ : QCat.{w + 1}) ⟶
      ⟨(ihom S.op.op).obj D, inferInstance⟩ :=
    ⟨(pre i.hom).app D⟩
  have hj₁ : (pre i.hom).app D ≫ (pre i.inv).app D = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← pre_map, i.inv_hom_id, pre_id, NatTrans.id_app]
  have hj₂ : (pre i.inv).app D ≫ (pre i.hom).app D = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← pre_map, i.hom_inv_id, pre_id, NatTrans.id_app]
  have : IsIso j := ⟨⟨(pre i.inv).app D⟩,
    ObjectProperty.hom_ext _ hj₁, ObjectProperty.hom_ext _ hj₂⟩
  have hj : QCat.IsCategoricalEquivalence j := .of_isIso j
  refine ⟨(hj.isCardinalAccessible_iff κ).2 h₁, fun F hF s ↦ ?_⟩
  have h := h₂ _ ((hj.isCardinalCompact_iff F κ).2 hF) (i.inv.app _ s)
  rwa [← NatTrans.comp_app_apply, pre_app_comp_evalAt, ← NatTrans.comp_app_apply, i.inv_hom_id,
    NatTrans.id_app, types_id_apply] at h

/-- **Functors from a `κ`-small quasicategory are `κ`-accessible.** -/
theorem isCardinalAccessible_ihom (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    (hS : HasCardinalLT S.N κ) : IsCardinalAccessible ((ihom S).obj D) κ :=
  (isCardinalAccessible_ihom_aux hκ hκ' hS).1

/-- **Compact functors are the pointwise compact ones.** Let `S` be a quasicategory with fewer than
`κ` simplices, for an uncountable regular cardinal `κ`, and `D` a `κ`-accessible quasicategory with
small colimits. A functor `S ⟶ D` is a `κ`-compact object of `Fun(S, D)` exactly when its values
are `κ`-compact. -/
theorem isCardinalCompact_ihom_iff (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    (hS : HasCardinalLT S.N κ) (F : ((ihom S).obj D) _⦋0⦌) :
    IsCardinalCompact F κ ↔ ∀ s : S _⦋0⦌, IsCardinalCompact ((evalAt s D).app _ F) κ := by
  obtain ⟨h₁, h₂⟩ := isCardinalAccessible_ihom_aux (D := D) hκ hκ' hS
  refine ⟨h₂ F, fun hF ↦ ?_⟩
  have : Fact κ.IsRegular := ⟨hκ⟩
  have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, w + 1} D κ
  obtain ⟨u, hu⟩ := slice.exists_isCardinalCompact (κ := κ) F
  have hS₀ : HasCardinalLT (S _⦋0⦌) κ := ((hasCardinalLT_N_iff hκ' _).1 hS).of_injective
    (Sigma.mk (β := fun m : ℕ ↦ S _⦋m⦌) 0) sigma_mk_injective
  obtain ⟨u', hu', -, h⟩ := slice.exists_isCardinalCompact_forall hκ hκ' hS₀ (fun s ↦ evalAt s D)
    (fun s F hF ↦ h₂ F hF s) F _ (fun _ ↦ rfl) (fun _ q ↦ IsTerminalVertex q) (fun s u _ ↦
      ⟨slice.idVertex _, (slice.isTerminalVertex_idVertex _).nonempty_edge _,
        slice.isTerminalVertex_idVertex _, by
          rw [slice.π_app_idVertex]
          exact hF s⟩)
    (fun s p hp a ha ↦ IsTerminalVertex.of_isColimit hp ha) u hu
  let e := slice.edge u' (stdSimplex.obj₀Equiv.symm 0)
  have he : e.IsEquivalence := by
    refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun s ↦ ?_
    have h' := (slice.isLimit_iff_isEquivalence_edge _ (stdSimplex.obj₀Equiv.symm 0)).1
      ((slice.isLimit_iff _).2 (h s))
    exact (Edge.isEquivalence_iff_of_edge_eq (slice.edge_map_app _ _ _ _ _)).1 h'
  simpa using he.isCardinalCompact_iff.1 hu'

end SSet

end
