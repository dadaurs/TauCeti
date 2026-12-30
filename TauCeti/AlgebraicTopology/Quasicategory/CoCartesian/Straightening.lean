/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyColimit
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.EquivalentEdges
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Homotopy
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence

/-!
# Straightening functors over a base

Let `p : X ⟶ S` be a coCartesian fibration of quasicategories, `K` a simplicial set and
`l : F ⟶ A` a homotopy between maps `K ⟶ X` whose image in `S` is an equivalence. We replace `F` by
an equivalent map which strictly lies over `A ≫ p`.

## Main result

* `SSet.exists_strict_of_isEquivalence_map`
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace SSet

open HomotopyCategory

variable {X S K : SSet.{u}} {p : X ⟶ S} [CoCartesianFibration p] [S.Quasicategory]

/-- If the image in `S` of a homotopy `l : F ⟶ A` of maps to `X` is an equivalence, then `l` is the
composite of an equivalence `F ⟶ A'` and a homotopy `A' ⟶ A` which is constant over `S`. -/
theorem exists_strict_of_isEquivalence_map {F A : K ⟶ X} (l : Homotopy F A)
    (hl : ∀ x, ((l.component x).map p).IsEquivalence) :
    ∃ (A' : K ⟶ X) (h : Homotopy F A') (k : Homotopy A' A), A' ≫ p = A ≫ p ∧
      k.h ≫ p = fst _ _ ≫ A ≫ p ∧ (∀ x, (h.component x).IsEquivalence) ∧
      ∀ x, homMk (h.component x) ≫ homMk (k.component x) = homMk (l.component x) := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  let e := (ihomEdgeEquiv _ _).symm l
  have he : (e.map ((ihom K).map p)).IsEquivalence := by
    refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun x ↦ ?_
    have h := hl x
    rw [Homotopy.component_eq_ofEq_map_evalAt] at h
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 h
    rw [Edge.map_edge, Edge.map_edge, Edge.map_edge]
    refine (congrArg (p.app (Opposite.op ⦋1⦌)) (Edge.ofEq_edge _ _ _)).trans ?_
    rw [Edge.map_edge, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ihom_map_evalAt]
  obtain ⟨x', h, k, hh, hp, hk, ⟨s⟩⟩ := Edge.exists_compStruct_of_isEquivalence_map e he
  obtain ⟨A', rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective x'
  have hk' : (ihomEdgeEquiv _ _ k).h ≫ p = fst _ _ ≫ A ≫ p := by
    have h : ((ihom K).map p).app _ ((ihomObj₀Equiv K X).symm A) =
        (ihomObj₀Equiv K S).symm (A ≫ p) := by
      rw [Equiv.eq_symm_apply, ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply]
    obtain ⟨H, rfl⟩ := (ihomEdgeEquiv _ _).symm.surjective k
    rw [h, σ_zero_ihomObj₀Equiv_symm, ihom_map_app_ihomEdgeEquiv_symm_edge] at hk
    rw [Equiv.apply_symm_apply]
    exact curry_injective (yonedaEquiv.injective hk)
  refine ⟨A', ihomEdgeEquiv _ _ h, ihomEdgeEquiv _ _ k, ?_, hk', fun x ↦ ?_, fun x ↦ ?_⟩
  · have h := congr(ι₀ ≫ $hk')
    rwa [(ihomEdgeEquiv _ _ k).h₀_assoc, ι₀_fst_assoc] at h
  · rw [Homotopy.component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff, Equiv.symm_apply_apply]
    exact hh.map _
  · refine Homotopy.homMk_component_comp_homMk_component_eq _ _ l ?_ x
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact homMk_comp_homMk s

end SSet
