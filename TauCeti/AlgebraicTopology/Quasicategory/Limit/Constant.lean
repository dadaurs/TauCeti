/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge

/-!
# Limits of constant diagrams

The map from a weakly contractible simplicial set `K` to the point is final
(`SSet.isFinal_of_isWeaklyContractible`). Hence the constant cone at a vertex `x` of a
quasicategory is a limit cone over the constant diagram `K ⟶ C` at `x`
(`SSet.slice.isLimit_const_of_isWeaklyContractible`).

## References

* J. Lurie, *Higher Topos Theory*, Corollary 4.4.4.10.
-/

public section

universe u

open CategoryTheory Limits Simplicial Opposite

namespace SSet

variable {C K : SSet.{u}}

/-- The projection from a coslice of a terminal simplicial set is an isomorphism. -/
private lemma isIso_coslice_π {T : SSet.{u}} (hT : IsTerminal T) (p : K ⟶ T) :
    IsIso (coslice.π p) := by
  let s : T ⟶ coslice p := coslice.homEquiv.symm ⟨hT.from _, hT.hom_ext _ _⟩
  exact ⟨s, coslice.hom_ext (hT.hom_ext _ _), hT.hom_ext _ _⟩

/-- A map from a weakly contractible simplicial set to a terminal one is final. -/
lemma isFinal_of_isWeaklyContractible [IsWeaklyContractible K] {T : SSet.{u}} (hT : IsTerminal T)
    (f : K ⟶ T) : IsFinal f := by
  refine (isFinal_iff f).2 fun y ↦ ?_
  have := isIso_coslice_π hT (const y : Δ[0] ⟶ T)
  have h : IsIso (comma.π f y) := (comma.isPullback f y).isIso_fst_of_isIso
  exact .of_iso (asIso (comma.π f y)).symm

namespace slice

/-- The constant cone at a vertex of a quasicategory is a limit cone over the constant diagram
with weakly contractible shape. -/
theorem isLimit_const_of_isWeaklyContractible [Quasicategory C] [IsWeaklyContractible K]
    (x : C _⦋0⦌) (c : (slice (const x : K ⟶ C)) _⦋0⦌) (hc : (objEquiv c).val = const x) :
    IsLimit (const x) c := by
  let f : K ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from K
  let d : (slice (const x : Δ[0] ⟶ C)) _⦋0⦌ := objEquiv.symm ⟨const x, rfl⟩
  have hd : (objEquiv d).val = const x := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hlim : IsLimit (const x) d := by
    refine (isLimit_iff_isEquivalence_edge d (stdSimplex.obj₀Equiv.symm 0)).2 ?_
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).2 (Edge.isEquivalence_id x)
    rw [edge_edge, hd, comp_const, comp_const]
    exact yonedaEquiv_const_one x
  have : IsWeaklyContractible K.op := (isWeaklyContractible_op_iff K).2 inferInstance
  have hf : IsFinal (opFunctor.map f) :=
    isFinal_of_isWeaklyContractible
      (stdSimplex.isTerminalObj₀.ofIso (stdSimplex.opIso ⦋0⦌).symm) _
  have h := (isLimit_map_iff_of_isFinal_op hf (r := const x) (by simp) d).2 hlim
  refine h.of_val_eq ?_
  rw [hc, objEquiv_map_app_coe, hd, Category.comp_id, comp_const]

end slice

end SSet
