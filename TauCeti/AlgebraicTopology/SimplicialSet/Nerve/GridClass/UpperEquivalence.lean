/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.GridClass.UpperExt
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.GridClass.UpperGluing
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Precomposition

/-!
# Upper triangular diagrams model the restricted diagonal

The rectangle map is an isomorphism of simplicial sets. Under this isomorphism,
the abstract comparison by strict Segal descent is the concrete map evaluating the
diagram on the diagonal. The categorical equivalence of Liu and Zheng therefore
allows one to replace square grids by triangular diagrams in the gluing theorem.
-/

open CategoryTheory MonoidalClosed SSet

universe u v

namespace TauCeti.GridClass

variable {C : Type u} [Category.{v} C] (G : GridClass C)

/-- The upper triangular nerve is a concrete model of the restricted diagonal. -/
public instance : IsIso G.upperNerveToRestrictedDiagonal := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun n ↦ (isIso_iff_bijective _).2 ?_
  exact ⟨G.upperNerveToRestrictedDiagonal_app_injective n,
    G.upperNerveToRestrictedDiagonal_app_surjective n⟩

/-- The ordinary chain on the diagonal of a triangular diagram. -/
@[expose]
public def upperNerveToNerve : G.upperNerve ⟶ nerve C where
  app n := TypeCat.ofHom fun F ↦
    (show Monotone (fun i : Fin (n.unop.len + 1) ↦
      (⟨(i, i), le_rfl⟩ : Index n.unop.len)) from
      fun _ _ h ↦ ⟨h, h⟩).functor ⋙ F.val
  naturality _ _ _ := rfl

@[reassoc (attr := simp)]
public theorem toUpperNerve_comp_upperNerveToNerve :
    G.toUpperNerve ≫ G.upperNerveToNerve =
      G.squareNerveToNerve := by
  refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun F ↦ ?_)
  exact (squareNerveToNerve_app_apply F).symm

/-- Strict descent from square grids agrees with the concrete diagonal map. -/
@[reassoc (attr := simp)]
public theorem upperNerveToRestrictedDiagonal_comp_restrictedDiagonalToNerve :
    G.upperNerveToRestrictedDiagonal ≫ G.restrictedDiagonalToNerve =
      G.upperNerveToNerve := by
  rw [← IsIso.eq_inv_comp]
  symm
  apply restrictedDiagonalToNerve_unique
  rw [← toUpperNerve_comp_upperNerveToRestrictedDiagonal,
    Category.assoc, IsIso.hom_inv_id_assoc, toUpperNerve_comp_upperNerveToNerve]

variable (Q : SSet.{max u v}) [Q.Quasicategory]

/-- Restricting square grids to the upper triangle is a categorical equivalence. -/
public theorem toUpperNerve_isEquivalence_hoFunctor :
    (hoFunctor.map ((pre G.toUpperNerve).app Q)).toFunctor.IsEquivalence := by
  have h := G.toRestrictedDiagonal_isEquivalence_hoFunctor Q
  rw [← toUpperNerve_comp_upperNerveToRestrictedDiagonal,
    pre_map, NatTrans.comp_app, Functor.map_comp, Cat.Hom.comp_toFunctor] at h
  let e := G.upperNerveToRestrictedDiagonal
  have := isEquivalence_hoFunctor_map_pre_of_isIso e Q
  exact Functor.isEquivalence_of_comp_left (hoFunctor.map ((pre e).app Q)).toFunctor _

/-- It suffices to prove categorical equivalence for the diagonal map of triangular
diagrams, with the same target quasicategory. -/
public theorem squareNerveToNerve_isEquivalence_hoFunctor_iff_upper :
    (hoFunctor.map ((pre G.squareNerveToNerve).app Q)).toFunctor.IsEquivalence ↔
      (hoFunctor.map
        ((pre G.upperNerveToNerve).app Q)).toFunctor.IsEquivalence := by
  rw [← toUpperNerve_comp_upperNerveToNerve]
  exact isEquivalence_hoFunctor_map_pre_comp_iff _ _ _
    (G.toUpperNerve_isEquivalence_hoFunctor Q)

end TauCeti.GridClass
