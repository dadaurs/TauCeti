/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Presentable.Finite

import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Abelian.Projective.Basic
import Mathlib.CategoryTheory.Abelian.Subobject
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import TauCeti.CategoryTheory.Limits.Preserves.FilteredCoproducts
import TauCeti.CategoryTheory.Presentable.Preadditive

/-!
# Homomorphisms out of a compact projective object preserve large colimits

Let `P` be a projective object of a Grothendieck abelian category `C`, relative to a universe `w`,
and assume that `P` is finitely presentable, that is, that `Hom(P, -)` preserves the filtered
colimits indexed by `w`-small categories. We show that the functor `Hom(P, -)` to abelian groups
preserves every colimit that exists in `C`, without any restriction on the size of the index
category (`CategoryTheory.preservesColimitsOfSize_preadditiveCoyoneda_of_projective`). In
particular `P` is finitely presentable relative to every universe that is at most the
universe of morphisms (`CategoryTheory.isFinitelyPresentable_of_projective`).

After replacing the groups of morphisms by isomorphic groups in the universe `w`, the functor
`Hom(P, -)` preserves all `w`-small colimits, so it has a right adjoint by the special adjoint
functor theorem. Hence it preserves all colimits, and so does the inclusion of the abelian groups in
the universe `w` into those in a larger universe.
-/

public section

universe w w₁ w₂ v u

namespace CategoryTheory

open Limits Opposite

/-- The case of a category with morphisms in the universe `w`. -/
private lemma isLeftAdjoint_preadditiveCoyoneda {C : Type u} [Category.{w} C] [Abelian C]
    [IsGrothendieckAbelian.{w} C] (P : C) [Projective P] [IsFinitelyPresentable.{w} P] :
    (preadditiveCoyoneda.obj (op P)).IsLeftAdjoint := by
  have h₁ : PreservesFilteredColimitsOfSize.{w, w} (preadditiveCoyoneda.obj (op P)) :=
    isFinitelyPresentable_iff_preservesFilteredColimitsOfSize_preadditiveCoyoneda.{w, w}.1
      inferInstance
  have h₂ : PreservesFiniteColimits (preadditiveCoyoneda.obj (op P)) :=
    have : PreservesFiniteColimits (forget₂ (ModuleCat.{w} (End P)ᵐᵒᵖ) AddCommGrpCat.{w}) :=
      ⟨fun _ _ _ ↦ ModuleCat.forget₂PreservesColimitsOfShape _ _⟩
    comp_preservesFiniteColimits (preadditiveCoyonedaObj P)
      (forget₂ (ModuleCat.{w} (End P)ᵐᵒᵖ) AddCommGrpCat.{w})
  have (J : Type w) : PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (op P)) :=
    preservesColimitsOfShape_discrete_of_finset _
  have : PreservesColimitsOfSize.{w, w} (preadditiveCoyoneda.obj (op P)) :=
    preservesColimits_of_preservesCoequalizers_and_coproducts _
  exact isLeftAdjoint_of_preservesColimits_of_isSeparating.{w}
    (isSeparator_separator C) _

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C] (P : C)
  [Projective P] [IsFinitelyPresentable.{w} P]

/-- **Homomorphisms out of a compact projective object preserve all colimits.** Let `P` be a
projective and finitely presentable object of a Grothendieck abelian category. Then `Hom(P, -)`,
with values in abelian groups, preserves the colimits of every size that exist. -/
theorem preservesColimitsOfSize_preadditiveCoyoneda_of_projective :
    PreservesColimitsOfSize.{w₁, w₂} (preadditiveCoyoneda.obj (op P)) := by
  let e := ShrinkHoms.equivalence.{w} C
  have : Projective (e.functor.obj P) := e.map_projective_iff P |>.2 inferInstance
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts e.functor
  have : e.functor.Additive := Functor.additive_of_preservesBinaryBiproducts _
  have := isLeftAdjoint_preadditiveCoyoneda (e.functor.obj P)
  let H := preadditiveCoyoneda.obj (op (e.functor.obj P))
  have : PreservesColimitsOfSize.{w₁, w₂} H :=
    (Adjunction.ofIsLeftAdjoint H).leftAdjoint_preservesColimits
  let i : preadditiveCoyoneda.obj (op P) ⋙ AddCommGrpCat.uliftFunctor.{w, v} ≅
      e.functor ⋙ H ⋙ AddCommGrpCat.uliftFunctor.{v, w} :=
    NatIso.ofComponents (fun X ↦ AddEquiv.toAddCommGrpIso
      (AddEquiv.ulift.trans ((AddEquiv.ofBijective (e.functor.mapAddHom (X := P) (Y := X))
        (e.fullyFaithfulFunctor.map_bijective P X)).trans AddEquiv.ulift.symm)))
      fun f ↦ by
        ext x
        exact congrArg ULift.up (e.functor.map_comp x.down f)
  have : PreservesColimitsOfSize.{w₁, w₂}
      (preadditiveCoyoneda.obj (op P) ⋙ AddCommGrpCat.uliftFunctor.{w, v}) :=
    preservesColimits_of_natIso i.symm
  exact preservesColimits_of_reflects_of_preserves _ AddCommGrpCat.uliftFunctor.{w, v}

/-- A projective object of a Grothendieck abelian category that is finitely presentable relative to
the universe of the category is finitely presentable relative to every universe that is at most the
universe of morphisms. -/
theorem isFinitelyPresentable_of_projective [UnivLE.{w₁, v}] : IsFinitelyPresentable.{w₁} P := by
  have := preservesColimitsOfSize_preadditiveCoyoneda_of_projective.{w, w₁, w₁} P
  exact isFinitelyPresentable_iff_preservesFilteredColimitsOfSize_preadditiveCoyoneda.{w₁, v}.2
    ⟨inferInstance⟩

end CategoryTheory
