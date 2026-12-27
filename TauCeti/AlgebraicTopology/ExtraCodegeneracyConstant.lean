/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.SingleHomology
public import TauCeti.AlgebraicTopology.ExtraCodegeneracy

/-!
# Alternating cochains of constant cosimplicial diagrams

An isomorphism from a constant cosimplicial object supplies a contraction of the
alternating cochains. In particular, their positive cohomology vanishes. The extra
codegeneracy itself is available before passing to an additive category.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicTopology HomologicalComplex
open scoped Simplicial

namespace CategoryTheory.CosimplicialObject

variable {C : Type*} [Category* C]

namespace Augmented.ExtraCodegeneracy

/-- The canonical splitting of the constant augmented cosimplicial object. -/
@[expose] def const (A : C) : ExtraCodegeneracy (Augmented.const.obj A) where
  s' := 𝟙 A
  s _ := 𝟙 A
  ε_comp_s' := Category.id_comp _
  δ₁_comp_s₀ := rfl
  δ₀_comp_s _ := Category.id_comp _
  δ_comp_s _ _ := rfl
  σ_comp_s _ _ := rfl

variable [Preadditive C] [HasZeroObject C] [CategoryWithHomology C]

/-- Extra codegeneracies kill higher cohomology. -/
theorem exactAt_succ {X : CosimplicialObject.Augmented C}
    (ed : ExtraCodegeneracy X) (n : ℕ) :
    ((alternatingCofaceMapComplex C).obj X.right).ExactAt (n + 1) :=
  (quasiIsoAt_iff_exactAt ed.homotopyEquiv.hom (n + 1)
    (CochainComplex.exactAt_succ_single_obj _ _)).mp inferInstance

end Augmented.ExtraCodegeneracy

variable [Preadditive C] [HasZeroObject C] {A : C} {X : CosimplicialObject C}

/-- A trivialization of a cosimplicial object gives a homotopy equivalence of the
alternating cochain complex with a complex concentrated in degree zero. -/
@[expose] def homotopyEquivOfConstIso (e : (const C).obj A ≅ X) :
    HomotopyEquiv ((CochainComplex.single₀ C).obj A) ((alternatingCofaceMapComplex C).obj X) :=
  (Augmented.ExtraCodegeneracy.const A).homotopyEquiv.trans
    (HomotopyEquiv.ofIso ((alternatingCofaceMapComplex C).mapIso e))

/-- The forward map in degree zero is the degree-zero component of the given
cosimplicial isomorphism. -/
theorem homotopyEquivOfConstIso_hom_f_zero (e : (const C).obj A ≅ X) :
    (homotopyEquivOfConstIso e).hom.f 0 = e.hom.app ⦋0⦌ := by
  rw [homotopyEquivOfConstIso, HomotopyEquiv.trans_hom,
    Augmented.ExtraCodegeneracy.homotopyEquiv_hom]
  erw [HomologicalComplex.comp_f, AlternatingCofaceMapComplex.ε_app_f_zero]
  exact Category.id_comp (e.hom.app ⦋0⦌)

/-- The positive degrees of a cosimplicial object isomorphic to a constant diagram
are exact. -/
theorem exactAt_succ_of_constIso [CategoryWithHomology C] (e : (const C).obj A ≅ X) (n : ℕ) :
    ((alternatingCofaceMapComplex C).obj X).ExactAt (n + 1) :=
  (quasiIsoAt_iff_exactAt (homotopyEquivOfConstIso e).hom (n + 1)
    (CochainComplex.exactAt_succ_single_obj _ _)).mp inferInstance

end CategoryTheory.CosimplicialObject
