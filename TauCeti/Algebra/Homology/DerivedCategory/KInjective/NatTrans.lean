/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.KInjective

/-!
# Natural transformations determined by K-injective complexes

Let `C` be an abelian category in which every cochain complex has a K-injective replacement. Every
object of the derived category is then isomorphic to the image of a K-injective complex. Hence two
natural transformations from a functor `A` on the homotopy category to a functor `Qh ⋙ R` which
factors through the derived category agree as soon as they agree on K-injective complexes
(`TauCeti.natTrans_ext_of_isKInjective`), although `A` itself need not factor through the derived
category. This is used to compare maps into right derived functors, which are computed by
K-injective complexes.
-/

public section

open CategoryTheory DerivedCategory

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  [HasKInjectiveResolutions C] {E : Type*} [Category* E]

/-- Two natural transformations from a functor on the homotopy category to a functor factoring
through the derived category are equal if they agree on K-injective complexes. -/
theorem natTrans_ext_of_isKInjective {A : HomotopyCategory C (.up ℤ) ⥤ E}
    {R : DerivedCategory C ⥤ E} {τ τ' : A ⟶ Qh ⋙ R}
    (h : ∀ I : HomotopyCategory C (.up ℤ), CochainComplex.IsKInjective I.as →
      τ.app I = τ'.app I) : τ = τ' := by
  ext K
  let i := (kInjectiveReplacementAdjunction C).unit.app K
  have : IsIso ((Qh ⋙ R).map i) := inferInstanceAs (IsIso (R.map (Qh.map i)))
  rw [← cancel_mono ((Qh ⋙ R).map i), ← τ.naturality, ← τ'.naturality]
  exact congrArg (A.map i ≫ ·) (h ((kInjectiveReplacement C).obj (Qh.obj K)) inferInstance)

end TauCeti
