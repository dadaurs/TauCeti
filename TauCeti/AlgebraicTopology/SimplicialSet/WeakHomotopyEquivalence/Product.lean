/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence

/-!
# Products of weak homotopy equivalences

A product of homotopy equivalences of simplicial sets is a homotopy equivalence. Hence a product of
weak homotopy equivalences between Kan complexes is a weak homotopy equivalence
(`SSet.isWeakHomotopyEquivalence_piMap`), and whether a family of maps `X ⟶ B i` is jointly a weak
homotopy equivalence does not change under weak homotopy equivalences `B i ⟶ B' i` of Kan complexes
(`SSet.isWeakHomotopyEquivalence_piLift_comp_iff`).
-/

public section

universe v u

open CategoryTheory Limits MonoidalCategory Simplicial

namespace SSet

variable {ι : Type v} {A B : ι → SSet.{u}} [HasProduct A] [HasProduct B] {f : ∀ i, A i ⟶ B i}

/-- A product of homotopy equivalences is a weak homotopy equivalence. -/
lemma isWeakHomotopyEquivalence_piMap_of_homotopy_inverse
    (hf : ∀ i, ∃ g : B i ⟶ A i, Nonempty (Homotopy (f i ≫ g) (𝟙 _)) ∧
      Nonempty (Homotopy (g ≫ f i) (𝟙 _))) : IsWeakHomotopyEquivalence (Limits.Pi.map f) := by
  choose g h₁ h₂ using hf
  refine .of_homotopy _ (g := Limits.Pi.map g)
    (.mk' (Pi.lift fun i ↦ Pi.π _ i ▷ Δ[1] ≫ (h₁ i).some.h) ?_ ?_)
    (.mk' (Pi.lift fun i ↦ Pi.π _ i ▷ Δ[1] ≫ (h₂ i).some.h) ?_ ?_) <;>
  refine Pi.hom_ext _ _ fun i ↦ ?_
  · simp [ι₀_comp_assoc]
  · simp [ι₁_comp_assoc]
  · simp [ι₀_comp_assoc]
  · simp [ι₁_comp_assoc]

/-- A product of weak homotopy equivalences between Kan complexes is a weak homotopy
equivalence. -/
theorem isWeakHomotopyEquivalence_piMap [∀ i, KanComplex (A i)] [∀ i, KanComplex (B i)]
    (hf : ∀ i, IsWeakHomotopyEquivalence (f i)) : IsWeakHomotopyEquivalence (Limits.Pi.map f) :=
  isWeakHomotopyEquivalence_piMap_of_homotopy_inverse fun i ↦
    (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse (f i)).1 (hf i)

/-- A family of maps `X ⟶ A i` is jointly a weak homotopy equivalence if and only if its composite
with weak homotopy equivalences is, as soon as the product of these is a weak homotopy
equivalence. -/
lemma isWeakHomotopyEquivalence_piLift_comp_iff (hf : IsWeakHomotopyEquivalence (Limits.Pi.map f))
    {X : SSet.{u}} (g : ∀ i, X ⟶ A i) : IsWeakHomotopyEquivalence (Pi.lift fun i ↦ g i ≫ f i) ↔
      IsWeakHomotopyEquivalence (Pi.lift g) := by
  have h : (Pi.lift fun i ↦ g i ≫ f i) = Pi.lift g ≫ Limits.Pi.map f :=
    Pi.hom_ext _ _ fun i ↦ by simp
  rw [h]
  exact ⟨fun _ ↦ .of_postcomp _ (Limits.Pi.map f), fun _ ↦ inferInstance⟩

/-- A family of maps `X ⟶ A i` is jointly a weak homotopy equivalence if and only if its composite
with a weak homotopy equivalence `X' ⟶ X` is. -/
lemma isWeakHomotopyEquivalence_piLift_precomp_iff {X X' : SSet.{u}} (e : X' ⟶ X)
    [IsWeakHomotopyEquivalence e] (g : ∀ i, X ⟶ A i) :
    IsWeakHomotopyEquivalence (Pi.lift fun i ↦ e ≫ g i) ↔
      IsWeakHomotopyEquivalence (Pi.lift g) := by
  have h : (Pi.lift fun i ↦ e ≫ g i) = e ≫ Pi.lift g := Pi.hom_ext _ _ fun i ↦ by simp
  rw [h]
  exact ⟨fun _ ↦ .of_precomp e _, fun _ ↦ inferInstance⟩

end SSet
