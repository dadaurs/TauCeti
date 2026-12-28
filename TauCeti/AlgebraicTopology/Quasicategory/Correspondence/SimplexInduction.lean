/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.CellAttachment
import TauCeti.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Induction on simplicial sets by cellular colimits

A property stable under coproducts, pushouts along monomorphisms and
sequential unions can be tested on the standard simplices. We first
use finite cell induction for the boundaries, then attach all cells
of a given dimension at once in the skeletal filtration.
-/

public section

universe u

open CategoryTheory Limits Simplicial

namespace SSet

open relativeCellComplexOfMono in
/-- Deduce a property of all simplicial sets from the standard simplices
and the three colimit operations in the skeletal presentation. -/
theorem induction_of_cellular_colimits {P : SSet.{u} → Prop}
    (simplex : ∀ n : ℕ, P Δ[n])
    (sum : ∀ {ι : Type u} {X : ι → SSet.{u}} {B : SSet.{u}} {j : ∀ i, X i ⟶ B},
      IsColimit (Cofan.mk B j) → (∀ i, P (X i)) → P B)
    (attach : ∀ {A B D X : SSet.{u}} {f : A ⟶ B} {g : A ⟶ D} {h : B ⟶ X} {i : D ⟶ X}
      [Mono f], IsPushout f g h i → P A → P B → P D → P X)
    (union : ∀ {F : ℕ ⥤ SSet.{u}} [∀ n, Mono (F.map (homOfLE (Nat.le_add_right n 1)))]
      {c : Cocone F}, IsColimit c → (∀ n, P (F.obj n)) → P c.pt)
    (X : SSet.{u}) : P X := by
  have empty {B : SSet.{u}} (h : IsInitial B) : P B :=
    sum (ι := PEmpty.{u + 1}) (X := fun _ ↦ B) (j := fun _ ↦ 𝟙 B)
      (Cofan.IsColimit.mk _ (fun s ↦ h.to s.pt) (fun _ j ↦ j.elim) (fun _ _ _ ↦ h.hom_ext _ _))
      (fun j ↦ j.elim)
  have finite (K : SSet.{u}) [K.Finite] : P K :=
    induction_of_finite (fun _ h ↦ empty (isInitialOfNotNonempty h))
      (fun h h₁ h₂ ↦ attach h.flip h₁ (simplex _) h₂) K
  let i := (⊥ : X.Subcomplex).ι
  have hm (n : ℕ) : Mono ((relativeCellComplex X).F.map (homOfLE (Nat.le_add_right n 1))) :=
    inferInstanceAs (Mono (r i n))
  apply union (relativeCellComplex X).isColimit
  intro n
  change P (skeletonOfMono i n : SSet)
  induction n with
  | zero =>
    rw [show skeletonOfMono i 0 = ⊥ from
      (skeletonOfMono_bot_eq_skeleton X 0).trans (skeleton_zero X)]
    exact empty Subcomplex.isInitialBot
  | succ n ih =>
    have hl : Mono (l i n) := (isPullback i n).mono_snd_of_mono
    refine attach (isPushout i n).flip ?_ ?_ ih
    · exact sum (coproductIsCoproduct _) (fun _ ↦ finite (∂Δ[n] : SSet))
    · exact sum (coproductIsCoproduct _) (fun _ ↦ simplex n)

end SSet
