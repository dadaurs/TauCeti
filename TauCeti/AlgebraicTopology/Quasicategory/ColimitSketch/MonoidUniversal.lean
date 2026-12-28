/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidDiagram
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MultilinearUniversal
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Precomposition

/-!
# Extending a commutative monoid along a universal functor

Let `M` be a functor from finite pointed sets to quasicategories, let `X` be a quasicategory with
distinguished cocones, and let `w : M⟨1⟩ ⟶ X` be a functor for which the functors `M⟨n⟩ ⟶ X ^ n`
given by the inert projections are equivalences. So `X` is a commutative monoid up to coherent
homotopy. Let `m : X ⟶ A` be a functor which is universal among the functors to a class of
quasicategories that send the distinguished cocones to colimit cocones. If the operations of `X`
followed by `m` have this property in each variable, then they extend to multilinear functors on
`A`, and `M` satisfies the assumptions of `SSet.IsMultilinearMonoid.exists_commAlgebra`. This is the
construction of the convolution product.

## Main results

* `SSet.IsMultilinearMonoid.of_isRestrictionEquivalence`
* `SSet.ColimitSketch.isWeakHomotopyEquivalence_toMultilinearOver_fiberProjections`

## References

* J. Lurie, *Higher Algebra*, Proposition 4.8.1.10 and §2.2.6.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  TauCeti

namespace SSet

variable {ι : Type w'} {K : ι → SSet.{u}} {M : FinPointed.{u} ⥤ SSet.{u}} {X : ColimitSketch K}
  {A : SSet.{u}} (w : M.obj (.mk 1) ⟶ X.carrier) (m : X.carrier ⟶ A)

/-- The functors to `X` given by the inert projections at the elements of a fibre. -/
abbrev fiberLift {n k : FinPointed.{u}} (α : n ⟶ k) (l : Fin k.len) :
    M.obj n ⟶ piObj fun _ : FinPointed.Hom.Over α l ↦ X.carrier :=
  piObj.lift fun i ↦ M.map (FinPointed.ρ i.val) ≫ w

private lemma fiberProjections_comp {n k : FinPointed.{u}} (α : n ⟶ k) (l : Fin k.len) :
    fiberProjections (w ≫ m) α l = fun i ↦ (fiberLift w α l ≫ piObj.proj _ i) ≫ m :=
  funext fun i ↦ (Category.assoc (M.map (FinPointed.ρ i.val)) w m).symm

/-- **Extension of operations.** Let `m : X ⟶ A` be a universal functor. If the operations of `M`
are given by functors `X ^ S ⟶ X` whose composites with `m` are continuous in each variable, then
they are induced by functors `A ^ S ⟶ A` that preserve colimits in each variable. -/
theorem IsMultilinearMonoid.of_isRestrictionEquivalence [A.Quasicategory]
    (hm : ∀ (S : Type) [Finite S], ColimitSketch.IsRestrictionEquivalence (.pi fun _ : S ↦ X)
      (.pi fun _ ↦ .ofSSet K A) (piObj.map fun _ : S ↦ m) A)
    (hM : ∀ ⦃n k : FinPointed.{u}⦄ (β : n ⟶ k) (l : Fin k.len),
      ∃ F : (piObj fun _ : FinPointed.Hom.Over β l ↦ X.carrier) ⟶ X.carrier,
        (ColimitSketch.pi fun _ : FinPointed.Hom.Over β l ↦ X).IsContinuous (F ≫ m) ∧
        EquivalentFunctors (M.map β ≫ M.map (FinPointed.ρ l) ≫ w) (fiberLift w β l ≫ F)) :
    IsMultilinearMonoid K (w ≫ m) := by
  intro n k β l
  obtain ⟨F, hF, hF'⟩ := hM β l
  obtain ⟨g, hg, h⟩ := (hm (FinPointed.Hom.Over β l)).isMultilinearOver (fiberLift w β l) hF
  rw [fiberProjections_comp]
  have h₁ : M.map β ≫ M.map (FinPointed.ρ l) ≫ w ≫ m =
      (M.map β ≫ M.map (FinPointed.ρ l) ≫ w) ≫ m := by simp only [Category.assoc]
  exact ⟨g, hg, (EquivalentFunctors.of_eq h₁).trans ((hF'.comp_right m).trans
    ((EquivalentFunctors.of_eq (Category.assoc _ _ _)).trans h))⟩

/-- **Multilinear functors over a universal functor.** Let `m : X ⟶ A` be a universal functor.
Suppose that the functors `M⟨n⟩ ⟶ X ^ n` are equivalences, and that `X` has an initial object. Then
restriction along `M⟨n⟩ ⟶ A ^ S`, for the fibres `S` of maps out of `⟨n⟩`, is an equivalence from
the multilinear functors to the functors that are multilinear over the projections. -/
theorem ColimitSketch.isWeakHomotopyEquivalence_toMultilinearOver_fiberProjections
    [X.carrier.Quasicategory] {D : SSet.{u}} [D.Quasicategory]
    (hm : ∀ (S : Type) [Finite S], ColimitSketch.IsRestrictionEquivalence (.pi fun _ : S ↦ X)
      (.pi fun _ ↦ .ofSSet K A) (piObj.map fun _ : S ↦ m) D)
    {a : X.carrier _⦋0⦌} (ha : X.carrier.IsInitialVertex a) {n : FinPointed.{u}}
    [(M.obj n).Quasicategory]
    (hn : QCat.IsCategoricalEquivalence (X := ⟨M.obj n, inferInstance⟩)
      (Y := ⟨piObj fun _ : Fin n.len ↦ X.carrier, inferInstance⟩)
        (ObjectProperty.homMk (piObj.lift fun i ↦ M.map (FinPointed.ρ i) ≫ w)))
    {k : FinPointed.{u}} (α : n ⟶ k) (l : Fin k.len) :
    IsWeakHomotopyEquivalence (toMultilinearOver K D (fiberProjections (w ≫ m) α l)) := by
  rw [fiberProjections_comp]
  refine (hm (FinPointed.Hom.Over α l)).isWeakHomotopyEquivalence_toMultilinearOver
    (fiberLift w α l) fun x y ↦ ?_
  have h₀ : fiberLift w α l = piObj.lift (fun i ↦ M.map (FinPointed.ρ i) ≫ w) ≫
      piObj.reindex (Subtype.val : FinPointed.Hom.Over α l → _) fun _ ↦ X.carrier := rfl
  have h₁ : (pre (fiberLift w α l)).app D =
      (pre (piObj.reindex (Subtype.val : FinPointed.Hom.Over α l → _)
        fun _ ↦ X.carrier)).app D ≫
          (pre (piObj.lift fun i ↦ M.map (FinPointed.ρ i) ≫ w)).app D := by
    rw [h₀, pre_map]
    rfl
  rw [h₁, rightMappingSpace.map_comp]
  have h₂ := isWeakHomotopyEquivalence_map_pre_reindex (E := D) ha
    (fun i : Fin n.len ↦ α.toFun i.succ = l.succ) x y
  have h₃ := (hn.pre_app D).isWeakHomotopyEquivalence_rightMappingSpace_map
    (((pre (piObj.reindex Subtype.val fun _ ↦ X.carrier)).app D).app _ x)
    (((pre (piObj.reindex Subtype.val fun _ ↦ X.carrier)).app D).app _ y)
  exact @IsWeakHomotopyEquivalence.comp _ _ _ _ _ h₂ h₃

end SSet

end
