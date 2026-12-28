/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Yoneda
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Criterion
import TauCeti.AlgebraicTopology.Quasicategory.Comma.LeftFibration
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.EquivalentFunctors
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.EquivalenceFibration
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.HomFunctorAdjunction
import TauCeti.CategoryTheory.Bicategory.Adjunction.Transport

/-!
# Adjunctions in two variables

Let `F : X × N ⟶ D` be a functor of small quasicategories such that `F(-, n) : X ⟶ D` has a right
adjoint for every `n`. We show that the right adjoints assemble to a functor `G : Nᵒᵖ × D ⟶ X` with
an equivalence `Map_D(F(x, n), d) ≃ Map_X(x, G(n, d))` which is natural in the three variables. The
functor `G` is obtained from the functor `(n, d) ↦ Map_D(F(-, n), d)` to presheaves of spaces on
`X`, whose values are representable, by the Yoneda lemma.

## Main results

* `SSet.exists_twoVariable_rightAdjoint`

## References

* J. Lurie, *Higher Topos Theory*, Section 5.2.6.
-/

public section

universe w

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed

namespace SSet

open HomotopyCategory

/-- The opposite of a functor of two variables. The opposite of a product is by definition the
product of the opposites. -/
private def op₂ {X N D : SSet.{w}} (F : X ⊗ N ⟶ D) : X.op ⊗ N.op ⟶ D.op := opFunctor.map F

/-- The functor `(x, n, d) ↦ Map_D(F(x, n), d)`. -/
noncomputable def homFrom {X N D : SSet.{w + 1}} [Quasicategory D] [Small.{w} (Σ n : ℕ, D _⦋n⦌)]
    (F : X ⊗ N ⟶ D) : X.op ⊗ N.op ⊗ D ⟶ smallSpaces.{w} :=
  (α_ X.op N.op D).inv ≫ op₂ F ▷ D ≫ homFunctor D

/-- The functor `F(-, n)`. -/
noncomputable abbrev fixSnd {X N D : SSet.{w}} (F : X ⊗ N ⟶ D) (n : N _⦋0⦌) : X ⟶ D :=
  lift (𝟙 X) (const n) ≫ F

/-- The functor `G(n, -)`, for a vertex `n` of `N` seen in `Nᵒᵖ`. -/
noncomputable abbrev fixFst {X N D : SSet.{w}} (G : N.op ⊗ D ⟶ X) (n : N _⦋0⦌) : D ⟶ X :=
  lift (const (opObjEquiv.symm n)) (𝟙 D) ≫ G

variable {X D : QCat.{w + 1}} {N : SSet.{w + 1}}
  [Small.{w} (Σ n : ℕ, X.obj _⦋n⦌)] [Small.{w} (Σ n : ℕ, D.obj _⦋n⦌)]

omit [Small.{w} (Σ n : ℕ, X.obj _⦋n⦌)] in
private lemma whiskerLeft_homFrom (F : X.obj ⊗ N ⟶ D.obj) (n : N _⦋0⦌) :
    X.obj.op ◁ lift (const (opObjEquiv.symm n)) (𝟙 D.obj) ≫ homFrom F =
      (opFunctor.map (fixSnd F n) ⊗ₘ 𝟙 D.obj) ≫ homFunctor D.obj := by
  rw [homFrom, ← Category.assoc, ← Category.assoc, Category.assoc (X.obj.op ◁ _)]
  congr 1

omit [Small.{w} (Σ n : ℕ, X.obj _⦋n⦌)] in
private lemma lift_const_homFrom (F : X.obj ⊗ N ⟶ D.obj) (n : N _⦋0⦌) (d : D.obj _⦋0⦌) :
    lift (𝟙 X.obj.op) (const (X := X.obj.op) (Y := N.op ⊗ D.obj) (opObjEquiv.symm n, d)) ≫
      homFrom F = lift (𝟙 X.obj.op) (const d) ≫
        (opFunctor.map (fixSnd F n) ⊗ₘ 𝟙 D.obj) ≫ homFunctor D.obj := by
  rw [← whiskerLeft_homFrom, ← Category.assoc]
  congr 1

/-- **Adjunctions in two variables.** Let `F : X × N ⟶ D` be a functor of small quasicategories
such that `F(-, n)` has a right adjoint for every `n`. Then there is a functor `G : Nᵒᵖ × D ⟶ X`
such that `Map_D(F(x, n), d)` and `Map_X(x, G(n, d))` are equivalent as functors of `x`, `n` and
`d`, and `G(n, -)` is right adjoint to `F(-, n)` for every `n`. -/
theorem exists_twoVariable_rightAdjoint (F : X.obj ⊗ N ⟶ D.obj)
    (h : ∀ n, ∃ R : D ⟶ X, Nonempty (Bicategory.Adjunction
      (ObjectProperty.homMk (fixSnd F n) : X ⟶ D) R)) :
    ∃ G : N.op ⊗ D.obj ⟶ X.obj,
      EquivalentFunctors (X.obj.op ◁ G ≫ homFunctor X.obj) (homFrom F) ∧
      ∀ n, Nonempty (Bicategory.Adjunction (ObjectProperty.homMk (fixSnd F n) : X ⟶ D)
        (ObjectProperty.homMk (fixFst G n) : D ⟶ X)) := by
  choose R adj using h
  obtain ⟨G, hG⟩ := exists_equivalentFunctors_comp (yonedaEmbedding.isWeakHomotopyEquivalence_map)
    (curry (homFrom F)) (by
      rintro ⟨n, d⟩
      obtain ⟨n, rfl⟩ := opObjEquiv.symm.surjective n
      refine ⟨(R n).hom.app _ d, ?_⟩
      rw [yonedaEmbedding.yonedaEmbedding_app]
      have h₁ : (curry (homFrom F)).app _ (opObjEquiv.symm n, d) = (ihomObj₀Equiv _ _).symm
          (lift (𝟙 X.obj.op) (const (opObjEquiv.symm n, d)) ≫ homFrom F) := by
        rw [Equiv.eq_symm_apply, ihomObj₀Equiv_app, uncurry_curry]
      rw [h₁]
      refine EquivalentFunctors.trans (.of_eq ?_) (((adj n).some.equivalentFunctors_homFunctor.symm
        |>.comp_left (lift (𝟙 X.obj.op) (const d))).trans
          (.of_eq (lift_const_homFrom F n d).symm))
      rw [lift_map_assoc, Category.comp_id, const_comp])
  rw [yonedaEmbedding.comp_eq_curry, equivalentFunctors_curry_iff] at hG
  refine ⟨G, hG, fun n ↦ ?_⟩
  have h₁ : EquivalentFunctors (R n).hom (fixFst G n) := by
    refine .of_comp_fullyFaithful (yonedaEmbedding.isWeakHomotopyEquivalence_map) ?_
    rw [yonedaEmbedding.comp_eq_curry, yonedaEmbedding.comp_eq_curry, equivalentFunctors_curry_iff]
    have h₂ := hG.comp_left (X.obj.op ◁ lift (const (opObjEquiv.symm n)) (𝟙 D.obj))
    rw [whiskerLeft_homFrom, ← whiskerLeft_comp_assoc] at h₂
    have h₃ := (adj n).some.equivalentFunctors_homFunctor
    rw [id_tensorHom] at h₃
    exact (h₂.trans h₃).symm
  obtain ⟨e, he⟩ := EquivalentFunctors.iff_exists_edge.1 h₁
  obtain ⟨i⟩ := QCat.nonempty_iso_of_isEquivalence
    (g := (ObjectProperty.homMk (fixFst G n) : D ⟶ X)) he
  exact ⟨(adj n).some.ofIsoRight i⟩

end SSet

end
