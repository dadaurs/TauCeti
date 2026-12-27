/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.ExactDiagram
import TauCeti.AlgebraicTopology.Quasicategory.Limit.FiniteOver
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.DeformationRetract
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Finite

/-!
# Extending diagrams to the lattice of upper sets

Let `C` be a quasicategory with pullbacks and let `S` be a finite partially ordered set with a
greatest element. Diagrams on `S` have limits in `C`, and every diagram on `S` extends to an exact
diagram on the lattice of nonempty upper sets of `S`.

## Main declarations

* `CategoryTheory.nerve.exists_isLimit_of_orderTop`: finite limits over a base from pullbacks.
* `CategoryTheory.nerve.exists_isExact_extension`: extension to an exact diagram.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 5.
-/

@[expose] public section

universe u

open CategoryTheory SSet Simplicial Opposite MorphismProperty MonoidalCategory MonoidalClosed
  CategoryTheory.Cartesianization

namespace CategoryTheory.nerve

/-- The inclusion of the greatest element is right anodyne. -/
lemma rightAnodyneExtensions_const_top (P : Type u) [PartialOrder P] [OrderTop P] :
    rightAnodyneExtensions (const (vert (⊤ : P)) : Δ[0] ⟶ nerve P) := by
  have hle (x : (nerve P) _⦋0⦌) : nerveEquiv (NatTrans.app (𝟙 (nerve P)) _ x) ≤ nerveEquiv
      ((stdSimplex.isTerminalObj₀.from (nerve P) ≫ const (vert (⊤ : P))).app _ x) :=
    show _ ≤ ⊤ from le_top
  exact rightAnodyneExtensions_of_homotopy (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (homotopyOfLE _ _ hle) ((congrArg (_ ≫ ·) (homotopyOfLE_h _ _ hle)).trans
      (whiskerRight_comp_cylinderOfLE _ _ hle _ (hom_ext_of_preorder fun _ ↦ rfl)))

variable {C : SSet.{u}} [Quasicategory C]

/-- In a quasicategory with pullbacks, a diagram on a finite partially ordered set with a greatest
element has a limit. -/
theorem exists_isLimit_of_orderTop
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ σ, square.cospan σ = q ∧ IsPullbackSquare σ)
    {P : Type u} [PartialOrder P] [OrderTop P] [Finite P] (p : nerve P ⟶ C) :
    ∃ c, slice.IsLimit p c := by
  let r : join (nerve P) Δ[0] ⟶ nerve P := joinDesc (𝟙 _) (const (vert ⊤)) fun _ _ ↦ by
    rw [const_app_zero_apply]
    exact le_top
  have hr : join.inl _ _ ≫ r ≫ p = p := by rw [inl_joinDesc_assoc, Category.id_comp]
  have hj := join.leftAnodyneExtensions_inl_of_anodyneExtensions
    (rightAnodyneExtensions_le_anodyneExtensions _ (rightAnodyneExtensions_const_top P)) Δ[0]
  obtain ⟨d, hd, -⟩ := (isGeometricSetup_univ_iff.2 hC).exists_isLimit_of_finite_over
    (slice.homEquiv.symm ⟨r ≫ p, rfl⟩) (stdSimplex.obj₀Equiv.symm 0) fun _ ↦ Set.mem_univ _
  have hrlp := slice.rlp_map_of_leftAnodyneExtensions
    (slice.homEquiv (slice.homEquiv.symm ⟨r ≫ p, rfl⟩)).val hj
  have h := (slice.isLimit_iff _).2 ((isTerminalVertex_iff_of_rlp_monomorphisms hrlp d).2
    ((slice.isLimit_iff _).1 hd))
  have e : join.inl _ _ ≫ (slice.homEquiv (slice.homEquiv.symm ⟨r ≫ p, rfl⟩)).val = p := by
    rw [Equiv.apply_symm_apply, hr]
  exact e ▸ ⟨_, h⟩

/-- **Exact extensions.** In a quasicategory with pullbacks, every diagram on a finite partially
ordered set with a greatest element extends to an exact diagram on the lattice of its nonempty
upper sets. -/
theorem exists_isExact_extension
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ σ, square.cospan σ = q ∧ IsPullbackSquare σ)
    {S : Type} [PartialOrder S] [OrderTop S] [Finite S] (f : nerve (ULift.{u} S) ⟶ C) :
    ∃ F : nerve (ULift.{u} (Shape S)) ⟶ C, IsExact F ∧
      nerveMap (show Monotone fun x : ULift.{u} S ↦
        (⟨Shape.principal S x.down⟩ : ULift.{u} (Shape S)) from
          fun _ _ h ↦ (Shape.principal S).monotone h).functor ≫ F = f := by
  let ρ : principals.{u} S → ULift.{u} S := fun x ↦ ⟨x.property.choose⟩
  have hρ (x : principals.{u} S) : (⟨Shape.principal S (ρ x).down⟩ : ULift.{u} (Shape S)) = x :=
    x.property.choose_spec
  have hρ' (x : S) : ρ ⟨⟨Shape.principal S x⟩, x, rfl⟩ = ⟨x⟩ := congrArg ULift.up
    ((Shape.principal S).injective (congrArg ULift.down (hρ ⟨⟨Shape.principal S x⟩, x, rfl⟩)))
  have hmono : Monotone ρ := fun x y h ↦ (Shape.principal S).le_iff_le.1
    (show (⟨Shape.principal S (ρ x).down⟩ : ULift.{u} (Shape S)) ≤ ⟨Shape.principal S (ρ y).down⟩ by
      rw [hρ, hρ]; exact h)
  let f' : nerve (principals.{u} S) ⟶ C := nerveMap hmono.functor ≫ f
  obtain ⟨-, h⟩ := kanComplex_and_isWeaklyContractible_extensionsOf f' fun U _ ↦ by
    let : OrderTop (principals.{u} S ∩ Set.Ici U : Set _) :=
      { top := ⟨⟨Shape.principal S ⊤⟩, ⟨⊤, rfl⟩, Shape.le_principal_iff.2 (Shape.top_mem _)⟩
        le_top := fun x ↦ Shape.le_principal_iff.2 (Shape.top_mem x.val.down) }
    exact exists_isLimit_of_orderTop hC _
  obtain ⟨y⟩ := h.nonempty
  have hy := (range_le_extensionsOf_iff (extensionsOf f').ι f').1 (by simp)
  refine ⟨ihomObj₀Equiv _ C y.val,
    (isExact_iff_forall_isExtendedAt _).2 fun U ↦ hy.2 y U, ?_⟩
  have h₁ : incl (principals.{u} S) ≫ ihomObj₀Equiv _ C y.val = f' := by
    refine (ihomObj₀Equiv _ C).symm.injective ?_
    rw [← pre_app_app_ihomObj₀Equiv_symm, Equiv.symm_apply_apply]
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hy.1 (op ⦋0⦌)) y
    rw [const_app_zero_apply] at h
    exact h
  let ι : ULift.{u} S → principals.{u} S := fun x ↦ ⟨⟨Shape.principal S x.down⟩, x.down, rfl⟩
  have hι : Monotone ι := fun _ _ h ↦ (Shape.principal S).monotone h
  have h₂ : nerveMap hι.functor ≫ nerveMap hmono.functor = 𝟙 _ :=
    hom_ext_of_preorder fun x ↦ hρ' (nerveEquiv x).down
  calc _ = nerveMap hι.functor ≫ incl _ ≫ ihomObj₀Equiv _ C y.val := rfl
    _ = f := by rw [h₁, reassoc_of% h₂]

end CategoryTheory.nerve
