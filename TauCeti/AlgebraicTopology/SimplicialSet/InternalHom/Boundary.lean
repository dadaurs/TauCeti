/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic

/-!
# Families of pairs of vertices, and homotopies with prescribed ends

A map from `Z` to `Fun(∂Δ[1], Y)` is a pair of maps from `Z` to `Y`. It follows that, along an
inner fibration `p : W ⟶ S` and an inner anodyne inclusion `K ⟶ X`, a homotopy between maps from
`X` to `W` over a given homotopy in `S` can be prescribed on `K`.

## Main results

* `SSet.ihom_boundary_one_hom_ext`, `SSet.exists_ihom_boundary_one`: the maps to `Fun(∂Δ[1], Y)`.
* `SSet.exists_lift_homotopy_of_innerAnodyneExtensions`: the extension of homotopies.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

universe u

namespace SSet

variable {X Y : SSet.{u}}

/-- The faces of a map out of `∂Δ[1]` are its values at the vertices. -/
private lemma yonedaEquiv_ι_comp {Z : SSet.{u}} (g : (∂Δ[1] : SSet.{u}) ⟶ Z) (j : Fin 2) :
    yonedaEquiv (boundary.ι (n := 0) j ≫ g) = g.app _ (boundary.vertex 0 (j.succAbove 0)) := by
  rw [yonedaEquiv_comp, ← boundary.map_const_yonedaEquiv_ι]
  congr 1
  have : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by ext i; fin_cases i; rfl
  rw [this, op_id]
  exact (congrArg (fun k : (∂Δ[1] : SSet.{u}) _⦋0⦌ ⟶ _ ↦ (ConcreteCategory.hom k) _)
    ((∂Δ[1] : SSet.{u}).map_id _)).symm

/-- Maps to `Fun(∂Δ[1], Y)` agree when they agree after evaluation at both vertices. -/
lemma ihom_boundary_one_hom_ext {Z : SSet.{u}}
    {a b : Z ⟶ (ihom (∂Δ[1] : SSet.{u})).obj Y}
    (h : ∀ i, a ≫ evalAt (boundary.vertex 0 i) Y = b ≫ evalAt (boundary.vertex 0 i) Y) :
    a = b := by
  apply (ihomSwapEquiv _ _ _).injective
  refine boundary.hom_ext fun j ↦ yonedaEquiv.injective ?_
  rw [yonedaEquiv_ι_comp, yonedaEquiv_ι_comp]
  apply (ihomObj₀Equiv _ _).injective
  rw [ihomObj₀Equiv_ihomSwapEquiv_app, ihomObj₀Equiv_ihomSwapEquiv_app, h]

/-- Two maps `a` and `b` to `Y` are the evaluations at the vertices of a map to `Fun(∂Δ[1], Y)`. -/
lemma exists_ihom_boundary_one {Z : SSet.{u}} (a b : Z ⟶ Y) :
    ∃ e : Z ⟶ (ihom (∂Δ[1] : SSet.{u})).obj Y,
      e ≫ evalAt (boundary.vertex 0 0) Y = a ∧ e ≫ evalAt (boundary.vertex 0 1) Y = b := by
  refine ⟨(ihomSwapEquiv _ _ _).symm
    (boundary.descOne ((ihomObj₀Equiv _ Y).symm a) ((ihomObj₀Equiv _ Y).symm b)), ?_, ?_⟩
  · have h := yonedaEquiv_ι_comp (boundary.descOne ((ihomObj₀Equiv _ Y).symm a)
      ((ihomObj₀Equiv _ Y).symm b)) 1
    rw [boundary.ι_one_comp_descOne, Equiv.apply_symm_apply] at h
    rw [← ihomObj₀Equiv_ihomSwapEquiv_app, Equiv.apply_symm_apply]
    exact ((Equiv.symm_apply_eq _).1 h).symm
  · have h := yonedaEquiv_ι_comp (boundary.descOne ((ihomObj₀Equiv _ Y).symm a)
      ((ihomObj₀Equiv _ Y).symm b)) 0
    rw [boundary.ι_zero_comp_descOne, Equiv.apply_symm_apply] at h
    rw [← ihomObj₀Equiv_ihomSwapEquiv_app, Equiv.apply_symm_apply]
    exact ((Equiv.symm_apply_eq _).1 h).symm

/-- Maps out of `∂Δ[1] ⊗ Z` agree when they agree on both ends. -/
lemma boundary_one_tensor_hom_ext {Z : SSet.{u}} {f g : (∂Δ[1] : SSet.{u}) ⊗ Z ⟶ Y}
    (h : ∀ i, lift (const (boundary.vertex 0 i)) (𝟙 Z) ≫ f =
      lift (const (boundary.vertex 0 i)) (𝟙 Z) ≫ g) : f = g := by
  refine curry_injective (ihom_boundary_one_hom_ext fun i ↦ ?_)
  rw [curry_evalAt, curry_evalAt, h]

/-- **Homotopies with prescribed ends extend along inner anodyne inclusions.** Let `p : W ⟶ S` be an
inner fibration, `K` a subcomplex of `X` with inner anodyne inclusion, `a` and `b` maps from `X` to
`W`, and `h` a homotopy in `S` from `a ≫ p` to `b ≫ p`. A homotopy over `h` between the restrictions
of `a` and `b` to `K` extends to a homotopy from `a` to `b` over `h`. -/
theorem exists_lift_homotopy_of_innerAnodyneExtensions {W S : SSet.{u}} (p : W ⟶ S)
    [InnerFibration p] (K : X.Subcomplex) (hK : innerAnodyneExtensions K.ι) (a b : X ⟶ W)
    (h : X ⊗ Δ[1] ⟶ S) (H₀ : (K : SSet) ⊗ Δ[1] ⟶ W) (h₀ : ι₀ ≫ H₀ = K.ι ≫ a)
    (h₁ : ι₁ ≫ H₀ = K.ι ≫ b) (hp : H₀ ≫ p = K.ι ▷ _ ≫ h) (ha : ι₀ ≫ h = a ≫ p)
    (hb : ι₁ ≫ h = b ≫ p) :
    ∃ H : X ⊗ Δ[1] ⟶ W, K.ι ▷ _ ≫ H = H₀ ∧ ι₀ ≫ H = a ∧ ι₁ ≫ H = b ∧ H ≫ p = h := by
  obtain ⟨e, he₀, he₁⟩ := exists_ihom_boundary_one a b
  have hv (Z : SSet.{u}) (j : Fin 2) :
      lift (const (boundary.vertex 0 j)) (𝟙 Z) ≫ ∂Δ[1].ι ▷ Z =
        lift (const (stdSimplex.obj₀Equiv.symm j)) (𝟙 Z) := by
    rw [lift_whiskerRight, const_comp]
    congr 2
    exact boundary.vertex_val 0 j
  have hι₀ (Z : SSet.{u}) : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ (β_ _ _).hom =
      ι₀ := by
    rw [lift_braiding_hom, lift_const_zero_eq_comp_ι₀, Category.id_comp]
  have hι₁ (Z : SSet.{u}) : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Z) ≫ (β_ _ _).hom =
      ι₁ := by
    rw [lift_braiding_hom, lift_const_one_eq_comp_ι₁, Category.id_comp]
  have hε (j : Fin 2) : lift (const (boundary.vertex 0 j)) (𝟙 X) ≫ uncurry e = ![a, b] j := by
    rw [← curry_evalAt, curry_uncurry]
    fin_cases j
    exacts [he₀, he₁]
  have po := Subcomplex.unionProd.isPushout ∂Δ[1] K
  have w : ∂Δ[1].ι ▷ (K : SSet) ≫ (β_ _ _).hom ≫ H₀ = _ ◁ K.ι ≫ uncurry e := by
    refine boundary_one_tensor_hom_ext fun j ↦ ?_
    rw [reassoc_of% hv]
    have : lift (const (boundary.vertex 0 j)) (𝟙 (K : SSet)) ≫ _ ◁ K.ι =
        K.ι ≫ lift (const (boundary.vertex 0 j)) (𝟙 X) := by
      ext : 1 <;> simp
    rw [reassoc_of% this, hε]
    fin_cases j
    · exact (congrArg (· ≫ H₀) (hι₀ _)).trans h₀
    · exact (congrArg (· ≫ H₀) (hι₁ _)).trans h₁
  have sq : CommSq (po.desc _ _ w) (∂Δ[1].unionProd K).ι p ((β_ _ _).hom ≫ h) := ⟨by
    refine po.hom_ext ?_ ?_
    · rw [po.inl_desc_assoc, Category.assoc, hp, Subcomplex.unionProd.ι₁_ι_assoc,
        BraidedCategory.braiding_naturality_right_assoc]
    · rw [po.inr_desc_assoc, Subcomplex.unionProd.ι₂_ι_assoc]
      refine boundary_one_tensor_hom_ext fun j ↦ ?_
      rw [reassoc_of% hε, reassoc_of% hv]
      fin_cases j
      · exact ha.symm.trans (congrArg (· ≫ h) (hι₀ _)).symm
      · exact hb.symm.trans (congrArg (· ≫ h) (hι₁ _)).symm⟩
  have := innerAnodyneExtensions_unionProd_ι ∂Δ[1] K hK _ (mem_innerFibrations p)
  have h₂ : ∂Δ[1].ι ▷ X ≫ sq.lift = uncurry e := by
    rw [← Subcomplex.unionProd.ι₂_ι, Category.assoc, sq.fac_left, po.inr_desc]
  have h₃ (j : Fin 2) : lift (const (stdSimplex.obj₀Equiv.symm j)) (𝟙 X) ≫ sq.lift =
      ![a, b] j := by
    rw [← hv, Category.assoc, h₂, hε]
  refine ⟨(β_ _ _).hom ≫ sq.lift, ?_, ?_, ?_, ?_⟩
  · rw [BraidedCategory.braiding_naturality_left_assoc, ← Subcomplex.unionProd.ι₁_ι,
      Category.assoc, sq.fac_left, po.inl_desc, SymmetricCategory.symmetry_assoc]
  · rw [← hι₀, Category.assoc, SymmetricCategory.symmetry_assoc, h₃]
    rfl
  · rw [← hι₁, Category.assoc, SymmetricCategory.symmetry_assoc, h₃]
    rfl
  · rw [Category.assoc, sq.fac_right, SymmetricCategory.symmetry_assoc]

end SSet
