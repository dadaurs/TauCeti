/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Presentable.Finite
public import TauCeti.CategoryTheory.Monoidal.UnitPower

import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Refinements
import TauCeti.CategoryTheory.Generator.Cover
import TauCeti.CategoryTheory.Generator.LeftExact

/-!
# Flatness of a countable power of the unit

Let `C` be a monoidal abelian category with exact countable products, and let `Q = 𝟙^ℕ` be the
countable power of the tensor unit. Suppose that the comparison map `Q ⊗ Q ⟶ 𝟙^(ℕ × ℕ)` is an
isomorphism, that `Q` is a finitely presentable separator, and that the kernel of every
endomorphism of `Q` is a quotient of `Q`. Then `Q` is flat: tensoring with `Q` is exact
(`CategoryTheory.MonoidalCategory.preservesFiniteLimits_tensorLeft_unitPower_nat`).

On powers of the unit, tensoring with `Q` agrees with the exact functor `X ↦ ∏_ℕ X`. Hence it
preserves the exactness of `Q ⟶ Q ⟶ Q`, and by
`CategoryTheory.Functor.preservesFiniteLimits_of_exact_endomorphisms` this is enough.
-/

public section

universe w

open CategoryTheory Category Limits

namespace CategoryTheory.MonoidalCategory

/-- A power of a power of the unit is a power of the unit. -/
@[expose, simps]
noncomputable def unitPowerProdIso (C : Type*) [Category* C] [MonoidalCategory C] (I J : Type*)
    [HasProductsOfShape I C] [HasProductsOfShape J C] [HasProductsOfShape (I × J) C] :
    (∏ᶜ fun _ : I ↦ unitPower C J) ≅ unitPower C (I × J) where
  hom := Pi.lift fun p ↦ Pi.π _ p.1 ≫ Pi.π _ p.2
  inv := Pi.lift fun i ↦ Pi.lift fun j ↦ Pi.π _ (i, j)

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]

/-- A finite coproduct of copies of a countable power of the unit is a retract of `𝟙^ℕ`. -/
private lemma nonempty_retract_sigma_unitPower_nat [HasCountableProducts C]
    [HasCoproducts.{w} C] (J : Type w) [Finite J] :
    Nonempty (Retract (∐ fun _ : J ↦ unitPower C ℕ) (unitPower C ℕ)) := by
  have := Abelian.hasFiniteBiproducts (C := C)
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (J × ℕ)
  exact ⟨(Retract.ofIso ((biproduct.isoCoproduct _).symm ≪≫ biproduct.isoProduct _ ≪≫
    unitPowerProdIso C J ℕ)).trans (unitPowerRetract C hf)⟩

section

variable [HasLimitsOfShape (Discrete ℕ) C]

/-- The functor `X ↦ ∏_ℕ X`. -/
private noncomputable abbrev natPower : C ⥤ C := Functor.const (Discrete ℕ) ⋙ lim

/-- The natural map `𝟙^ℕ ⊗ X ⟶ ∏_ℕ X`. -/
private noncomputable def natPowerComparison :
    tensorLeft (unitPower C ℕ) ⟶ natPower (C := C) where
  app X := limit.lift ((Functor.const (Discrete ℕ)).obj X)
    ⟨_, Discrete.natTrans fun n ↦ Pi.π (fun _ : ℕ ↦ 𝟙_ C) n.as ▷ X ≫ (λ_ X).hom⟩
  naturality X Y f := by
    refine limit.hom_ext fun n ↦ ?_
    simp [whisker_exchange_assoc, -id_whiskerLeft, leftUnitor_naturality]

omit [Abelian C] in
private lemma isIso_natPowerComparison_app [HasProductsOfShape (ℕ × ℕ) C]
    [IsIso (unitPowerTensor C ℕ ℕ)] : IsIso (natPowerComparison.app (unitPower C ℕ)) := by
  let e : natPower.obj (unitPower C ℕ) ≅ unitPower C (ℕ × ℕ) :=
    { hom := Pi.lift fun p ↦ limit.π ((Functor.const (Discrete ℕ)).obj (unitPower C ℕ)) ⟨p.1⟩ ≫
        Pi.π _ p.2
      inv := limit.lift ((Functor.const (Discrete ℕ)).obj (unitPower C ℕ))
        ⟨_, Discrete.natTrans fun n ↦ Pi.lift fun j ↦ Pi.π _ (n.as, j)⟩
      hom_inv_id := by
        refine limit.hom_ext fun n ↦ Pi.hom_ext _ _ fun j ↦ ?_
        simp
      inv_hom_id := by
        refine Pi.hom_ext _ _ fun p ↦ ?_
        simp }
  have := e.isIso_hom
  have h : natPowerComparison.app (unitPower C ℕ) ≫ e.hom = unitPowerTensor C ℕ ℕ := by
    refine Pi.hom_ext _ _ fun p ↦ ?_
    simp [e, natPowerComparison, tensorHom_def]
  have : IsIso (natPowerComparison.app (unitPower C ℕ) ≫ e.hom) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ e.hom

/-- Tensoring with `𝟙^ℕ` preserves exact sequences `𝟙^ℕ ⟶ 𝟙^ℕ ⟶ 𝟙^ℕ`. -/
private lemma exact_map_tensorLeft_unitPower [MonoidalPreadditive C]
    [HasProductsOfShape (ℕ × ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [IsIso (unitPowerTensor C ℕ ℕ)] {g f : unitPower C ℕ ⟶ unitPower C ℕ} {w : g ≫ f = 0}
    (h : (ShortComplex.mk g f w).Exact) :
    ((ShortComplex.mk g f w).map (tensorLeft (unitPower C ℕ))).Exact := by
  have := isIso_natPowerComparison_app (C := C)
  have : (natPower (C := C)).Additive := Functor.additive_of_preserves_binary_products _
  let a := asIso (natPowerComparison.app (unitPower C ℕ))
  refine (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk a a a ?_ ?_)).2 (h.map natPower)
  · exact (natPowerComparison.naturality g).symm
  · exact (natPowerComparison.naturality f).symm

end

/-- **Flatness of the countable power of the unit.** Let `C` be a monoidal abelian category in
which filtered colimits and countable products are exact, and let `Q = 𝟙^ℕ`. Suppose that
`Q ⊗ Q ⟶ 𝟙^(ℕ × ℕ)` is an isomorphism, that `Q` is a finitely presentable separator, and that the
kernel of every endomorphism of `Q` is a quotient of `Q`. If tensoring with `Q` preserves colimits,
then it is exact. -/
theorem preservesFiniteLimits_tensorLeft_unitPower_nat [MonoidalPreadditive C]
    [LocallySmall.{w} C] [HasCoproducts.{w} C] [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C]
    [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [PreservesFiniteColimits (tensorLeft (unitPower C ℕ))]
    [PreservesFilteredColimitsOfSize.{w, w} (tensorLeft (unitPower C ℕ))]
    [IsFinitelyPresentable.{w} (unitPower C ℕ)] [IsIso (unitPowerTensor C ℕ ℕ)]
    (hQ : IsSeparator (unitPower C ℕ))
    (h : ∀ f : unitPower C ℕ ⟶ unitPower C ℕ, ∃ (g : unitPower C ℕ ⟶ unitPower C ℕ)
      (w : g ≫ f = 0), (ShortComplex.mk g f w).Exact) :
    PreservesFiniteLimits (tensorLeft (unitPower C ℕ)) := by
  refine Functor.preservesFiniteLimits_of_exact_endomorphisms _ (unitPower C ℕ)
    (fun X ↦ ⟨_, _, hQ.epi_separatorCoverπ_app X⟩)
    (fun J _ ↦ nonempty_retract_sigma_unitPower_nat J) fun f ↦ ?_
  obtain ⟨g, w, hg⟩ := h f
  refine (ShortComplex.exact_iff_exact_up_to_refinements _).2 fun A x hx ↦ ?_
  obtain ⟨A', π, hπ, y, hy⟩ :=
    (exact_map_tensorLeft_unitPower hg).exact_up_to_refinements x hx
  refine ⟨A', π, hπ, y ≫ (tensorLeft _).map (kernel.lift f g w), hy.trans ?_⟩
  rw [assoc]
  exact congrArg (y ≫ ·) (((tensorLeft _).map_comp _ _).symm.trans
    (congrArg _ (kernel.lift_ι f g w))).symm

end CategoryTheory.MonoidalCategory
