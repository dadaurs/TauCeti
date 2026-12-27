/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.FixedVectors.Basic

/-!
# Constant linearized Frobenius modules

For a coefficient map `c : A →+* S` fixed by `σ`, scalar extension from `A` carries
a Frobenius acting on the first tensor factor. The coefficient ring may lie in
a smaller universe, as for the `p`-adic integers inside a Witt vector ring.
-/

public section

noncomputable section

open CategoryTheory ModuleCat
open scoped ChangeOfRings

universe v u

namespace TauCeti.FrobeniusModuleCat

variable {A : Type v} [CommRing A] {S : Type u} [CommRing S] {σ : S →+* S}
  (c : A →+* S) (hc : ∀ a, σ (c a) = c a)

/-- The canonical identification of the scalar extension with its Frobenius pullback. -/
def constantLinearization :
    ModuleCat.extendScalars.{v,u,u} c ≅
      ModuleCat.extendScalars c ⋙ ModuleCat.extendScalars σ :=
  (conjugateIsoEquiv
    ((extendRestrictScalarsAdj c).comp (extendRestrictScalarsAdj σ))
    (extendRestrictScalarsAdj c)).symm
      (restrictScalarsComp' c σ c (RingHom.ext fun a ↦ (hc a).symm)).symm

/-- Scalar extension from the constants with Frobenius acting on the first factor. -/
@[expose] def constant : ModuleCat.{u} A ⥤ FrobeniusModuleCat σ where
  obj M := ⟨(ModuleCat.extendScalars c).obj M, ((constantLinearization c hc).app M).symm⟩
  map g := homMk ((ModuleCat.extendScalars c).map g)
    ((constantLinearization c hc).inv.naturality g)
  map_id X := hom_ext <| by simp
  map_comp g h := hom_ext <| by simp

theorem constantLinearization_oneTmul (M : ModuleCat.{u} A) (m : M) :
    (constantLinearization c hc).hom.app M (ExtendScalars.oneTmul c M m) =
      ExtendScalars.oneTmul σ _ (ExtendScalars.oneTmul c M m) := by
  have h : (extendRestrictScalarsAdj c).homEquiv _ _
      ((constantLinearization c hc).hom.app M) =
      (extendRestrictScalarsAdj c).unit.app M ≫
        (restrictScalars c).map ((extendRestrictScalarsAdj σ).unit.app _) ≫
        (restrictScalarsComp' c σ c (RingHom.ext fun a ↦ (hc a).symm)).inv.app _ := by
    rw [Adjunction.homEquiv_unit]
    exact (unit_conjugateEquiv_symm
      ((extendRestrictScalarsAdj c).comp (extendRestrictScalarsAdj σ))
      (extendRestrictScalarsAdj c)
      (restrictScalarsComp' c σ c (RingHom.ext fun a ↦ (hc a).symm)).inv M).symm
  erw [ExtendScalars.oneTmul_apply σ, ExtendScalars.oneTmul_apply c]
  refine (extendRestrictScalarsAdj_homEquiv_apply
    ((constantLinearization c hc).hom.app M) m).symm.trans ?_
  rw [h]
  rfl

@[simp]
theorem constant_frobenius_oneTmul (M : ModuleCat.{u} A) (m : M) :
    ((constant c hc).obj M).frobenius (ExtendScalars.oneTmul c M m) =
      ExtendScalars.oneTmul c M m := by
  apply ((constantLinearization c hc).app M).toLinearEquiv.injective
  exact (((constant c hc).obj M).linearization_inv_frobenius _).trans
    ((ExtendScalars.oneTmul_apply σ _ _).symm.trans (constantLinearization_oneTmul c hc M m).symm)

/-- The map from a module to fixed vectors of its constant extension. -/
def constantUnit : 𝟭 (ModuleCat.{u} A) ⟶ constant c hc ⋙ fixedVectors c hc where
  app M := ModuleCat.ofHom (fixedVectorsLift hc (ExtendScalars.oneTmul c M)
    (constant_frobenius_oneTmul c hc M))
  naturality M N f := by
    ext m
    apply ((constant c hc).obj N).fixedVectorsι_injective c hc
    refine (fixedVectorsι_fixedVectorsLift hc _ (constant_frobenius_oneTmul c hc N) (f m)).trans ?_
    refine (ExtendScalars.map_oneTmul c f m).symm.trans ?_
    refine Eq.trans ?_ (fixedVectorsι_map c hc ((constant c hc).map f) _).symm
    simp only [constant, homMk_hom_f]
    exact congrArg ((ModuleCat.extendScalars c).map f).hom
      (fixedVectorsι_fixedVectorsLift hc _ (constant_frobenius_oneTmul c hc M) m).symm

/-- The unit sends a coefficient vector to its pure tensor with one. -/
theorem fixedVectorsι_constantUnit (M : ModuleCat.{u} A) (m : M) :
    ((constant c hc).obj M).fixedVectorsι c hc ((constantUnit c hc).app M m) =
      ExtendScalars.oneTmul c M m :=
  fixedVectorsι_fixedVectorsLift hc _ (constant_frobenius_oneTmul c hc M) m

/-- Extending the unit and evaluating fixed vectors gives the identity. -/
theorem map_constantUnit_comp_fixedVectorsComparison (M : ModuleCat.{u} A) :
    (ModuleCat.extendScalars c).map ((constantUnit c hc).app M) ≫
      ((constant c hc).obj M).fixedVectorsComparison c hc = 𝟙 _ := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext_on_range (ExtendScalars.span_range_oneTmul c M) fun m ↦ ?_
  exact (congrArg (((constant c hc).obj M).fixedVectorsComparison c hc).hom
    (ExtendScalars.map_oneTmul c ((constantUnit c hc).app M) m)).trans
      ((((constant c hc).obj M).fixedVectorsComparison_oneTmul c hc _).trans
        (fixedVectorsι_constantUnit c hc M m))

/-- Evaluation of fixed vectors is Frobenius-equivariant. -/
def constantCounit : fixedVectors c hc ⋙ constant c hc ⟶ 𝟭 (FrobeniusModuleCat σ) where
  app M := homMkOfFrobenius (M.fixedVectorsComparison c hc) (by
    let l := (M.fixedVectorsComparison c hc).hom
    let X := (constant c hc).obj ((fixedVectors c hc).obj M)
    have he : l ∘ₛₗ X.frobenius = M.frobenius ∘ₛₗ l := by
      refine LinearMap.ext_on_range (ExtendScalars.span_range_oneTmul c _) fun x ↦ ?_
      refine (congrArg l (constant_frobenius_oneTmul c hc _ x)).trans ?_
      have h := M.fixedVectorsComparison_oneTmul c hc x
      exact h.trans ((M.frobenius_fixedVectorsι c hc x).symm.trans
        (congrArg M.frobenius h.symm))
    exact LinearMap.congr_fun he)
  naturality M N g := by
    apply hom_ext
    simp only [Functor.comp_map, constant, comp_hom_f, homMk_hom_f,
      Functor.id_map]
    erw [homMkOfFrobenius_hom_f, homMkOfFrobenius_hom_f]
    exact fixedVectorsComparison_naturality c hc g

@[simp]
theorem constantCounit_app_hom_f (M : FrobeniusModuleCat σ) :
    ((constantCounit c hc).app M).hom.f = M.fixedVectorsComparison c hc :=
  homMkOfFrobenius_hom_f _ _

/-- Scalar extension from the constants is left adjoint to taking fixed vectors. -/
def constantAdjunction : constant c hc ⊣ fixedVectors c hc where
  unit := constantUnit c hc
  counit := constantCounit c hc
  left_triangle_components M := by
    apply hom_ext
    rw [comp_hom_f, constantCounit_app_hom_f, id_hom_f]
    exact (congrArg (· ≫ _) (homMk_hom_f _ _)).trans
      (map_constantUnit_comp_fixedVectorsComparison c hc M)
  right_triangle_components M := by
    ext x
    apply M.fixedVectorsι_injective c hc
    refine (fixedVectorsι_map c hc ((constantCounit c hc).app M) _).trans ?_
    rw [constantCounit_app_hom_f]
    exact (congrArg (M.fixedVectorsComparison c hc).hom
      (fixedVectorsι_constantUnit c hc _ x)).trans (M.fixedVectorsComparison_oneTmul c hc x)

@[simp]
theorem constantAdjunction_unit : (constantAdjunction c hc).unit = constantUnit c hc := by
  rfl

@[simp]
theorem constantAdjunction_counit : (constantAdjunction c hc).counit = constantCounit c hc := by
  rfl

end TauCeti.FrobeniusModuleCat
