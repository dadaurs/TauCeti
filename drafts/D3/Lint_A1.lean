import TauCeti.Algebra.Homology.Monoidal.Braiding
import TauCeti.Algebra.Homology.Monoidal.Tensor.Map
import Batteries.Tactic.Lint
import Mathlib.Tactic.Linter
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# The functor on cochain complexes induced by a monoidal functor is monoidal

Let `F : C ⥤ D` be an additive monoidal functor that preserves the coproducts in the tensor products
of cochain complexes. For example, `F` is a monoidal left adjoint. Then the functor
`F.mapHomologicalComplex (.up ℤ)` on cochain complexes is monoidal. Its comparisons are
`CategoryTheory.Functor.mapCochainUnitIso` and `CategoryTheory.Functor.mapCochainTensorIso`. If `F`
is braided, then so is the functor on cochain complexes, for the Koszul braidings.

## Main declarations

* `CategoryTheory.Functor.monoidalMapCochainComplex` and
  `CategoryTheory.Functor.braidedMapCochainComplex`: the monoidal and the braided structure.
* `CategoryTheory.Functor.mapCochainComplex_ε` and `CategoryTheory.Functor.mapCochainComplex_μ`:
  its comparisons.
* `CategoryTheory.Functor.mapCochainTensorIso_associativity`: the compatibility of the tensor
  comparison with the associators.
-/


open CategoryTheory Limits MonoidalCategory HomologicalComplex TauCeti

namespace CategoryTheory.Functor

noncomputable section

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [MonoidalCategory C] [MonoidalCategory D]
  [MonoidalPreadditive C] [MonoidalPreadditive D]
  [HasZeroObject C] [HasZeroObject D]
  [∀ X₁ X₂ : GradedObject ℤ C, GradedObject.HasTensor X₁ X₂]
  [∀ X₁ X₂ : GradedObject ℤ D, GradedObject.HasTensor X₁ X₂]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  (F : C ⥤ D) [F.Additive] [F.Monoidal]
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]

attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

local notation "Fᶜ" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

section Associativity

variable (K L M : CochainComplex C ℤ) {p q r n j : ℤ}

/-- On a summand, the comparison `(F K ⊗ F L) ⊗ F M ⟶ F ((K ⊗ L) ⊗ M)` is the one of `F`. -/
private lemma ι_whiskerRight_mapCochainTensorIso (h : p + q = n) (h' : n + r = j) :
    ιTensorObj ((Fᶜ).obj K) ((Fᶜ).obj L) p q n h ▷ ((Fᶜ).obj M).X r ≫
      ιTensorObj ((Fᶜ).obj K ⊗ (Fᶜ).obj L) ((Fᶜ).obj M) n r j h' ≫
        ((F.mapCochainTensorIso K L).hom ▷ (Fᶜ).obj M).f j ≫
          (F.mapCochainTensorXIso (K ⊗ L) M j).hom =
      LaxMonoidal.μ F (K.X p) (L.X q) ▷ F.obj (M.X r) ≫ LaxMonoidal.μ F (K.X p ⊗ L.X q) (M.X r) ≫
        F.map (ιTensorObj K L p q n h ▷ M.X r ≫ ιTensorObj (K ⊗ L) M n r j h') := by
  rw [ι_whiskerRight_assoc, mapCochainTensorIso_hom_f, F.map_comp,
    ← LaxMonoidal.μ_natural_left_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  exact congr($(F.ι_mapCochainTensorXIso_hom K L p q n h) ▷ _ ≫
    $(F.ι_mapCochainTensorXIso_hom (K ⊗ L) M n r j h'))

/-- On a summand, the comparison `F K ⊗ (F L ⊗ F M) ⟶ F (K ⊗ (L ⊗ M))` is the one of `F`. -/
private lemma ι_whiskerLeft_mapCochainTensorIso (h : q + r = n) (h' : p + n = j) :
    ((Fᶜ).obj K).X p ◁ ιTensorObj ((Fᶜ).obj L) ((Fᶜ).obj M) q r n h ≫
      ιTensorObj ((Fᶜ).obj K) ((Fᶜ).obj L ⊗ (Fᶜ).obj M) p n j h' ≫
        ((Fᶜ).obj K ◁ (F.mapCochainTensorIso L M).hom).f j ≫
          (F.mapCochainTensorXIso K (L ⊗ M) j).hom =
      F.obj (K.X p) ◁ LaxMonoidal.μ F (L.X q) (M.X r) ≫ LaxMonoidal.μ F (K.X p) (L.X q ⊗ M.X r) ≫
        F.map (K.X p ◁ ιTensorObj L M q r n h ≫ ιTensorObj K (L ⊗ M) p n j h') := by
  rw [ι_whiskerLeft_assoc, mapCochainTensorIso_hom_f, F.map_comp,
    ← LaxMonoidal.μ_natural_right_assoc]
  have h₁ := F.ι_mapCochainTensorXIso_hom K (L ⊗ M) p n j h'
  have h₂ := congr(F.obj (K.X p) ◁ $(F.ι_mapCochainTensorXIso_hom L M q r n h))
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp] at h₂
  exact congr(_ ≫ _ ≫ $h₁).trans ((reassoc_of% h₂) _)

/-- The cochain tensor comparison is compatible with the associators. -/
@[reassoc]
lemma mapCochainTensorIso_associativity :
    (F.mapCochainTensorIso K L).hom ▷ (F.mapHomologicalComplex (.up ℤ)).obj M ≫
        (F.mapCochainTensorIso (K ⊗ L) M).hom ≫
          (F.mapHomologicalComplex (.up ℤ)).map (α_ K L M).hom =
      (α_ _ _ _).hom ≫ (F.mapHomologicalComplex (.up ℤ)).obj K ◁ (F.mapCochainTensorIso L M).hom ≫
        (F.mapCochainTensorIso K (L ⊗ M)).hom := by
  ext j : 1
  refine mapBifunctor₁₂.hom_ext fun p q r (h : p + q + r = j) ↦ ?_
  have hqr : p + (q + r) = j := by lia
  have hι {Z : D} (g : _ ⟶ Z) := mapBifunctor₁₂.ι_eq_whiskerRight_assoc ((Fᶜ).obj K) ((Fᶜ).obj L)
    ((Fᶜ).obj M) p q r _ j rfl h g
  refine (hι _).trans (Eq.trans ?_ (hι _).symm)
  -- Both sides are the associativity of the tensor comparison of `F`, followed by the image of the
  -- inclusion of the summand of `K ⊗ (L ⊗ M)`.
  have hl := congr($(F.ι_whiskerRight_mapCochainTensorIso K L M rfl h) ≫
    F.map ((α_ K L M).hom.f j))
  have hr := congr((α_ _ _ _).hom ≫ $(F.ι_whiskerLeft_mapCochainTensorIso K L M rfl hqr))
  have ha := ι_ι_associator_hom K L M p q r _ _ j rfl rfl h hqr
  simp only [Category.assoc, ← F.map_comp] at hl
  simp only [comp_f, mapCochainTensorIso_hom_f]
  refine hl.trans (Eq.trans ?_ (hr.symm.trans ?_))
  · exact congr(_ ≫ _ ≫ F.map $ha).trans (by rw [F.map_comp, LaxMonoidal.associativity_assoc])
  · exact (ι_ι_associator_hom_assoc ((Fᶜ).obj K) ((Fᶜ).obj L) ((Fᶜ).obj M) p q r _ _ j rfl rfl h
      hqr _).symm

end Associativity

variable [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ D, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]

/-- The functor on cochain complexes induced by an additive monoidal functor that preserves the
coproducts in the tensor products of cochain complexes is monoidal. -/
instance monoidalMapCochainComplex : (F.mapHomologicalComplex (.up ℤ)).Monoidal :=
  CoreMonoidal.toMonoidal
    { εIso := F.mapCochainUnitIso
      μIso := F.mapCochainTensorIso
      μIso_hom_natural_left f L := by
        simpa using F.mapCochainTensorIso_hom_naturality f (𝟙 L)
      μIso_hom_natural_right K g := by
        simpa using F.mapCochainTensorIso_hom_naturality (𝟙 K) g
      associativity := F.mapCochainTensorIso_associativity
      left_unitality K := (F.mapCochainTensorIso_left_unitality K).symm
      right_unitality K := (F.mapCochainTensorIso_right_unitality K).symm }

/-- The unit comparison of the functor on cochain complexes is the comparison of unit complexes. -/
lemma mapCochainComplex_ε :
    LaxMonoidal.ε (F.mapHomologicalComplex (.up ℤ)) = F.mapCochainUnitIso.hom :=
  (rfl)

/-- The tensor comparison of the functor on cochain complexes is the comparison of tensor
complexes. -/
lemma mapCochainComplex_μ (K L : CochainComplex C ℤ) :
    LaxMonoidal.μ (F.mapHomologicalComplex (.up ℤ)) K L = (F.mapCochainTensorIso K L).hom :=
  (rfl)

end

noncomputable section Braided

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [MonoidalCategory C] [MonoidalCategory D]
  [MonoidalPreadditive C] [MonoidalPreadditive D]
  [HasZeroObject C] [HasZeroObject D]
  [∀ X₁ X₂ : GradedObject ℤ C, GradedObject.HasTensor X₁ X₂]
  [∀ X₁ X₂ : GradedObject ℤ D, GradedObject.HasTensor X₁ X₂]
  [∀ X, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
  [∀ X, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
  [∀ X, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).obj X)]
  [∀ X, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).flip.obj X)]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ D, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [BraidedCategory C] [BraidedCategory D]
  (F : C ⥤ D) [F.Additive] [F.Braided]
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]

/-- The functor on cochain complexes induced by an additive braided functor that preserves the
coproducts in the tensor products of cochain complexes is braided, for the Koszul braidings. -/
instance braidedMapCochainComplex : (F.mapHomologicalComplex (.up ℤ)).Braided where
  braided K L := by
    rw [mapCochainComplex_μ, mapCochainComplex_μ, braiding_eq_tensorBraiding,
      braiding_eq_tensorBraiding]
    ext j : 1
    refine mapBifunctor.hom_ext fun p q (h : p + q = j) ↦ ?_
    have hF := F.ι_mapCochainTensorXIso_hom_assoc K L p q j h
      (F.map ((tensorBraiding K L).hom.f j))
    have hβ := ιTensorObj_tensorBraiding_hom_f_assoc ((F.mapHomologicalComplex (.up ℤ)).obj K)
      ((F.mapHomologicalComplex (.up ℤ)).obj L) p q j h (F.mapCochainTensorXIso L K j).hom
    simp only [comp_f, mapCochainTensorIso_hom_f, mapHomologicalComplex_map_f]
    refine hF.trans (Eq.trans ?_ hβ.symm)
    rw [← F.map_comp, ιTensorObj_tensorBraiding_hom_f]
    simp only [F.map_units_smul, F.map_comp, Linear.comp_units_smul, Linear.units_smul_comp,
      Category.assoc]
    rw [LaxBraided.braided_assoc, ι_mapCochainTensorXIso_hom]
    -- The term of degree `p` of the image of `K` is `F.obj (K.X p)` by definition.
    rfl

end Braided

end CategoryTheory.Functor

#lint
