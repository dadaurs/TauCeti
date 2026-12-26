/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Linear
public import TauCeti.CategoryTheory.Localization.Monoidal.Transport
import TauCeti.CategoryTheory.Localization.DerivabilityStructure.LocalizedEquivalence

/-!
# The monoidal structure on the derived category

Let `C` be an abelian braided monoidal category such that the K-flat complexes form a left
derivability structure. For example, `C` is the category of modules over a commutative ring, or of
sheaves of modules over a sheaf of commutative rings. Then the derived tensor product
`TauCeti.derivedTensor C` is defined on the unbounded derived category `DerivedCategory C`. This
file proves that it is the tensor product of a braided monoidal structure on `DerivedCategory C`,
with unit object the unit `𝟙_ C` in degree `0`. If `C` is symmetric, then so is this structure.

The K-flat complexes are closed under tensor products, and `DerivedCategory C` is a localization of
the category of K-flat complexes. On K-flat complexes the derived tensor product is the tensor
product of complexes. So the monoidal structure of the K-flat complexes descends to
`DerivedCategory C`, by the general construction of
`TauCeti/CategoryTheory/Localization/Monoidal/Transport.lean`.

The tensor product `X ⊗ Y` in `DerivedCategory C` is `((derivedTensor C).obj X).obj Y` by
definition. Computations with this structure use the localization functor `DerivedCategory.Q`. It is
lax braided on all complexes, not only on the K-flat ones, with tensor comparison the counit
`Q K ⊗ᴸ Q L ⟶ Q (K ⊗ L)` of the derived tensor product. This gives the associator and the braiding
of `DerivedCategory C` on complexes. The comparison is an isomorphism if `K` or `L` is K-flat. The
restriction of `Q` to the K-flat complexes is a braided localization functor, so that functors out
of `DerivedCategory C` are monoidal or braided if their restrictions to the K-flat complexes are.

## Main declarations

* `DerivedCategory.instMonoidalCategory`, `DerivedCategory.instBraidedCategory` and
  `DerivedCategory.instSymmetricCategory`: the monoidal structure, its braiding and its symmetry.
  The tensor product is additive in each variable, and linear if the one of `C` is.
* `DerivedCategory.instLaxMonoidalQ`, `DerivedCategory.instLaxBraidedQ`: the functor
  `DerivedCategory.Q` is lax braided. By `DerivedCategory.Q_μ`, its tensor comparison is the counit.
* `CochainComplex.KFlat.isLocalization_ι_comp_Q`: the derived category is a localization of the
  category of K-flat complexes. The localization functor `CochainComplex.KFlat.ι C ⋙ Q` is braided.
  Its comparisons are given by `CochainComplex.KFlat.ι_comp_Q_ε` and
  `CochainComplex.KFlat.ι_comp_Q_μ`.
* `DerivedCategory.leftUnitor_eq`, `DerivedCategory.rightUnitor_eq`: the unitors are
  `TauCeti.derivedTensorLeftUnitor` and `TauCeti.derivedTensorRightUnitor`.
* `DerivedCategory.curriedBraidingNatIso_eq`: the braiding is `TauCeti.derivedTensorBraiding`.

## References

* The Stacks Project, More on Algebra, Section 15.60, and Cohomology on Sites, Section 21.17.
* J. Lurie, *Higher Algebra*, Proposition 4.1.7.4, for the localization of monoidal categories.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex
open scoped MonoidalCategory

universe w

variable (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- If the K-flat complexes form a left derivability structure, then the derived category is a
localization of the category of K-flat complexes. -/
instance CochainComplex.KFlat.isLocalization_ι_comp_Q
    [∀ K L : CochainComplex C ℤ, HasTensor K L]
    [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
    [HasDerivedCategory.{w} C] :
    (CochainComplex.KFlat.ι C ⋙ DerivedCategory.Q).IsLocalization
      (CochainComplex.KFlat.quasiIso C) := by
  have := (localizerMorphism C).isLocalizedEquivalence_of_isLeftDerivabilityStructure
  rw [← localizerMorphism_functor]
  infer_instance

variable [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- The unit complex is K-flat, and the tensor product of two K-flat complexes is K-flat. So the
category `CochainComplex.KFlat C` is monoidal. -/
instance CochainComplex.isMonoidal_kFlat
    [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] :
    (CochainComplex.kFlat C).IsMonoidal where
  prop_unit := (kFlat_iff _).2 inferInstance
  prop_tensor X₁ X₂ h₁ h₂ := by
    rw [kFlat_iff] at h₁ h₂ ⊢
    infer_instance

variable [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w} C]

section Braided

variable [BraidedCategory C]

namespace TauCeti

open CochainComplex

/-- The derived tensor product of K-flat complexes is their tensor product as complexes. This is the
restriction to K-flat complexes of the counit `TauCeti.derivedTensorCounit C`. -/
def derivedTensorKFlatIso :
    (((whiskeringLeft₂ _).obj (KFlat.ι C ⋙ DerivedCategory.Q)).obj
        (KFlat.ι C ⋙ DerivedCategory.Q)).obj (derivedTensor C) ≅
      MonoidalCategory.curriedTensor (KFlat C) ⋙
        (whiskeringRight _ _ _).obj (KFlat.ι C ⋙ DerivedCategory.Q) :=
  NatIso.ofComponents
    (fun K ↦ NatIso.ofComponents (fun L ↦
      asIso (((derivedTensorCounit C).app K.obj).app L.obj))
      (fun g ↦ ((derivedTensorCounit C).app K.obj).naturality g.hom))
    (fun f ↦ by
      ext L
      exact NatTrans.congr_app ((derivedTensorCounit C).naturality f.hom) L.obj)

variable {C} in
@[simp]
lemma derivedTensorKFlatIso_hom_app_app (K L : KFlat C) :
    ((derivedTensorKFlatIso C).hom.app K).app L =
      ((derivedTensorCounit C).app K.obj).app L.obj := by
  simp [derivedTensorKFlatIso]

end TauCeti

namespace DerivedCategory

open TauCeti CochainComplex

/-- The derived category is a monoidal category. The tensor product is the derived tensor product
`TauCeti.derivedTensor C` by definition, and the unit object is the unit of `C` in degree `0`. -/
instance instMonoidalCategory : MonoidalCategory (DerivedCategory C) :=
  -- The unit complex is the single complex on `𝟙_ C`, and its image under `Q` is
  -- `(singleFunctor C 0).obj (𝟙_ C)`, both by definition. Hence the unit comparison is
  -- `Iso.refl _`.
  Localization.Monoidal.monoidalCategoryOfBifunctor (KFlat.ι C ⋙ Q) (KFlat.quasiIso C)
    (derivedTensor C) (derivedTensorKFlatIso C)
    (unit := (DerivedCategory.singleFunctor C 0).obj (𝟙_ C)) (Iso.refl _)

/-- The localization functor on K-flat complexes is monoidal. This is an auxiliary definition. The
instance is defined below from the lax monoidal structure of `DerivedCategory.Q`. -/
@[instance_reducible]
private def monoidalKFlat : (KFlat.ι C ⋙ Q).Monoidal :=
  -- The unit comparison is `Iso.refl _` for the reason given at `instMonoidalCategory`.
  Localization.Monoidal.functorMonoidalOfBifunctor (KFlat.ι C ⋙ Q) (KFlat.quasiIso C)
    (derivedTensor C) (derivedTensorKFlatIso C)
    (unit := (DerivedCategory.singleFunctor C 0).obj (𝟙_ C)) (Iso.refl _)

variable {C}

/-- The counit of the derived tensor product as a morphism of the monoidal category
`DerivedCategory C`. -/
private abbrev counit (K L : CochainComplex C ℤ) : Q.obj K ⊗ Q.obj L ⟶ Q.obj (K ⊗ L) :=
  ((derivedTensorCounit C).app K).app L

private lemma μ_monoidalKFlat (K L : KFlat C) :
    letI := monoidalKFlat C
    LaxMonoidal.μ (KFlat.ι C ⋙ Q) K L = counit K.obj L.obj :=
  (Localization.Monoidal.functorMonoidalOfBifunctor_μ (KFlat.ι C ⋙ Q) (KFlat.quasiIso C)
    (derivedTensor C) (derivedTensorKFlatIso C) (Iso.refl _) K L).trans
      (derivedTensorKFlatIso_hom_app_app K L)

private lemma ε_monoidalKFlat :
    letI := monoidalKFlat C
    LaxMonoidal.ε (KFlat.ι C ⋙ Q) = 𝟙 ((DerivedCategory.singleFunctor C 0).obj (𝟙_ C)) :=
  Localization.Monoidal.functorMonoidalOfBifunctor_ε (KFlat.ι C ⋙ Q) (KFlat.quasiIso C)
    (derivedTensor C) (derivedTensorKFlatIso C) (Iso.refl _)

/-- The left unitor of the derived category is the one of the derived tensor product. -/
theorem leftUnitor_eq (X : DerivedCategory C) : λ_ X = (derivedTensorLeftUnitor C).app X := by
  let := monoidalKFlat C
  ext
  refine congr_app (Localization.natTrans_ext (KFlat.ι C ⋙ Q) (KFlat.quasiIso C)
    (τ := (MonoidalCategory.leftUnitorNatIso (DerivedCategory C)).hom)
    (τ' := (derivedTensorLeftUnitor C).hom) fun K ↦ ?_) X
  refine (LaxMonoidal.left_unitality (KFlat.ι C ⋙ Q) K).trans ?_
  rw [μ_monoidalKFlat, ε_monoidalKFlat]
  exact (congr($(MonoidalCategory.id_whiskerRight _ _) ≫ _).trans (Category.id_comp _)).trans
    (derivedTensorLeftUnitor_hom_app_Q C K.obj).symm

/-- The right unitor of the derived category is the one of the derived tensor product. -/
theorem rightUnitor_eq (X : DerivedCategory C) : ρ_ X = (derivedTensorRightUnitor C).app X := by
  let := monoidalKFlat C
  ext
  refine congr_app (Localization.natTrans_ext (KFlat.ι C ⋙ Q) (KFlat.quasiIso C)
    (τ := (MonoidalCategory.rightUnitorNatIso (DerivedCategory C)).hom)
    (τ' := (derivedTensorRightUnitor C).hom) fun K ↦ ?_) X
  refine (LaxMonoidal.right_unitality (KFlat.ι C ⋙ Q) K).trans ?_
  rw [μ_monoidalKFlat, ε_monoidalKFlat]
  exact (congr($(MonoidalCategory.whiskerLeft_id _ _) ≫ _).trans (Category.id_comp _)).trans
    (derivedTensorRightUnitor_hom_app_Q C K.obj).symm

/-- `TauCeti.derivedTensorCounit_naturality` for the monoidal category `DerivedCategory C`. -/
@[reassoc]
private lemma tensorHom_comp_counit {K K' L L' : CochainComplex C ℤ} (f : K ⟶ K') (g : L ⟶ L') :
    (Q.map f ⊗ₘ Q.map g) ≫ counit K' L' = counit K L ≫ Q.map (f ⊗ₘ g) :=
  (Category.assoc _ _ _).trans (derivedTensorCounit_naturality f g)

private lemma counit_associativity_of_isKFlat (K L M : CochainComplex C ℤ) [K.IsKFlat] [L.IsKFlat]
    [M.IsKFlat] :
    counit K L ▷ Q.obj M ≫ counit (K ⊗ L) M ≫ Q.map (α_ K L M).hom =
      (α_ (Q.obj K) (Q.obj L) (Q.obj M)).hom ≫ Q.obj K ◁ counit L M ≫ counit K (L ⊗ M) := by
  let := monoidalKFlat C
  have h := LaxMonoidal.associativity (KFlat.ι C ⋙ Q) ⟨K, (kFlat_iff _).2 inferInstance⟩
    ⟨L, (kFlat_iff _).2 inferInstance⟩ ⟨M, (kFlat_iff _).2 inferInstance⟩
  simp only [μ_monoidalKFlat] at h
  exact h

/-- By naturality, it is enough to prove the associativity of the counit for K-flat complexes. -/
private lemma counit_associativity (K L M : CochainComplex C ℤ) :
    counit K L ▷ Q.obj M ≫ counit (K ⊗ L) M ≫ Q.map (α_ K L M).hom =
      (α_ (Q.obj K) (Q.obj L) (Q.obj M)).hom ≫ Q.obj K ◁ counit L M ≫ counit K (L ⊗ M) := by
  obtain ⟨K', p, _, _⟩ := exists_quasiIso_isKFlat_of_hasLeftResolutions K
  obtain ⟨L', q, _, _⟩ := exists_quasiIso_isKFlat_of_hasLeftResolutions L
  obtain ⟨M', r, _, _⟩ := exists_quasiIso_isKFlat_of_hasLeftResolutions M
  rw [← cancel_epi ((Q.map p ⊗ₘ Q.map q) ⊗ₘ Q.map r)]
  trans counit K' L' ▷ Q.obj M' ≫ counit (K' ⊗ L') M' ≫ Q.map (α_ K' L' M').hom ≫
    Q.map (p ⊗ₘ q ⊗ₘ r)
  · rw [← Q.map_comp, ← MonoidalCategory.associator_naturality, Q.map_comp,
      ← tensorHom_comp_counit_assoc, ← MonoidalCategory.tensorHom_id,
      ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, tensorHom_comp_counit, Category.id_comp,
      Category.comp_id]
  · rw [reassoc_of% counit_associativity_of_isKFlat, ← tensorHom_comp_counit,
      MonoidalCategory.associator_naturality_assoc, ← MonoidalCategory.id_tensorHom,
      ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, tensorHom_comp_counit, Category.id_comp,
      Category.comp_id]

/-- The localization functor from complexes to the derived category is lax monoidal. The tensor
comparison `Q K ⊗ Q L ⟶ Q (K ⊗ L)` is the counit of the derived tensor product. -/
instance instLaxMonoidalQ : (Q (C := C)).LaxMonoidal where
  -- As in `instMonoidalCategory`, `Q` of the unit complex is the unit object by definition.
  ε := 𝟙 ((DerivedCategory.singleFunctor C 0).obj (𝟙_ C))
  μ K L := ((derivedTensorCounit C).app K).app L
  μ_natural_left f L := NatTrans.congr_app ((derivedTensorCounit C).naturality f) L
  μ_natural_right K g := ((derivedTensorCounit C).app K).naturality g
  associativity := by exact counit_associativity
  left_unitality K := by
    rw [leftUnitor_eq]
    refine (derivedTensorLeftUnitor_hom_app_Q C K).trans ?_
    exact (Category.id_comp _).symm.trans congr($((MonoidalCategory.id_whiskerRight _ _).symm) ≫ _)
  right_unitality K := by
    rw [rightUnitor_eq]
    refine (derivedTensorRightUnitor_hom_app_Q C K).trans ?_
    exact (Category.id_comp _).symm.trans congr($((MonoidalCategory.whiskerLeft_id _ _).symm) ≫ _)

variable (C) in
/-- The unit complex represents the unit object of the derived category. -/
lemma Q_ε : LaxMonoidal.ε (Q (C := C)) = 𝟙 ((DerivedCategory.singleFunctor C 0).obj (𝟙_ C)) := (rfl)

/-- The tensor comparison of the localization functor is the counit of the derived tensor
product. -/
lemma Q_μ (K L : CochainComplex C ℤ) :
    LaxMonoidal.μ Q K L = ((derivedTensorCounit C).app K).app L := (rfl)

instance : IsIso (LaxMonoidal.ε (Q (C := C))) :=
  inferInstanceAs (IsIso (𝟙 _))

/-- On complexes, the derived tensor product with a K-flat complex on the left is the tensor
product. -/
instance (K L : CochainComplex C ℤ) [K.IsKFlat] : IsIso (LaxMonoidal.μ Q K L) :=
  inferInstanceAs (IsIso (((derivedTensorCounit C).app K).app L))

/-- On complexes, the derived tensor product with a K-flat complex on the right is the tensor
product. -/
instance (K L : CochainComplex C ℤ) [L.IsKFlat] : IsIso (LaxMonoidal.μ Q K L) :=
  inferInstanceAs (IsIso (((derivedTensorCounit C).app K).app L))

variable (C) in
/-- The unit comparison of the localization functor on K-flat complexes is the identity. -/
lemma _root_.CochainComplex.KFlat.ι_comp_Q_ε : LaxMonoidal.ε (KFlat.ι C ⋙ Q) =
    𝟙 ((DerivedCategory.singleFunctor C 0).obj (𝟙_ C)) :=
  (LaxMonoidal.comp_ε (KFlat.ι C) Q).trans (congr(_ ≫ $(Q.map_id _)).trans (Category.comp_id _))

/-- The tensor comparison of the localization functor on K-flat complexes is the counit of the
derived tensor product. -/
lemma _root_.CochainComplex.KFlat.ι_comp_Q_μ (K L : KFlat C) :
    LaxMonoidal.μ (KFlat.ι C ⋙ Q) K L = ((derivedTensorCounit C).app K.obj).app L.obj := by
  rw [LaxMonoidal.comp_μ, ObjectProperty.ι_μ, Q.map_id]
  exact Category.comp_id _

/-- The localization functor on K-flat complexes is monoidal. -/
instance instMonoidalKFlatιCompQ : (KFlat.ι C ⋙ Q).Monoidal :=
  have : IsIso (LaxMonoidal.ε (KFlat.ι C ⋙ Q)) := by
    rw [LaxMonoidal.comp_ε]
    infer_instance
  have (K L : KFlat C) : IsIso (LaxMonoidal.μ (KFlat.ι C ⋙ Q) K L) := by
    rw [KFlat.ι_comp_Q_μ]
    infer_instance
  .ofLaxMonoidal _

/-- The derived category is braided. The braiding is determined by the fact that `DerivedCategory.Q`
is lax braided. -/
instance instBraidedCategory : BraidedCategory (DerivedCategory C) :=
  Localization.Monoidal.braidedCategoryOfIsLocalization (KFlat.ι C ⋙ Q) (KFlat.quasiIso C)

/-- The localization functor on K-flat complexes is braided. -/
instance instBraidedKFlatιCompQ : (KFlat.ι C ⋙ Q).Braided :=
  Localization.Monoidal.functorBraidedOfIsLocalization (KFlat.ι C ⋙ Q) (KFlat.quasiIso C)

private lemma μ_Q_comp_braiding_of_isKFlat (K L : CochainComplex C ℤ) [K.IsKFlat] [L.IsKFlat] :
    LaxMonoidal.μ Q K L ≫ Q.map (β_ K L).hom =
      (β_ (Q.obj K) (Q.obj L)).hom ≫ LaxMonoidal.μ Q L K := by
  have h := LaxBraided.braided (F := KFlat.ι C ⋙ Q) ⟨K, (kFlat_iff _).2 inferInstance⟩
    ⟨L, (kFlat_iff _).2 inferInstance⟩
  rw [KFlat.ι_comp_Q_μ, KFlat.ι_comp_Q_μ] at h
  exact h

/-- The localization functor from complexes to the derived category is lax braided, for the Koszul
braiding of the category of complexes. -/
instance instLaxBraidedQ : (Q (C := C)).LaxBraided where
  braided K L := by
    obtain ⟨K', p, _, _⟩ := exists_quasiIso_isKFlat_of_hasLeftResolutions K
    obtain ⟨L', q, _, _⟩ := exists_quasiIso_isKFlat_of_hasLeftResolutions L
    rw [← cancel_epi (Q.map p ⊗ₘ Q.map q), LaxMonoidal.μ_natural_assoc, ← Q.map_comp,
      BraidedCategory.braiding_naturality, Q.map_comp, reassoc_of% μ_Q_comp_braiding_of_isKFlat,
      BraidedCategory.braiding_naturality_assoc, LaxMonoidal.μ_natural]

variable (C) in
/-- The braiding of the derived category is the one of the derived tensor product. -/
theorem curriedBraidingNatIso_eq :
    BraidedCategory.curriedBraidingNatIso (DerivedCategory C) = derivedTensorBraiding C := by
  ext1
  refine Localization.natTrans₂_ext (KFlat.ι C ⋙ Q) (KFlat.ι C ⋙ Q) (KFlat.quasiIso C)
    (KFlat.quasiIso C) fun K L ↦ ?_
  rw [← cancel_mono (LaxMonoidal.μ Q L.obj K.obj)]
  exact (LaxBraided.braided K.obj L.obj).symm.trans
    (derivedTensorBraiding_hom_app_app_comp_counit K.obj L.obj).symm

/-- The tensor product of the derived category is additive in each variable. -/
instance : MonoidalPreadditive (DerivedCategory C) where
  whiskerLeft_zero := ((derivedTensor C).obj _).map_zero _ _
  zero_whiskerRight := ((derivedTensor C).flip.obj _).map_zero _ _
  whiskerLeft_add _ _ := ((derivedTensor C).obj _).map_add
  add_whiskerRight _ _ := ((derivedTensor C).flip.obj _).map_add

/-- If the tensor product of `C` is linear in each variable, then so is the one of the derived
category. -/
instance (R : Type*) [Ring R] [Linear R C] [MonoidalLinear R C] :
    MonoidalLinear R (DerivedCategory C) where
  whiskerLeft_smul _ _ _ r f := ((derivedTensor C).obj _).map_smul r f
  smul_whiskerRight r _ _ f _ := ((derivedTensor C).flip.obj _).map_smul r f

end DerivedCategory

end Braided

/-- If `C` is symmetric, then so is its derived category. -/
instance DerivedCategory.instSymmetricCategory [SymmetricCategory C] :
    SymmetricCategory (DerivedCategory C) :=
  Localization.Monoidal.symmetricCategoryOfIsLocalization (CochainComplex.KFlat.ι C ⋙ Q)
    (CochainComplex.KFlat.quasiIso C)
