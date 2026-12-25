module

public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Map

public section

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

/-- The degreewise functor on complexes. -/
private abbrev mapC (K : CochainComplex C ℤ) : CochainComplex D ℤ :=
  (F.mapHomologicalComplex (.up ℤ)).obj K

private lemma ι_whiskerRight_mapCochainTensorIso (K L M : CochainComplex C ℤ) {p q r n j : ℤ}
    (h : p + q = n) (h' : n + r = j) :
    ιTensorObj (F.mapC K) (F.mapC L) p q n h ▷ (F.mapC M).X r ≫ ιTensorObj (F.mapC K ⊗ F.mapC L) (F.mapC M) n r j h' ≫
        ((F.mapCochainTensorIso K L).hom ▷ F.mapC M).f j ≫ (F.mapCochainTensorXIso (K ⊗ L) M j).hom =
      LaxMonoidal.μ F (K.X p) (L.X q) ▷ F.obj (M.X r) ≫ LaxMonoidal.μ F (K.X p ⊗ L.X q) (M.X r) ≫
        F.map (ιTensorObj K L p q n h ▷ M.X r ≫ ιTensorObj (K ⊗ L) M n r j h') := by
  rw [ι_whiskerRight_assoc, mapCochainTensorIso_hom_f, F.map_comp,
    ← LaxMonoidal.μ_natural_left_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  exact congr($(F.ι_mapCochainTensorXIso_hom K L p q n h) ▷ _ ≫
    $(F.ι_mapCochainTensorXIso_hom (K ⊗ L) M n r j h'))

private lemma ι_whiskerLeft_mapCochainTensorIso (K L M : CochainComplex C ℤ) {p q r n j : ℤ}
    (h : q + r = n) (h' : p + n = j) :
    (F.mapC K).X p ◁ ιTensorObj (F.mapC L) (F.mapC M) q r n h ≫ ιTensorObj (F.mapC K) (F.mapC L ⊗ F.mapC M) p n j h' ≫
        (F.mapC K ◁ (F.mapCochainTensorIso L M).hom).f j ≫ (F.mapCochainTensorXIso K (L ⊗ M) j).hom =
      F.obj (K.X p) ◁ LaxMonoidal.μ F (L.X q) (M.X r) ≫ LaxMonoidal.μ F (K.X p) (L.X q ⊗ M.X r) ≫
        F.map (K.X p ◁ ιTensorObj L M q r n h ≫ ιTensorObj K (L ⊗ M) p n j h') := by
  rw [ι_whiskerLeft_assoc, mapCochainTensorIso_hom_f, F.map_comp,
    ← LaxMonoidal.μ_natural_right_assoc]
  have h₁ := F.ι_mapCochainTensorXIso_hom K (L ⊗ M) p n j h'
  have h₂ := congr(F.obj (K.X p) ◁ $(F.ι_mapCochainTensorXIso_hom L M q r n h))
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp] at h₂
  exact congr(_ ≫ _ ≫ $h₁).trans ((reassoc_of% h₂) _)

/-- The cochain tensor comparison is compatible with the associators. -/
lemma mapCochainTensorIso_associativity (K L M : CochainComplex C ℤ) :
    (F.mapCochainTensorIso K L).hom ▷ (F.mapHomologicalComplex (.up ℤ)).obj M ≫ (F.mapCochainTensorIso (K ⊗ L) M).hom ≫
        (F.mapHomologicalComplex (.up ℤ)).map (α_ K L M).hom =
      (α_ _ _ _).hom ≫ (F.mapHomologicalComplex (.up ℤ)).obj K ◁ (F.mapCochainTensorIso L M).hom ≫
        (F.mapCochainTensorIso K (L ⊗ M)).hom := by
  ext j : 1
  refine mapBifunctor₁₂.hom_ext fun p q r (h : p + q + r = j) ↦ ?_
  refine (mapBifunctor₁₂.ι_eq_whiskerRight_assoc (F.mapC K) (F.mapC L) (F.mapC M) p q r _ j rfl h _).trans
    (Eq.trans ?_
      (mapBifunctor₁₂.ι_eq_whiskerRight_assoc (F.mapC K) (F.mapC L) (F.mapC M) p q r _ j rfl h _).symm)
  -- Both sides are the associativity of the tensor comparison of `F`, followed by the image of the
  -- inclusion of the summand of `K ⊗ (L ⊗ M)`.
  have hqr : p + (q + r) = j := by lia
  have hl := congr($(F.ι_whiskerRight_mapCochainTensorIso K L M rfl h) ≫
    F.map ((α_ K L M).hom.f j))
  have hr := congr((α_ _ _ _).hom ≫ $(F.ι_whiskerLeft_mapCochainTensorIso K L M rfl hqr))
  have ha := ι_ι_associator_hom K L M p q r _ _ j rfl rfl h hqr
  simp only [Category.assoc, ← F.map_comp] at hl
  refine Eq.trans ?_ (hl.trans (Eq.trans ?_ (hr.symm.trans ?_)))
  · simp only [comp_f, mapCochainTensorIso_hom_f]
    rfl
  · exact congr(_ ≫ _ ≫ F.map $ha).trans (by
      rw [F.map_comp, LaxMonoidal.associativity_assoc])
  · simp only [comp_f, mapCochainTensorIso_hom_f]
    exact (ι_ι_associator_hom_assoc (F.mapC K) (F.mapC L) (F.mapC M) p q r _ _ j rfl rfl h hqr
      _).symm

section Monoidal

variable [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ D, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]

/-- The functor on complexes. -/
instance monoidalMapCochainComplex : (F.mapHomologicalComplex (.up ℤ)).Monoidal :=
  .ofCoreMonoidal
    { εIso := F.mapCochainUnitIso
      μIso := F.mapCochainTensorIso
      μIso_hom_natural_left f L := by
        simpa using F.mapCochainTensorIso_hom_naturality f (𝟙 L)
      μIso_hom_natural_right K g := by
        simpa using F.mapCochainTensorIso_hom_naturality (𝟙 K) g
      associativity := F.mapCochainTensorIso_associativity
      left_unitality K := (F.mapCochainTensorIso_left_unitality K).symm
      right_unitality K := (F.mapCochainTensorIso_right_unitality K).symm }

lemma mapCochainComplex_ε : LaxMonoidal.ε (F.mapHomologicalComplex (.up ℤ)) = F.mapCochainUnitIso.hom := by
  rfl

lemma mapCochainComplex_μ (K L : CochainComplex C ℤ) :
    LaxMonoidal.μ (F.mapHomologicalComplex (.up ℤ)) K L = (F.mapCochainTensorIso K L).hom := by
  rfl

end Monoidal

end

end CategoryTheory.Functor
