/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Monoidal.Basic
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Shift
import TauCeti.Algebra.Homology.Bifunctor.Cone
import TauCeti.Algebra.Homology.Monoidal.KFlat.Shift

/-!
# The derived category as a tensor triangulated category

Let `C` be an abelian braided monoidal category such that the K-flat complexes form a left
derivability structure. The derived category of `C` has the monoidal structure of
`TauCeti/Algebra/Homology/Monoidal/KFlat/LeftDerivedTensor/Monoidal/Basic.lean`, given by the
derived tensor product. This file proves that it is compatible with the triangulated structure.

* The tensor product commutes with shifts in each variable. The isomorphisms are
  `TauCeti.derivedTensorShift₁Iso` and `TauCeti.derivedTensorShift₂Iso`. If both variables are
  shifted, by `m` and by `n`, then the two ways to compare `X⟦m⟧ ⊗ Y⟦n⟧` with a shift of `X ⊗ Y`
  differ by the sign `(-1) ^ (m * n)`. These are the laws of Mathlib's
  `CategoryTheory.Functor.CommShift₂Int`.
* The functors `X ⊗ -` and `- ⊗ X` are triangulated.
* The braiding `X ⊗ Y ≅ Y ⊗ X` commutes with shifts of `Y`.

The statements follow from the same statements for the total tensor product of complexes, which are
in Mathlib and in `TauCeti/Algebra/Homology/Monoidal/Tensor/Shift.lean`. The comparison
`Q K ⊗ Q L ⟶ Q (K ⊗ L)` transports them to the derived category, because it is an isomorphism if `K`
is K-flat.

## Main declarations

* `DerivedCategory.instCommShift₂IntCurriedTensor`: the compatibility with shifts. Its isomorphisms
  are given by `DerivedCategory.commShiftIso_tensorLeft` and
  `DerivedCategory.commShiftIso_tensorRight`.
* The instances `(tensorLeft X).IsTriangulated` and `(tensorRight X).IsTriangulated` for an object
  `X` of `DerivedCategory C`.
* The instance `NatTrans.CommShift` for the braiding `X ⊗ - ⟶ - ⊗ X` of an object `X` of
  `DerivedCategory C`.

## References

* The Stacks Project, More on Algebra, Section 15.60, Tags 06Y2 and 064M.
* J. Riou, `Mathlib/Algebra/Homology/BifunctorShift.lean`, for the signs of the shift isomorphisms
  of the total tensor product.
* Tau Ceti pull request #68245, from which the proof of the addition law for shifts of the second
  variable is taken, with its two auxiliary lemmas `commShiftIso_add_of_iso` and
  `derivedTensorShift₂Iso_comp_model`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex
open scoped MonoidalCategory

universe w

namespace DerivedCategory

open TauCeti Pretriangulated

/-- A family of shift comparisons satisfies the addition law if a natural isomorphism identifies it
with the shift comparisons of a functor that commutes with shifts. -/
private lemma commShiftIso_add_of_iso {C D A : Type*} [Category* C] [Category* D] [AddMonoid A]
    [HasShift C A] [HasShift D A] {F G : C ⥤ D} [F.CommShift A] (e : F ≅ G)
    (σ : ∀ a : A, shiftFunctor C a ⋙ G ≅ G ⋙ shiftFunctor D a)
    (h : ∀ a X, (F.commShiftIso a).hom.app X ≫ (e.hom.app X)⟦a⟧' =
      e.hom.app (X⟦a⟧) ≫ (σ a).hom.app X) (a b : A) :
    σ (a + b) = CommShift.isoAdd (σ a) (σ b) := by
  let := CommShift.ofIso e A
  have := CommShift.ofIso_compatibility e A
  have he (c : A) : σ c = G.commShiftIso c := by
    ext X
    rw [← cancel_epi (e.hom.app (X⟦c⟧)), ← h]
    exact NatTrans.shift_app_comm e.hom c X
  rw [he, he, he, commShiftIso_add]

section ShiftQ

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The comparison of shifts of the localization functor. -/
private abbrev shiftQ (K : CochainComplex C ℤ) (n : ℤ) : Q.obj (K⟦n⟧) ≅ (Q.obj K)⟦n⟧ :=
  (Q.commShiftIso n).app K

@[reassoc]
private lemma shiftQ_naturality {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) :
    (shiftQ K n).hom ≫ (Q.map f)⟦n⟧' = Q.map (f⟦n⟧') ≫ (shiftQ L n).hom :=
  ((Q.commShiftIso n).hom.naturality f).symm

end ShiftQ

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C] [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w} C]

local notation "E" => leftDerivedTensorObjIsoKFlatTensor (derivedTensor C) (derivedTensorCounit C)

/-- On a K-flat complex, the shift comparison in the second variable is the one of the localized
tensor functor `CochainComplex.kFlatTensor`. -/
private lemma derivedTensorShift₂Iso_comp_model (P : CochainComplex C ℤ) [P.IsKFlat] (n : ℤ) :
    (derivedTensorShift₂Iso C n).hom.app (Q.obj P) ≫ whiskerRight (E P).hom (shiftFunctor _ n) =
      whiskerLeft (shiftFunctor _ n) (E P).hom ≫ (P.kFlatTensor.commShiftIso n).hom := by
  refine Localization.natTrans_ext Q (quasiIso C (.up ℤ)) fun L ↦ ?_
  rw [← cancel_mono ((P.kFlatTensorModelIso.hom.app L)⟦n⟧')]
  simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, Category.assoc,
    ← Functor.map_comp, leftDerivedTensorObjIsoKFlatTensor_hom_app_Q_comp,
    CochainComplex.kFlatTensor_commShiftIso_hom_app_Q]
  -- Both the monoidal tensor and the value of `map₂CochainComplex` are `tensorObj P L`.
  simpa [← NatTrans.naturality_assoc] using!
    derivedTensorShift₂Iso_hom_app_app_comp_counit P L n

/-- `TauCeti.derivedTensorShift₂Iso` satisfies the coherence laws of `Functor.CommShift`. -/
@[instance_reducible]
private def commShiftObj (X : DerivedCategory C) :
    ((MonoidalCategory.curriedTensor (DerivedCategory C)).obj X).CommShift ℤ where
  commShiftIso n := (derivedTensorShift₂Iso C n).app X
  commShiftIso_zero := by
    ext Y
    -- The tensor product of `DerivedCategory C` is `derivedTensor C` by definition.
    exact (derivedTensorShift₂Iso_zero_hom_app_app X Y).trans
      (CommShift.isoZero_hom_app _ _ _).symm
  commShiftIso_add a b := by
    obtain ⟨P, _, ⟨i⟩⟩ := exists_isKFlat_Q_obj_iso X
    refine commShiftIso_add_of_iso ((E P).symm ≪≫ (derivedTensor C).mapIso i)
      (fun n ↦ (derivedTensorShift₂Iso C n).app X) (fun n Y ↦ ?_) a b
    have h := congr_app (derivedTensorShift₂Iso_comp_model P n) Y
    have hi := congr_app ((derivedTensorShift₂Iso C n).hom.naturality i.hom) Y
    dsimp at h hi
    rw [← cancel_epi ((E P).hom.app (Y⟦n⟧))]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, NatTrans.comp_app, Iso.app_hom,
      Category.assoc, Iso.hom_inv_id_app_assoc, ← reassoc_of% h, ← Functor.map_comp]
    simp [hi]

/-- `TauCeti.derivedTensorShift₁Iso` as a morphism of the monoidal category `DerivedCategory C`. -/
private abbrev shift₁ (X Y : DerivedCategory C) (n : ℤ) : X⟦n⟧ ⊗ Y ⟶ (X ⊗ Y)⟦n⟧ :=
  ((derivedTensorShift₁Iso C n).hom.app X).app Y

/-- `TauCeti.derivedTensorShift₂Iso` as a morphism of the monoidal category `DerivedCategory C`. -/
private abbrev shift₂ (X Y : DerivedCategory C) (n : ℤ) : X ⊗ Y⟦n⟧ ⟶ (X ⊗ Y)⟦n⟧ :=
  ((derivedTensorShift₂Iso C n).hom.app X).app Y

@[reassoc]
private lemma shift₁_naturality {X X' Y Y' : DerivedCategory C} (f : X ⟶ X') (g : Y ⟶ Y') (n : ℤ) :
    (f⟦n⟧' ⊗ₘ g) ≫ shift₁ X' Y' n = shift₁ X Y n ≫ (f ⊗ₘ g)⟦n⟧' := by
  have h₁ : f⟦n⟧' ▷ Y ≫ shift₁ X' Y n = shift₁ X Y n ≫ (f ▷ Y)⟦n⟧' :=
    NatTrans.congr_app ((derivedTensorShift₁Iso C n).hom.naturality f) Y
  have h₂ : X'⟦n⟧ ◁ g ≫ shift₁ X' Y' n = shift₁ X' Y n ≫ (X' ◁ g)⟦n⟧' :=
    ((derivedTensorShift₁Iso C n).hom.app X').naturality g
  rw [MonoidalCategory.tensorHom_def, Category.assoc, h₂, reassoc_of% h₁, ← Functor.map_comp,
    ← MonoidalCategory.tensorHom_def]

@[reassoc]
private lemma shift₂_naturality {X X' Y Y' : DerivedCategory C} (f : X ⟶ X') (g : Y ⟶ Y') (n : ℤ) :
    (f ⊗ₘ g⟦n⟧') ≫ shift₂ X' Y' n = shift₂ X Y n ≫ (f ⊗ₘ g)⟦n⟧' := by
  have h₁ : f ▷ Y⟦n⟧ ≫ shift₂ X' Y n = shift₂ X Y n ≫ (f ▷ Y)⟦n⟧' :=
    NatTrans.congr_app ((derivedTensorShift₂Iso C n).hom.naturality f) Y
  have h₂ : X' ◁ g⟦n⟧' ≫ shift₂ X' Y' n = shift₂ X' Y n ≫ (X' ◁ g)⟦n⟧' :=
    ((derivedTensorShift₂Iso C n).hom.app X').naturality g
  rw [MonoidalCategory.tensorHom_def, Category.assoc, h₂, reassoc_of% h₁, ← Functor.map_comp,
    ← MonoidalCategory.tensorHom_def]

/-- `CochainComplex.mapBifunctorShift₁Iso` as a morphism of the monoidal category of complexes. -/
private abbrev cochainShift₁ (K L : CochainComplex C ℤ) (n : ℤ) : K⟦n⟧ ⊗ L ⟶ (K ⊗ L)⟦n⟧ :=
  (CochainComplex.mapBifunctorShift₁Iso K L (MonoidalCategory.curriedTensor C) n).hom

/-- `CochainComplex.mapBifunctorShift₂Iso` as a morphism of the monoidal category of complexes. -/
private abbrev cochainShift₂ (K L : CochainComplex C ℤ) (n : ℤ) : K ⊗ L⟦n⟧ ⟶ (K ⊗ L)⟦n⟧ :=
  (CochainComplex.mapBifunctorShift₂Iso K L (MonoidalCategory.curriedTensor C) n).hom

/-- On complexes, the first shift isomorphism is the one of the total tensor product. -/
@[reassoc]
private lemma shift₁_comp_μ (K L : CochainComplex C ℤ) (n : ℤ) :
    shift₁ (Q.obj K) (Q.obj L) n ≫ (LaxMonoidal.μ Q K L)⟦n⟧' =
      ((shiftQ K n).inv ⊗ₘ 𝟙 (Q.obj L)) ≫ LaxMonoidal.μ Q (K⟦n⟧) L ≫
        Q.map (cochainShift₁ K L n) ≫ (shiftQ (K ⊗ L) n).hom := by
  rw [MonoidalCategory.tensorHom_id]
  exact derivedTensorShift₁Iso_hom_app_app_comp_counit K L n

/-- On complexes, the second shift isomorphism is the one of the total tensor product. -/
@[reassoc]
private lemma shift₂_comp_μ (K L : CochainComplex C ℤ) (n : ℤ) :
    shift₂ (Q.obj K) (Q.obj L) n ≫ (LaxMonoidal.μ Q K L)⟦n⟧' =
      (𝟙 (Q.obj K) ⊗ₘ (shiftQ L n).inv) ≫ LaxMonoidal.μ Q K (L⟦n⟧) ≫
        Q.map (cochainShift₂ K L n) ≫ (shiftQ (K ⊗ L) n).hom := by
  rw [MonoidalCategory.id_tensorHom]
  exact derivedTensorShift₂Iso_hom_app_app_comp_counit K L n

/-- On complexes, the braiding identifies the shift isomorphism of the second variable with the one
of the first variable. -/
private lemma shift₂_comp_braiding_of_isKFlat (K L : CochainComplex C ℤ) [K.IsKFlat] (n : ℤ) :
    shift₂ (Q.obj K) (Q.obj L) n ≫ (β_ (Q.obj K) (Q.obj L)).hom⟦n⟧' =
      (β_ (Q.obj K) ((Q.obj L)⟦n⟧)).hom ≫ shift₁ (Q.obj L) (Q.obj K) n := by
  have h : cochainShift₂ K L n ≫ (β_ K L).hom⟦n⟧' = (β_ K (L⟦n⟧)).hom ≫ cochainShift₁ L K n :=
    CochainComplex.mapBifunctorShift₂Iso_hom_comp_tensorBraiding_hom_shift K L n
  rw [← cancel_mono ((LaxMonoidal.μ Q L K)⟦n⟧'), Category.assoc, Category.assoc, shift₁_comp_μ,
    ← Functor.map_comp, ← LaxBraided.braided, Functor.map_comp, shift₂_comp_μ_assoc,
    ← BraidedCategory.braiding_naturality_assoc, ← LaxBraided.braided_assoc,
    ← Q.map_comp_assoc, ← h, shiftQ_naturality, Q.map_comp_assoc]

/-- The two ways to shift both factors of a tensor product of complexes differ by a sign. -/
private lemma shift₁_comp_shift₂_of_isKFlat (K L : CochainComplex C ℤ) [K.IsKFlat] (m n : ℤ) :
    shift₁ (Q.obj K) ((Q.obj L)⟦n⟧) m ≫ (shift₂ (Q.obj K) (Q.obj L) n)⟦m⟧' =
      (m * n).negOnePow • (shift₂ ((Q.obj K)⟦m⟧) (Q.obj L) n ≫ (shift₁ (Q.obj K) (Q.obj L) m)⟦n⟧' ≫
        (shiftFunctorComm _ m n).hom.app _) := by
  let p := ((shiftQ K m).inv ⊗ₘ (shiftQ L n).inv) ≫ LaxMonoidal.μ Q (K⟦m⟧) (L⟦n⟧)
  have hl : shift₂ ((Q.obj K)⟦m⟧) (Q.obj L) n ≫ (shift₁ (Q.obj K) (Q.obj L) m)⟦n⟧' ≫
      (LaxMonoidal.μ Q K L)⟦m⟧'⟦n⟧' =
      p ≫ Q.map (cochainShift₂ (K⟦m⟧) L n ≫ (cochainShift₁ K L m)⟦n⟧') ≫
        (shiftQ ((K ⊗ L)⟦m⟧) n).hom ≫ (shiftQ (K ⊗ L) m).hom⟦n⟧' := by
    rw [← Functor.map_comp, shift₁_comp_μ, Functor.map_comp, ← shift₂_naturality_assoc,
      Functor.map_comp, shift₂_comp_μ_assoc, Functor.map_comp, shiftQ_naturality_assoc,
      Q.map_comp_assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    simp [p]
  have hr : shift₁ (Q.obj K) ((Q.obj L)⟦n⟧) m ≫ (shift₂ (Q.obj K) (Q.obj L) n)⟦m⟧' ≫
      (LaxMonoidal.μ Q K L)⟦n⟧'⟦m⟧' =
      p ≫ Q.map (cochainShift₁ K (L⟦n⟧) m ≫ (cochainShift₂ K L n)⟦m⟧') ≫
        (shiftQ ((K ⊗ L)⟦n⟧) m).hom ≫ (shiftQ (K ⊗ L) n).hom⟦m⟧' := by
    rw [← Functor.map_comp, shift₂_comp_μ, Functor.map_comp, ← shift₁_naturality_assoc,
      Functor.map_comp, shift₁_comp_μ_assoc, Functor.map_comp, shiftQ_naturality_assoc,
      Q.map_comp_assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    simp [p]
  have hc : cochainShift₁ K (L⟦n⟧) m ≫ (cochainShift₂ K L n)⟦m⟧' =
      (m * n).negOnePow • ((cochainShift₂ (K⟦m⟧) L n ≫ (cochainShift₁ K L m)⟦n⟧') ≫
        (shiftFunctorComm _ m n).hom.app (K ⊗ L)) := by
    rw [Category.assoc]
    exact congr_arg Iso.hom
      (CochainComplex.mapBifunctorShift₁Iso_trans_mapBifunctorShift₂Iso K L _ m n)
  rw [← cancel_mono ((LaxMonoidal.μ Q K L)⟦n⟧'⟦m⟧'), Category.assoc, hr, hc,
    Units.smul_def, Units.smul_def, Preadditive.zsmul_comp, Q.map_zsmul, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul]
  congr 1
  have h₁ := (shiftFunctorComm (DerivedCategory C) m n).hom.naturality (LaxMonoidal.μ Q K L)
  dsimp at h₁
  simp only [Category.assoc, ← h₁, reassoc_of% hl, Q.map_comp, Q.map_shiftFunctorComm]
  simp [p, ← Functor.map_comp]

/-- The braiding identifies the shift isomorphism of the second variable with the one of the first
variable. -/
private lemma shift₂_comp_braiding (X Y : DerivedCategory C) (n : ℤ) :
    shift₂ X Y n ≫ (β_ X Y).hom⟦n⟧' = (β_ X (Y⟦n⟧)).hom ≫ shift₁ Y X n := by
  let L := CochainComplex.KFlat.ι C ⋙ Q
  let β := (BraidedCategory.curriedBraidingNatIso (DerivedCategory C)).hom
  let S := shiftFunctor (DerivedCategory C) n
  have h : (derivedTensorShift₂Iso C n).hom ≫ whiskerRight β ((whiskeringRight _ _ _).obj S) =
      whiskerRight β ((whiskeringLeft _ _ _).obj S) ≫
        (flipFunctor _ _ _).map (derivedTensorShift₁Iso C n).hom :=
    Localization.natTrans₂_ext L L (CochainComplex.KFlat.quasiIso C)
      (CochainComplex.KFlat.quasiIso C) fun K M ↦ shift₂_comp_braiding_of_isKFlat K.obj M.obj n
  exact congr_app (congr_app h X) Y

/-- The two ways to shift both factors of a tensor product differ by a sign. -/
private lemma shift₁_comp_shift₂ (X Y : DerivedCategory C) (m n : ℤ) :
    shift₁ X (Y⟦n⟧) m ≫ (shift₂ X Y n)⟦m⟧' = (m * n).negOnePow •
      (shift₂ (X⟦m⟧) Y n ≫ (shift₁ X Y m)⟦n⟧' ≫ (shiftFunctorComm _ m n).hom.app _) := by
  obtain ⟨K, _, ⟨e⟩⟩ := exists_isKFlat_Q_obj_iso X
  obtain ⟨L, _, ⟨f⟩⟩ := exists_isKFlat_Q_obj_iso Y
  have h := (shiftFunctorComm (DerivedCategory C) m n).hom.naturality (e.hom ⊗ₘ f.hom)
  dsimp at h
  rw [← cancel_epi (e.hom⟦m⟧' ⊗ₘ f.hom⟦n⟧'), shift₁_naturality_assoc, ← Functor.map_comp,
    shift₂_naturality, Functor.map_comp, reassoc_of% shift₁_comp_shift₂_of_isKFlat, Units.smul_def,
    Units.smul_def, Preadditive.comp_zsmul, Preadditive.zsmul_comp, shift₂_naturality_assoc,
    ← Functor.map_comp_assoc, shift₁_naturality, Functor.map_comp]
  simp only [Category.assoc, h]

/-- `TauCeti.derivedTensorShift₁Iso` satisfies the coherence laws of `Functor.CommShift`. -/
@[instance_reducible]
private def commShiftFlipObj (Y : DerivedCategory C) :
    ((MonoidalCategory.curriedTensor (DerivedCategory C)).flip.obj Y).CommShift ℤ where
  commShiftIso n := ((flipFunctor _ _ _).mapIso (derivedTensorShift₁Iso C n)).app Y
  commShiftIso_zero := by
    ext X
    -- The tensor product of `DerivedCategory C` is `derivedTensor C` by definition.
    exact (derivedTensorShift₁Iso_zero_hom_app_app X Y).trans (CommShift.isoZero_hom_app
      ((MonoidalCategory.curriedTensor (DerivedCategory C)).flip.obj Y) ℤ X).symm
  commShiftIso_add a b :=
    let := commShiftObj Y
    commShiftIso_add_of_iso ((BraidedCategory.curriedBraidingNatIso (DerivedCategory C)).app Y)
      (fun n ↦ ((flipFunctor _ _ _).mapIso (derivedTensorShift₁Iso C n)).app Y)
      (fun n X ↦ shift₂_comp_braiding Y X n) a b

attribute [local instance] commShiftObj commShiftFlipObj in
/-- The tensor product of the derived category commutes with shifts in each variable. The two ways
to shift both variables, by `m` and by `n`, differ by the sign `(-1) ^ (m * n)`. -/
-- The body is not exposed, because it refers to private definitions.
@[no_expose]
instance instCommShift₂IntCurriedTensor :
    (MonoidalCategory.curriedTensor (DerivedCategory C)).CommShift₂Int where
  commShiftObj X := commShiftObj X
  commShift_map f := ⟨fun n ↦ ((derivedTensorShift₂Iso C n).hom.naturality f).symm⟩
  commShiftFlipObj Y := commShiftFlipObj Y
  commShift_flip_map {X Y} f := ⟨fun n ↦ by
    ext Z
    exact (((derivedTensorShift₁Iso C n).hom.app Z).naturality f).symm⟩
  comm X Y m n := by
    refine (?_ : shift₂ (X⟦m⟧) Y n ≫ (shift₁ X Y m)⟦n⟧' = _).trans
      ((reassoc_of% (shift₁_comp_shift₂ X Y m n)) _).symm
    simp [smul_smul]

/-- The isomorphism `X ⊗ Y⟦n⟧ ≅ (X ⊗ Y)⟦n⟧` is `TauCeti.derivedTensorShift₂Iso`. -/
lemma commShiftIso_tensorLeft (X Y : DerivedCategory C) (n : ℤ) :
    ((MonoidalCategory.tensorLeft X).commShiftIso n).app Y =
      ((derivedTensorShift₂Iso C n).app X).app Y := (rfl)

/-- The isomorphism `X⟦n⟧ ⊗ Y ≅ (X ⊗ Y)⟦n⟧` is `TauCeti.derivedTensorShift₁Iso`. -/
lemma commShiftIso_tensorRight (X Y : DerivedCategory C) (n : ℤ) :
    ((MonoidalCategory.tensorRight Y).commShiftIso n).app X =
      ((derivedTensorShift₁Iso C n).app X).app Y := (rfl)

/-- The braiding `X ⊗ Y ≅ Y ⊗ X` commutes with shifts of `Y`. -/
instance (X : DerivedCategory C) :
    NatTrans.CommShift
      ((BraidedCategory.curriedBraidingNatIso (DerivedCategory C)).hom.app X) ℤ where
  shift_comm n := by
    ext Y
    exact shift₂_comp_braiding X Y n

/-- For a K-flat complex `P`, the functor `Q P ⊗ -` on the derived category is the total tensor
product with `P` on complexes. -/
private def tensorLeftIso (P : CochainComplex C ℤ) [P.IsKFlat] :
    Q ⋙ MonoidalCategory.tensorLeft (Q.obj P) ≅
      (MonoidalCategory.curriedTensor C).map₂CochainComplex.obj P ⋙ Q :=
  asIso (Functor.bifunctorCounit₁ (derivedTensorCounit C) P)

/-- `tensorLeftIso` is compatible with shifts, by the formula `shift₂_comp_μ`. -/
private instance (P : CochainComplex C ℤ) [P.IsKFlat] :
    NatTrans.CommShift (tensorLeftIso P).hom ℤ where
  shift_comm n := by
    ext L
    have h := shift₂_comp_μ P L n
    rw [MonoidalCategory.id_tensorHom] at h
    simp only [tensorLeftIso, asIso_hom, NatTrans.comp_app, whiskerRight_app, whiskerLeft_app,
      commShiftIso_comp_hom_app, bifunctorCounit₁_app, Category.assoc]
    exact congr(Q.obj P ◁ (shiftQ L n).hom ≫ $h).trans
      (MonoidalCategory.whiskerLeft_hom_inv_assoc _ _ _)

/-- The functor `X ⊗ -` on the derived category is triangulated. -/
instance (X : DerivedCategory C) : (MonoidalCategory.tensorLeft X).IsTriangulated := by
  obtain ⟨P, _, ⟨e⟩⟩ := exists_isKFlat_Q_obj_iso X
  have : NatTrans.CommShift ((MonoidalCategory.curriedTensor _).mapIso e).hom ℤ := by
    rw [Functor.mapIso_hom]
    infer_instance
  suffices (MonoidalCategory.tensorLeft (Q.obj P)).IsTriangulated from
    isTriangulated_of_iso ((MonoidalCategory.curriedTensor _).mapIso e)
  refine ⟨fun T hT ↦ ?_⟩
  obtain ⟨K, L, f, ⟨i⟩⟩ := (mem_distTriang_iff T).1 hT
  let F := (MonoidalCategory.curriedTensor C).map₂CochainComplex.obj P
  exact isomorphic_distinguished _ (mappingCone_triangle_distinguished (F.map f)) _
    ((MonoidalCategory.tensorLeft (Q.obj P)).mapTriangle.mapIso i ≪≫
      (mapTriangleCompIso Q _).symm.app _ ≪≫ (mapTriangleIso (tensorLeftIso P)).app _ ≪≫
      (mapTriangleCompIso F Q).app _ ≪≫
        Q.mapTriangle.mapIso ((MonoidalCategory.curriedTensor C).mapBifunctorTriangle₂Iso P f).symm)

/-- The functor `- ⊗ X` on the derived category is triangulated. -/
instance (X : DerivedCategory C) : (MonoidalCategory.tensorRight X).IsTriangulated :=
  have : NatTrans.CommShift
      ((BraidedCategory.curriedBraidingNatIso (DerivedCategory C)).app X).hom ℤ := by
    rw [Iso.app_hom]
    infer_instance
  isTriangulated_of_iso ((BraidedCategory.curriedBraidingNatIso (DerivedCategory C)).app X)

end DerivedCategory
