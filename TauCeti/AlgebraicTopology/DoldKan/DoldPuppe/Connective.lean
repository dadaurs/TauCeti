/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.AlgebraicTopology.DoldKan.DoldPuppe.Basic
import TauCeti.Algebra.Homology.CochainComplex.ProjectiveResolution
import TauCeti.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-!
# Dold–Puppe functors on the connective derived category

A projective representative of a connective complex is a chain complex of projectives
in nonnegative degrees. Extension along `ComplexShape.embeddingDownNat` puts its term
of degree `i` in cohomological degree `-i`. Such extensions are K-projective, so maps
out of them in the derived category lift to chain maps, uniquely up to homotopy.
The Dold–Puppe construction preserves this homotopy even for non-additive functors.
-/

public noncomputable section

open CategoryTheory ComplexShape

namespace DerivedCategory

variable (C : Type*) [Category* C] [Abelian C] [HasDerivedCategory C]

/-- The full subcategory of the derived category in cohomological degrees at most zero. -/
abbrev Connective := ((TStructure.t (C := C)).le 0).FullSubcategory

/-- Turn a nonnegative chain complex into a connective derived object. -/
abbrev ofChains : ChainComplex C ℕ ⥤ DerivedCategory C :=
  embeddingDownNat.extendFunctor C ⋙ Q

namespace Connective

variable {C}

/-- A choice of projective representative with its identification in the derived category. -/
structure Resolution (X : Connective C) where
  complex : ChainComplex C ℕ
  projective : ∀ n, Projective (complex.X n)
  iso : (ofChains C).obj complex ≅ X.obj

attribute [instance] Resolution.projective

instance (X : Connective C) [EnoughProjectives C] : Nonempty (Resolution X) := by
  obtain ⟨K, e, hK⟩ := X.property
  obtain ⟨P, π, hπ, hp, hP⟩ := CochainComplex.exists_quasiIso_projective K 0
  exact ⟨⟨P.restriction embeddingDownNat, fun n ↦ hp (embeddingDownNat.f n),
    (Q.mapIso (asIso (P.πStupidTrunc embeddingDownNat))).symm ≪≫
      asIso (Q.map π) ≪≫ e.symm⟩⟩

/-- The projective representative used in defining the derived functor. -/
def resolution [EnoughProjectives C] (X : Connective C) : Resolution X :=
  Classical.choice inferInstance

namespace Resolution

variable {X Y Z : Connective C} (P : Resolution X) (T : Resolution Y) (U : Resolution Z)

/-- Lift a morphism between connective objects to a map of their projective representatives. -/
def lift (f : X ⟶ Y) : P.complex ⟶ T.complex :=
  (embeddingDownNat.extendFunctor C).preimage
    ((CochainComplex.IsKProjective.Q_map_surjective
      (P.complex.extend embeddingDownNat) (T.complex.extend embeddingDownNat))
      (P.iso.hom ≫ f.hom ≫ T.iso.inv)).choose

lemma ofChains_map_lift (f : X ⟶ Y) :
    (ofChains C).map (P.lift T f) = P.iso.hom ≫ f.hom ≫ T.iso.inv := by
  unfold ofChains
  rw [lift, Functor.comp_map, Functor.map_preimage]
  exact ((CochainComplex.IsKProjective.Q_map_surjective
    (P.complex.extend embeddingDownNat) (T.complex.extend embeddingDownNat))
    (P.iso.hom ≫ f.hom ≫ T.iso.inv)).choose_spec

/-- Two lifts of a given morphism are chain homotopic. -/
def homotopyOfEq {f g : P.complex ⟶ T.complex}
    (h : (ofChains C).map f = (ofChains C).map g) : Homotopy f g := by
  apply Homotopy.ofExtend (e := embeddingDownNat)
  apply HomotopyCategory.homotopyOfEq
  apply (CochainComplex.IsKProjective.Qh_map_bijective
    (P.complex.extend embeddingDownNat) _).injective
  rw [← cancel_mono ((quotientCompQhIso C).hom.app (T.complex.extend embeddingDownNat)),
    quotientCompQhIso_hom_naturality, quotientCompQhIso_hom_naturality]
  exact congrArg (fun a ↦ (quotientCompQhIso C).hom.app _ ≫ a) h

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D] (F : C ⥤ D)

/-- Dold–Puppe images of lifts are independent of the lifting in the derived category. -/
lemma map_eq {f g : P.complex ⟶ T.complex} (h : (ofChains C).map f = (ofChains C).map g) :
    (ofChains D).map (F.doldPuppeFunctor.map f) =
      (ofChains D).map (F.doldPuppeFunctor.map g) :=
  Q_map_eq_of_homotopy D ((F.doldPuppeMapHomotopy (P.homotopyOfEq T h)).extend embeddingDownNat)

/-- Apply the Dold–Puppe construction to a lifted morphism. -/
@[expose]
def map (f : X ⟶ Y) : (ofChains D).obj (F.doldPuppeFunctor.obj P.complex) ⟶
    (ofChains D).obj (F.doldPuppeFunctor.obj T.complex) :=
  (ofChains D).map (F.doldPuppeFunctor.map (P.lift T f))

lemma map_id : P.map P F (𝟙 X) = 𝟙 _ := by
  rw [map, P.map_eq P F (g := 𝟙 _) (by rw [ofChains_map_lift]; simp)]
  simp

lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.map U F (f ≫ g) = P.map T F f ≫ T.map U F g := by
  rw [map, P.map_eq U F (g := P.lift T f ≫ T.lift U g)
    (by rw [ofChains_map_lift, Functor.map_comp, ofChains_map_lift, ofChains_map_lift]; simp),
    Functor.map_comp, Functor.map_comp]
  rfl

end Resolution

end Connective

end DerivedCategory

open DerivedCategory DerivedCategory.Connective

variable {C D : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  [EnoughProjectives C] [Category* D] [Abelian D] [HasDerivedCategory D]

/-- The Dold–Puppe left derived functor on the connective derived category. -/
@[expose]
def CategoryTheory.Functor.connectiveDoldPuppe (F : C ⥤ D) :
    Connective C ⥤ DerivedCategory D where
  obj X := (ofChains D).obj (F.doldPuppeFunctor.obj (resolution X).complex)
  map {X Y} f := (resolution X).map (resolution Y) F f
  map_id X := (resolution X).map_id F
  map_comp {X Y Z} f g := (resolution X).map_comp (resolution Y) (resolution Z) F f g

/-- The value of the derived functor is connective. -/
lemma CategoryTheory.Functor.isLE_connectiveDoldPuppe_obj (F : C ⥤ D) (X : Connective C) :
    (F.connectiveDoldPuppe.obj X).IsLE 0 :=
  ⟨(F.doldPuppeFunctor.obj (resolution X).complex).extend embeddingDownNat,
    Iso.refl _, inferInstance⟩

namespace DerivedCategory.Connective.Resolution

variable {X Y : Connective C} (P : Resolution X) (T : Resolution Y) (F : C ⥤ D)

/-- Compute the derived functor on any projective representative. -/
def doldPuppeIso : F.connectiveDoldPuppe.obj X ≅
    (ofChains D).obj (F.doldPuppeFunctor.obj P.complex) where
  hom := (resolution X).map P F (𝟙 X)
  inv := P.map (resolution X) F (𝟙 X)
  hom_inv_id := by erw [← map_comp, Category.id_comp, map_id]; rfl
  inv_hom_id := by erw [← map_comp, Category.id_comp, map_id]

/-- The comparison intertwines derived morphisms with maps of resolutions. -/
@[reassoc]
lemma doldPuppeIso_hom_naturality (f : X ⟶ Y) :
    F.connectiveDoldPuppe.map f ≫ (T.doldPuppeIso F).hom =
      (P.doldPuppeIso F).hom ≫ P.map T F f := by
  change (resolution X).map (resolution Y) F f ≫ (resolution Y).map T F (𝟙 Y) =
    (resolution X).map P F (𝟙 X) ≫ P.map T F f
  rw [← map_comp, ← map_comp, Category.id_comp, Category.comp_id]

end DerivedCategory.Connective.Resolution
