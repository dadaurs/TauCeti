/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.BaseChange
public import TauCeti.Algebra.Category.CommAlgCat.BaseChange.Module
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# The simplicial pushout of a standard polynomial resolution

We form the levelwise algebra pushout `S ⊗[A] P•` and compare its augmentation with
the tensor product of the original resolution in the category of modules.
-/

public noncomputable section

open CategoryTheory SimplicialObject.Augmented AlgebraicTopology MonoidalCategory Limits

universe u

namespace CategoryTheory.SimplicialObject.Augmented

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- Whiskering an augmented simplicial object twice agrees with whiskering once by
the composite, including the maps to the augmentation point. -/
def whiskeringCompIso (P : SimplicialObject.Augmented C) (F : C ⥤ D) (G : D ⥤ E) :
    ((whiskering D E).obj G).obj (((whiskering C D).obj F).obj P) ≅
      ((whiskering C E).obj (F ⋙ G)).obj P := by
  refine Comma.isoMk (Iso.refl _) (Iso.refl _) ?_
  ext n
  change 𝟙 _ ≫ (G.map (F.map (P.hom.app n)) ≫ 𝟙 _) =
    (G.map (F.map (P.hom.app n) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _
  simp

end CategoryTheory.SimplicialObject.Augmented

namespace AlgebraicTopology.AlternatingFaceMapComplex

/-- Isomorphic augmented simplicial objects have quasi-isomorphic augmentations
simultaneously. -/
lemma quasiIso_ε_iff_of_iso {C : Type*} [Category* C] [Abelian C]
    {P Q : SimplicialObject.Augmented C} (e : P ≅ Q) :
    QuasiIso (ε.app P) ↔ QuasiIso (ε.app Q) := by
  rw [← quasiIso_iff_comp_right _ ((point ⋙ ChainComplex.single₀ C).map e.hom),
    ← ε.naturality, quasiIso_iff_comp_left]

end AlgebraicTopology.AlternatingFaceMapComplex

namespace CommAlgCat

variable {A : Type u} [CommRing A] (S : Type u) [CommRing S] [Algebra A S]
  (B : CommAlgCat.{u} A)

/-- The augmented simplicial `S`-algebra obtained by pushing out the standard
polynomial resolution along `A → S`. It is augmented to `S ⊗[A] B`. -/
abbrev polynomialPushout : SimplicialObject.Augmented (CommAlgCat.{u} S) :=
  ((whiskering _ _).obj (extendScalars A S)).obj ((polynomialAugmentedResolution A).obj B)

/-- The underlying augmented simplicial module of the polynomial pushout. -/
abbrev polynomialPushoutModule : SimplicialObject.Augmented (ModuleCat.{u} S) :=
  ((whiskering _ _).obj
    (forget₂ (CommAlgCat.{u} S) (AlgCat.{u} S) ⋙ forget₂ (AlgCat.{u} S) (ModuleCat.{u} S))).obj
    (polynomialPushout S B)

/-- On modules the algebra pushout agrees with extension of scalars simplicially. -/
def polynomialPushoutModuleIso :
    polynomialPushoutModule S B ≅
      ((whiskering _ _).obj (ModuleCat.extendScalars (algebraMap A S))).obj
        (polynomialModuleResolution B) :=
  whiskeringCompIso _ _ _ ≪≫
    (((whiskering _ _).mapIso (extendScalarsModuleIso A S).symm).app _) ≪≫
      (whiskeringCompIso _ _ _).symm

/-- After restriction to the ground ring the simplicial pushout is the degreewise
tensor product with the coefficient module `S`. -/
def restrictPolynomialPushoutModuleIso :
    ((whiskering _ _).obj (ModuleCat.restrictScalars (algebraMap A S))).obj
      (polynomialPushoutModule S B) ≅
    ((whiskering _ _).obj (tensorLeft
      ((ModuleCat.restrictScalars (algebraMap A S)).obj (𝟙_ (ModuleCat.{u} S))))).obj
        (polynomialModuleResolution B) :=
  ((whiskering _ _).obj (ModuleCat.restrictScalars (algebraMap A S))).mapIso
    (polynomialPushoutModuleIso S B) ≪≫
    whiskeringCompIso _ _ _ ≪≫
    ((whiskering _ _).mapIso
      (ModuleCat.extendScalarsCompRestrictScalarsIso (algebraMap A S))).app _

/-- The simplicial algebra pushout of the standard polynomial resolution resolves
the ordinary tensor product if and only if the higher Tor modules vanish. -/
theorem quasiIso_ε_polynomialPushoutModule_iff :
    QuasiIso (AlternatingFaceMapComplex.ε.app (polynomialPushoutModule S B)) ↔
      ∀ n : ℕ, IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj (ModuleCat.of A S)).obj
        (ModuleCat.of A B)) := by
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (ModuleCat.restrictScalars (algebraMap A S)),
    ← AlternatingFaceMapComplex.quasiIso_ε_whiskering_iff,
    AlternatingFaceMapComplex.quasiIso_ε_iff_of_iso (restrictPolynomialPushoutModuleIso S B)]
  refine (quasiIso_ε_tensor_polynomialModuleResolution_iff B _).trans ?_
  apply forall_congr'
  intro n
  let e := ((Tor (ModuleCat.{u} A) (n + 1)).mapIso
    (ModuleCat.restrictScalarsAlgebraMapIso (R := A) (S := S) S)).app (ModuleCat.of A B)
  exact ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

/-- Flat extension of scalars preserves the resolution property of the simplicial
polynomial algebra with its base-changed augmentation. -/
theorem quasiIso_ε_polynomialPushoutModule_of_flat [Module.Flat A S] :
    QuasiIso (AlternatingFaceMapComplex.ε.app (polynomialPushoutModule S B)) := by
  rw [AlternatingFaceMapComplex.quasiIso_ε_iff_of_iso (polynomialPushoutModuleIso S B),
    AlternatingFaceMapComplex.quasiIso_ε_whiskering_iff]
  have : QuasiIso (AlternatingFaceMapComplex.ε.app (polynomialModuleResolution B)) :=
    quasiIso_polynomialAugmentedResolution_ε B
  infer_instance

end CommAlgCat
