/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DoldKan.DoldPuppe.DerivedComparison
public import TauCeti.AlgebraicTopology.DoldKan.Projective.WeakEquivalences
public import TauCeti.AlgebraicTopology.DoldKan.Retract

/-!
# Computing Dold–Puppe functors on simplicial projective resolutions

Suppose the alternating face complex of a degreewise projective simplicial object
represents a connective derived object. The normalized complex is a projective
representative of the same object. Applying the Dold–Kan unit after the resolution
comparison identifies the derived value with the alternating face complex of
the levelwise values. This comparison is natural in maps of simplicial resolutions.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Idempotents.DoldKan AlgebraicTopology
open DerivedCategory DerivedCategory.Connective
open scoped Simplicial

namespace DerivedCategory.Connective

variable {C D : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  [Category* D] [Abelian D] [HasDerivedCategory D]
  {X Y : Connective C} {S T : SimplicialObject C}
  [∀ i, Projective (S _⦋i⦌)] [∀ i, Projective (T _⦋i⦌)]
  (e : (ofChains C).obj ((alternatingFaceMapComplex C).obj S) ≅ X.obj)
  (e' : (ofChains C).obj ((alternatingFaceMapComplex C).obj T) ≅ Y.obj)

/-- Normalize a simplicial projective representative. -/
@[expose]
def ofSimplicial : Resolution X where
  complex := N.obj S
  projective _ := inferInstance
  iso := (homotopyEquivNAlternatingFaceMapComplex S).ofChainsIso ≪≫ e

variable [EnoughProjectives C] (F : C ⥤ D)

/-- Any simplicial projective resolution computes the Dold–Puppe derived functor. -/
def simplicialResolutionIso :
    F.connectiveDoldPuppe.obj X ≅ (ofChains D).obj ((alternatingFaceMapComplex D).obj (S ⋙ F)) :=
  (ofSimplicial e).doldPuppeIso F ≪≫
    (ofChains D).mapIso ((alternatingFaceMapComplex D).mapIso
      (((SimplicialObject.whiskering C D).obj F).mapIso ((ε (C := C)).symm.app S)))

omit [EnoughProjectives C] in
lemma ofSimplicial_map (f : X ⟶ Y) (g : S ⟶ T)
    (h : (ofChains C).map ((alternatingFaceMapComplex C).map g) ≫ e'.hom = e.hom ≫ f.hom) :
    (ofSimplicial e).map (ofSimplicial e') F f =
      (ofChains D).map (F.doldPuppeFunctor.map (N.map g)) := by
  unfold Resolution.map
  apply Resolution.map_eq
  rw [Resolution.ofChains_map_lift, ← cancel_mono (ofSimplicial e').iso.hom]
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [ofSimplicial, HomotopyEquiv.ofChainsIso, homotopyEquivNAlternatingFaceMapComplex_hom]
  change ((ofChains C).map (inclusionN.app S) ≫ e.hom) ≫ f.hom =
    (ofChains C).map (N.map g) ≫ (ofChains C).map (inclusionN.app T) ≫ e'.hom
  rw [Category.assoc, ← h, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, inclusionN.naturality]

/-- Maps of simplicial representatives compute the derived maps, even for non-additive
functors. -/
@[reassoc]
lemma simplicialResolutionIso_hom_naturality (f : X ⟶ Y) (g : S ⟶ T)
    (h : (ofChains C).map ((alternatingFaceMapComplex C).map g) ≫ e'.hom = e.hom ≫ f.hom) :
    F.connectiveDoldPuppe.map f ≫ (simplicialResolutionIso e' F).hom =
      (simplicialResolutionIso e F).hom ≫
        (ofChains D).map ((alternatingFaceMapComplex D).map (Functor.whiskerRight g F)) := by
  have hε : Γ.map (N.map g) ≫ (ε (C := C)).inv.app T = (ε (C := C)).inv.app S ≫ g :=
    (ε (C := C)).inv.naturality g
  unfold simplicialResolutionIso
  simp only [Iso.trans_hom]
  rw [Resolution.doldPuppeIso_hom_naturality_assoc (ofSimplicial e),
    ofSimplicial_map e e' F f g h, Category.assoc, Functor.doldPuppeFunctor_map]
  congr 1
  let W := (SimplicialObject.whiskering C D).obj F
  let A := alternatingFaceMapComplex D
  let B := ofChains D
  change B.map (A.map (W.map (Γ.map (N.map g)))) ≫ B.map (A.map (W.map (ε.inv.app T))) =
    B.map (A.map (W.map (ε.inv.app S))) ≫ B.map (A.map (W.map g))
  rw [← B.map_comp, ← B.map_comp, ← A.map_comp, ← A.map_comp, ← W.map_comp, ← W.map_comp, hε]

end DerivedCategory.Connective
