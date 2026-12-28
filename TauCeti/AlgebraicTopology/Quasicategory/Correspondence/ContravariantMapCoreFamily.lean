/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMapCore
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.HorizontalEdges

/-!
# The core of the correspondence category represents twisted families

The maximal subgroupoid of Corr(C,E) represents the functor taking
a simplicial set X to diagrams on its right twisted arrows valued in
the maximal subgroupoid of C. Both admissibility and cartesianness
hold automatically for such families. We establish naturality in
the parameter and in morphisms of geometric setups.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.corr

variable {X Y C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
  {E : Set (C _⦋1⦌)} {F : Set (D _⦋1⦌)}
  (hE : IsGeometricSetup C E) (hF : IsGeometricSetup D F)

include hE in
lemma isAdmissible_of_range_le_core {g : twistedArrow.obj X ⟶ C}
    (hg : Subcomplex.range g ≤ C.core) : IsAdmissible E g := by
  have h := (isAdmissible_core_iff g).mpr fun w _ ↦ (range_le_core_iff g).mp hg w
  exact fun n x ↦ ⟨fun a j ha ↦ hE.core_obj_subset ((h n x).mem a j ha), (h n x).cartesian⟩

/-- All twisted families with values in the core correspond to
families of invertible spans. -/
def coreFamilyEquiv (X : SSet.{u}) :
    (X ⟶ (corr C E).core) ≃ (twistedArrow.obj X ⟶ C.core) where
  toFun p := Subcomplex.lift (toTwistedArrow (p ≫ (corr C E).core.ι))
    ((range_le_core_iff_toTwistedArrow hE _).mp
      ((Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le))
  invFun g := Subcomplex.lift (ofTwistedArrow (g ≫ C.core.ι)
    (isAdmissible_of_range_le_core hE
      ((Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le))) (by
        rw [range_le_core_iff_toTwistedArrow hE, toTwistedArrow_ofTwistedArrow]
        exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le)
  left_inv p := by
    apply (cancel_mono (corr C E).core.ι).mp
    simp only [Subcomplex.lift_ι, ofTwistedArrow_toTwistedArrow]
  right_inv g := by
    apply (cancel_mono C.core.ι).mp
    simp only [Subcomplex.lift_ι, toTwistedArrow_ofTwistedArrow]

@[reassoc (attr := simp)]
lemma coreFamilyEquiv_apply_ι (p : X ⟶ (corr C E).core) :
    coreFamilyEquiv hE X p ≫ C.core.ι = toTwistedArrow (p ≫ (corr C E).core.ι) := rfl

lemma coreFamilyEquiv_naturality (f : Y ⟶ X) (p : X ⟶ (corr C E).core) :
    coreFamilyEquiv hE Y (f ≫ p) = twistedArrow.map f ≫ coreFamilyEquiv hE X p := by
  rw [← cancel_mono C.core.ι, coreFamilyEquiv_apply_ι, Category.assoc, Category.assoc,
    coreFamilyEquiv_apply_ι, toTwistedArrow_precomp]

lemma coreFamilyEquiv_postcomp (p : X ⟶ (corr C E).core) {f : C ⟶ D}
    (hf : IsGeometricSetupHom E F f) :
    coreFamilyEquiv hF X (p ≫ core.map (map hf)) = coreFamilyEquiv hE X p ≫ core.map f := by
  rw [← cancel_mono D.core.ι, coreFamilyEquiv_apply_ι, Category.assoc, core.map_ι,
    ← Category.assoc, toTwistedArrow_postcomp, Category.assoc, core.map_ι,
    coreFamilyEquiv_apply_ι_assoc]

end SSet.corr
