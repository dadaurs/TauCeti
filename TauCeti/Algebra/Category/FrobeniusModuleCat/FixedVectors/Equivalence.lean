/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.FixedVectors.Constant
public import TauCeti.Algebra.Category.FrobeniusModuleCat.FixedVectors.Finite
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Subcategory
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Descent equivalence on finite Frobenius modules

The comparison is an isomorphism on all finite modules in the complete local setting.
Faithful flatness over the fixed ring then identifies the unit of the adjunction too.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Function IsLocalRing

universe v u

namespace TauCeti.FrobeniusModuleCat

variable {A : Type v} [CommRing A] {O : Type u} [CommRing O] {φ : O →+* O}
  (c : A →+* O) (hc : ∀ a, φ (c a) = c a)

/-- Scalar extension from the constants on finite modules. -/
abbrev constantFG : (ModuleCat.isFG.{u} A).FullSubcategory ⥤ (isFG φ).FullSubcategory :=
  (isFG φ).lift ((ModuleCat.isFG A).ι ⋙ constant c hc) fun X ↦ by
    have : Module.Finite A X.obj := (ModuleCat.isFG_iff _).mp X.property
    exact isFG_iff.mpr (ModuleCat.finite_extendScalars_obj c X.obj)

variable [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  {p f : ℕ} [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0) (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f)
  (hinj : Injective c) (hfix : ∀ s, φ s = s → s ∈ c.range)

/-- Taking fixed vectors on finite modules. -/
abbrev fixedVectorsFG : (isFG φ).FullSubcategory ⥤ (ModuleCat.isFG.{u} A).FullSubcategory :=
  (ModuleCat.isFG A).lift ((isFG φ).ι ⋙ fixedVectors c hc) fun M ↦
    (ModuleCat.isFG_iff _).mpr (M.obj.finite_fixedVectors_of_finite h𝔪 hf hφ hc hinj hfix)

variable [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} φ)]

include h𝔪 hf hφ hinj hfix in
/-- The evaluation counit is an isomorphism on finite objects. -/
theorem isIso_constantCounit_app (M : FrobeniusModuleCat φ) [Module.Finite O M.carrier] :
    IsIso ((constantCounit c hc).app M) := by
  refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (forget φ) ?_ _
  rw [forget_map, constantCounit_app_hom_f]
  exact M.isIso_fixedVectorsComparison_of_finite h𝔪 hf hφ hc hinj hfix

include h𝔪 hf hφ hinj hfix in
/-- Under faithful flatness the unit is an isomorphism on finite modules. -/
theorem isIso_constantUnit_app (hflat : c.FaithfullyFlat) (X : ModuleCat.{u} A)
    [Module.Finite A X] : IsIso ((constantUnit c hc).app X) := by
  have : Module.Finite O ((constant c hc).obj X).carrier :=
    ModuleCat.finite_extendScalars_obj c X
  have hcmp := ((constant c hc).obj X).isIso_fixedVectorsComparison_of_finite h𝔪 hf hφ hc hinj hfix
  have h : IsIso ((ModuleCat.extendScalars c).map ((constantUnit c hc).app X)) := by
    have hs := map_constantUnit_comp_fixedVectorsComparison c hc X
    exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ (𝟙 ((ModuleCat.extendScalars c).obj X))
      hcmp (by infer_instance) hs
  let := c.toAlgebra
  have : Module.FaithfullyFlat A O := RingHom.faithfullyFlat_algebraMap_iff.mp hflat
  rw [ConcreteCategory.isIso_iff_bijective]
  apply (LinearMap.baseChange_bijective_iff (A := O) (f := ((constantUnit c hc).app X).hom)).mp
  exact ConcreteCategory.bijective_of_isIso
    ((ModuleCat.extendScalars c).map ((constantUnit c hc).app X))

/-- The adjunction restricted to finite modules. -/
abbrev finiteAdjunction :
    constantFG c hc ⊣ fixedVectorsFG c hc h𝔪 hf hφ hinj hfix :=
  (constantAdjunction c hc).restrictFullyFaithful
    (ModuleCat.isFG A).fullyFaithfulι (isFG φ).fullyFaithfulι (Iso.refl _) (Iso.refl _)

/-- Integral descent along a faithfully flat inclusion of the fixed ring.
The inverse functor takes Frobenius invariants. -/
@[expose] def finiteDescent (hflat : c.FaithfullyFlat) :
    (ModuleCat.isFG.{u} A).FullSubcategory ≌ (isFG φ).FullSubcategory := by
  let adj := finiteAdjunction c hc h𝔪 hf hφ hinj hfix
  have (X : (ModuleCat.isFG.{u} A).FullSubcategory) : IsIso (adj.unit.app X) := by
    have : Module.Finite A X.obj := (ModuleCat.isFG_iff _).mp X.property
    refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (ModuleCat.isFG A).ι ?_ _
    unfold adj finiteAdjunction
    rw [Adjunction.map_restrictFullyFaithful_unit_app]
    erw [constantAdjunction_unit, Iso.refl_hom, Iso.refl_hom, NatTrans.id_app, NatTrans.id_app,
      CategoryTheory.Functor.map_id, Category.comp_id]
    exact isIso_constantUnit_app c hc h𝔪 hf hφ hinj hfix hflat X.obj
  have (M : (isFG φ).FullSubcategory) : IsIso (adj.counit.app M) := by
    refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (isFG φ).ι ?_ _
    unfold adj finiteAdjunction
    rw [Adjunction.map_restrictFullyFaithful_counit_app]
    erw [constantAdjunction_counit, Iso.refl_inv, Iso.refl_inv, NatTrans.id_app, NatTrans.id_app,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
    exact isIso_constantCounit_app c hc h𝔪 hf hφ hinj hfix M.obj
  exact adj.toEquivalence

end TauCeti.FrobeniusModuleCat
