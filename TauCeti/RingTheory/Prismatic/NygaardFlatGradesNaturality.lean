/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardFlatGradesPowers
public import TauCeti.RingTheory.Prismatic.NygaardFiniteGrade
public import TauCeti.RingTheory.Prismatic.NygaardConjugateComparison

-- Read the construction of the reduction isomorphism to evaluate its H⁰ map.
import all TauCeti.RingTheory.Prismatic.NygaardFlatGradesPowers

/-!
# Naturality of finite reductions of completed base change

A comparison with a discrete target gives a comparison after reduction by
every power of a regular prime. When the finite tensors are already complete,
the resulting isomorphisms have the prescribed composites with the projections
from the uncompleted tensors. This characterization gives functoriality.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure
open scoped Pointwise

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (p : ℕ) {X X' : ModuleCat.{u} A} {Y Y' : ModuleCat.{u} B}
  (hx : IsSMulRegular X (p : A))

local notation "S" => singleFunctor (ModuleCat B) 0
local notation "M" n => ModuleCat.of A (QuotSMulTop ((p : A) ^ n) X)
local notation "N" n => ModuleCat.of B (QuotSMulTop ((p : B) ^ n) Y)

section

variable (F : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
  [F.CommShift ℤ] [F.IsTriangulated] [F.RightTExact t t]
  (c : (transport F).obj X ≅ (singleFunctor _ 0).obj Y)
  (hm : ((transport F).obj (.of A (QuotSMulTop (p : A) X))).IsGE 0)

/-- Compatibility with projection from the transported module before reduction. -/
theorem transportModPowIso_proj (n : ℕ) :
    (transport F).map (modAct X ((p : A) ^ n)) ≫
      (transportModPowIso F p hx (discreteH0 c) hm n).hom =
        c.hom ≫ (S).map (modAct Y ((p : B) ^ n)) := by
  have := isLE_transport F X
  apply (homAddEquivOfIsLE (N n)).injective
  rw [homAddEquivOfIsLE_comp, homAddEquivOfIsLE_apply, homAddEquivOfIsLE_apply,
    Functor.map_comp, Category.assoc]
  simp only [transportModPowIso, Iso.trans_hom, Functor.mapIso_hom,
    homologyFunctor_map_isoSingleFunctorHomology_hom_comp]
  ext z
  exact modPowH0Equiv_apply F p hx (discreteH0 c) n z

end

variable {f : A →+* B} {J : Ideal B} (hJ : J.FG)
  (c : (transport (derivedCompletedBaseChange J hJ f)).obj X ≅ (singleFunctor _ 0).obj Y)
  (hm : ((transport (derivedCompletedBaseChange J hJ f)).obj
    (.of A (QuotSMulTop (p : A) X))).IsGE 0)

local notation "D" => transport (derivedExtendScalars f)
local notation "U" => derivedCompletionUnit J hJ
local notation "T" => derivedCompletedBaseChange J hJ f

/-- Remove completion from a finite comparison using the completion unit. -/
def finiteExtensionIso (n : ℕ) [IsIso ((U).app ((D).obj (M n)))] :
    (D).obj (M n) ≅ (S).obj (N n) :=
  asIso ((U).app ((D).obj (M n))) ≪≫ transportModPowIso T p hx (discreteH0 c) hm n

local notation "E" => finiteExtensionIso p hx hJ c hm

/-- Characterize the finite comparison by its composite with reduction. -/
theorem finiteExtensionIso_proj (n : ℕ) [IsIso ((U).app ((D).obj (M n)))] :
    (D).map (modAct X ((p : A) ^ n)) ≫ (E n).hom =
      (U).app ((D).obj X) ≫ c.hom ≫ (S).map (modAct Y ((p : B) ^ n)) := by
  rw [finiteExtensionIso, Iso.trans_hom, asIso_hom, ← Category.assoc,
    ← transportModPowIso_proj p hx T c hm, ← Category.assoc ((U).app _)]
  exact congrArg (· ≫ (transportModPowIso T p hx (discreteH0 c) hm n).hom)
    ((U).naturality ((D).map (modAct X ((p : A) ^ n))))

/-- The finite comparisons commute with reduction to smaller powers. -/
theorem finiteExtensionIso_naturality {m n : ℕ} (h : m ≤ n)
    [IsIso ((U).app ((D).obj (M m)))] [IsIso ((U).app ((D).obj (M n)))] :
    (D).map (ModuleCat.ofHom (Submodule.factor
      (Submodule.smul_top_le_smul_top_of_dvd (pow_dvd_pow (p : A) h)))) ≫ (E m).hom =
    (E n).hom ≫ (S).map (ModuleCat.ofHom (Submodule.factor
      (Submodule.smul_top_le_smul_top_of_dvd (pow_dvd_pow (p : B) h)))) := by
  dsimp only [finiteExtensionIso, Iso.trans_hom, asIso_hom]
  rw [Category.assoc, ← transportModPowIso_naturality _ _ _ _ _ h, ← Category.assoc,
    ← Category.assoc]
  congr 1
  exact (U).naturality _

variable (hx' : IsSMulRegular X' (p : A))
  (c' : (transport (derivedCompletedBaseChange J hJ f)).obj X' ≅ (singleFunctor _ 0).obj Y')
  (hm' : ((transport (derivedCompletedBaseChange J hJ f)).obj
    (.of A (QuotSMulTop (p : A) X'))).IsGE 0)

/-- Compatibility with a morphism of completed comparisons, including
the transitions in a second independent quotient tower. -/
theorem finiteExtensionIso_map (u : X ⟶ X') (v : Y ⟶ Y')
    (hu : (transport T).map u ≫ c'.hom = c.hom ≫ (S).map v)
    (n : ℕ) [IsIso ((U).app ((D).obj (M n)))]
    [IsIso ((U).app ((D).obj (.of A (QuotSMulTop ((p : A) ^ n) X'))))] :
    (D).map (ModuleCat.ofHom (QuotSMulTop.map ((p : A) ^ n) u.hom)) ≫
      (finiteExtensionIso p hx' hJ c' hm' n).hom =
    (E n).hom ≫ (S).map (ModuleCat.ofHom (QuotSMulTop.map ((p : B) ^ n) v.hom)) := by
  have : (derivedExtendScalars f).RightTExact t t :=
    Functor.RightTExact.mk _ _ _ fun X hX ↦ isLE_derivedExtendScalars f X 0 hX
  have he : modAct X ((p : A) ^ n) ≫ ModuleCat.ofHom (QuotSMulTop.map ((p : A) ^ n) u.hom) =
      u ≫ modAct X' ((p : A) ^ n) := rfl
  apply transport_mkQ_ext (derivedExtendScalars f) ((p : A) ^ n • (⊤ : Submodule A X))
  change (D).map (modAct X ((p : A) ^ n)) ≫ _ =
    (D).map (modAct X ((p : A) ^ n)) ≫ _
  rw [← Category.assoc, ← Functor.map_comp, he, Functor.map_comp, Category.assoc,
    finiteExtensionIso_proj, ← Category.assoc ((D).map (modAct X _)), finiteExtensionIso_proj]
  have hh : (D).map u ≫ (U).app ((D).obj X') =
      (U).app ((D).obj X) ≫ (transport T).map u := (U).naturality _
  rw [← Category.assoc, hh, Category.assoc, ← Category.assoc ((transport T).map u),
    hu, Category.assoc, ← Functor.map_comp, Category.assoc, Category.assoc, ← Functor.map_comp]
  rfl

end TauCeti.Prismatic.Nygaard
