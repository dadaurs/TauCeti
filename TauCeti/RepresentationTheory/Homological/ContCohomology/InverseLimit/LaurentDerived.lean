/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.AdicDerivedDecalage
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.LaurentAlternating

/-!
# Derived cyclotomic décalage of the Laurent tower

On the p-adic Laurent root tower, take the derived inverse limit of
continuous cochains with reduced coefficients. Its derived décalage
by a primitive p-th root minus one has the zero-differential integral
Koszul model, via integral projection and alternating evaluation.
-/

public noncomputable section

namespace TopRep

open CategoryTheory TauCeti

universe w z

variable {p : ℕ} [Fact p.Prime] (d : ℕ)
  {R : Type} [CommRing R] [t : TopologicalSpace R] [IsTopologicalRing R]
  {ζ : ℕ → R} (hR : t = (Ideal.span {(p : R)}).adicTopology)
  (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (hc : ∀ n, ζ (n + 1) ^ p = ζ n)
  [IsAdicComplete (Ideal.span {(p : R)}) R] [IsDomain R] [CharZero R] [T2Space R]
  {ξ : R} (hξ : IsPrimitiveRoot ξ p)
  [HasDerivedCategory.{w} (ModuleTower.{0} R)] [HasDerivedCategory.{z} (ModuleCat.{0} R)]

local notation "P" => Ideal.span {(p : R)}
local notation "A" => Ideal.extendedIdealCompletion P (AddMonoidAlgebra R (Fin d → ℤ))
local notation "X" => laurentTower (Fin d) hR hζ hc
local notation "hX" => continuous_laurentTower (Fin d) hR hζ hc
local notation "ha" => IsRegular.of_ne_zero
  (sub_ne_zero.mpr (IsPrimitiveRoot.ne_one hξ (Nat.Prime.one_lt (Fact.out : p.Prime))))
local notation "Q" => DerivedCategory.Q
local notation "η" => DerivedCategory.principalDecalage (ha)
local notation "E" => laurentTowerDecalage (Fin d) hR hζ hc hξ

/-- Derived décalage of the derived p-adic limit of the toric continuous complexes. -/
abbrev laurentDerivedDecalage := (η).obj (derivedAdicCochains P (X) rfl (hX))

omit [IsTopologicalRing R] [IsAdicComplete (Ideal.span {(p : R)}) R] [IsDomain R] [CharZero R]
  [T2Space R] [HasDerivedCategory (ModuleTower R)] [HasDerivedCategory (ModuleCat R)] in
/-- The completed Laurent representation is complete as a module for the base ideal. -/
theorem laurentTower_isAdicComplete : IsAdicComplete P (X).V :=
  Ideal.isAdicComplete_extendedIdealCompletion P (Submodule.fg_span_singleton _)

/-- The regular cochain model for the derived cyclotomic décalage. -/
def laurentDerivedModel :
    laurentDerivedDecalage d hR hζ hc hξ ≅ (Q).obj (E) := by
  have := laurentTower_isAdicComplete d hR hζ hc
  exact derivedAdicDecalageIso P (X) rfl (hX) (ha) (laurentTower_regular (Fin d) hR hζ hc hξ)

/-- Integral projection followed by signed evaluation computes the derived object. -/
def laurentDerivedAlternating :
    laurentDerivedDecalage d hR hζ hc hξ ≅ (Q).obj (zeroOperatorKoszul R (Fin d) A) := by
  have : IsIso ((Q).map (laurentAlternating d hR hζ hc hξ)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (quasiIso_laurentAlternating d hR hζ hc hξ)
  exact laurentDerivedModel d hR hζ hc hξ ≪≫ asIso ((Q).map (laurentAlternating d hR hζ hc hξ))

local notation "H" => DerivedCategory.homologyFunctor (ModuleCat R)

/-- The derived cohomology modules are the integral exterior forms. -/
def laurentDerivedForms (q : ℕ) :
    ((H) (q : ℤ)).obj (laurentDerivedDecalage d hR hζ hc hξ) ≅
      ModuleCat.of R ((⋀[R]^q (Fin d → R)) →ₗ[R] A) :=
  ((H) (q : ℤ)).mapIso (laurentDerivedAlternating d hR hζ hc hξ) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) (q : ℤ)).app _ ≪≫
    zeroOperatorExterior (Pi.basisFun R (Fin d)) q

@[reassoc]
theorem laurentDerivedForms_hom (q : ℕ) :
    (laurentDerivedForms d hR hζ hc hξ q).hom =
      ((H) (q : ℤ)).map (laurentDerivedModel d hR hζ hc hξ).hom ≫
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) (q : ℤ)).hom.app (E) ≫
        (laurentTowerForms d hR hζ hc hξ q).hom := by
  have h := (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) (q : ℤ)).hom.naturality
    (laurentAlternating d hR hζ hc hξ)
  simp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map] at h
  simp only [laurentDerivedForms, laurentDerivedAlternating, Iso.trans_hom, Functor.mapIso_hom,
    asIso_hom, Functor.map_comp, Iso.app_hom, Category.assoc]
  rw [← Category.assoc ((H) (q : ℤ) |>.map ((Q).map _)), h, Category.assoc]
  rw [laurentTowerForms_hom]

end TopRep
