/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.DecalageChainMap
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.LaurentDecalage
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.PadicCoordinates
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.LaurentAlternating

/-!
# Cup products on the completed Laurent tower in alternating coordinates

The integral projection on classes is multiplicative. After projection
the action is trivial, so the formula in coordinates is an untwisted
shuffle in every bidegree.
-/

public noncomputable section

namespace TopRep

open CategoryTheory HomologicalComplex CochainComplex TauCeti TauCeti.IntegerLattice
  TauCeti.ExteriorAlgebra

variable {p : ℕ} [Fact p.Prime] (d : ℕ)
  {R : Type} [CommRing R] [t : TopologicalSpace R] [IsTopologicalRing R]
  {ζ : ℕ → R} (hR : t = (Ideal.span {(p : R)}).adicTopology)
  (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (hc : ∀ n, ζ (n + 1) ^ p = ζ n)
  [IsAdicComplete (Ideal.span {(p : R)}) R] [IsDomain R] [CharZero R] [T2Space R]
  {ξ : R} (hξ : IsPrimitiveRoot ξ p)

local notation "A" => Ideal.extendedIdealCompletion (Ideal.span {(p : R)})
  (AddMonoidAlgebra R (Fin d → ℤ))
local notation "hA" => continuous_integralLaurent (Fin d) hR
local notation "hB" => continuous_laurentTower (Fin d) hR hζ hc
local notation "ra" => integralLaurent_regular (Fin d) hR hξ
local notation "rb" => laurentTower_regular (Fin d) hR hζ hc hξ
local notation "E" => laurentTowerDecalage (Fin d) hR hζ hc hξ
local notation "π" => laurentTowerProjection (Fin d) hR hζ hc
local notation "e[" n "]" => laurentTowerDecalageIso (Fin d) hR hζ hc hξ n
local notation "ev" => classCoordinates p d hA ra (integralLaurent_action (Fin d) hR)
local notation "cup" =>
  TopPairing.decalageCup (laurentTowerPairing (Fin d) hR hζ hc) hB hB hB rb rb rb

/-- Coordinates of a tower class, extended by zero away from its degree. -/
def laurentCoordinates (q : ℕ) (x : (E).homology (q : ℤ)) : Finset (Fin d) → A :=
  (ev q (e[q].hom x)).val

local notation "coord" => laurentCoordinates d hR hζ hc hξ

theorem laurentCoordinates_cup (m n : ℕ)
    (x : (E).homology (m : ℤ)) (y : (E).homology (n : ℤ)) (J : Finset (Fin d)) :
    coord (m + n) (cup m n x y) J =
      ∑ T ∈ J.powerset, (∏ j ∈ J \ T, basisEraseSign j T) •
        (coord m x (J \ T) * coord n y T) := by
  unfold laurentCoordinates
  rw [laurentTowerDecalageIso_hom_cup]
  have h := classCoordinates_cup p d hA ra (integralLaurent_action (Fin d) hR)
    (integralLaurentPairing (Fin d) hR) hA hA ra ra
    (integralLaurent_action (Fin d) hR) (integralLaurent_action (Fin d) hR)
    m n (e[m].hom x) (e[n].hom y) J
  refine h.trans (Finset.sum_congr rfl fun T _ ↦ congrArg _ ?_)
  exact adicMulPairing_apply _ hR
    (1 : Multiplicative (Fin d → ℤ_[p]) →* (A →ₐ[R] A)) _ _

theorem laurentCoordinates_eq (q : ℕ) (x : (E).homology (q : ℤ))
    (s : Set.powersetCard (Fin d) q) :
    coord q x s.val = (laurentTowerForms d hR hζ hc hξ q).hom x
      (exteriorPower.ιMulti_family R q (Pi.basisFun R (Fin d)) s) := by
  obtain ⟨x, rfl⟩ := (E).moduleCat_homologyπ_surjective _ x
  unfold laurentCoordinates
  rw [laurentTowerForms_apply, laurentTowerDecalageIso_hom]
  let φ := continuousDecalageMap hB hA rb ra π
  have e := ConcreteCategory.congr_hom (homologyπ_naturality φ (q : ℤ)) x
  have e' := ConcreteCategory.congr_hom (cyclesMap_i φ (q : ℤ)) x
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at e e'
  erw [e, classCoordinates_cycle, e']
  have t := funext (TopPairing.decalageCoord_map hB rb hA ra π q ((E).iCycles q x))
  erw [t, decalageCoord_apply]
  exact alternatingEval_map _ (π).hom _ _

local notation "forms" => laurentTowerForms d hR hζ hc hξ
local notation "basis" => Pi.basisFun R (Fin d)

theorem laurentCoordinates_eq_exterior (q : ℕ) (x : (E).homology (q : ℤ)) :
    coord q x = ((koszulExteriorForm (basis) q).symm ((forms q).hom x)).val := by
  funext J
  by_cases h : J.card = q
  · let s : Set.powersetCard (Fin d) q := ⟨J, h⟩
    refine (laurentCoordinates_eq d hR hζ hc hξ q x s).trans ?_
    have e := koszulExteriorForm_apply (basis) q
      ((koszulExteriorForm (basis) q).symm ((forms q).hom x)) s
    rw [LinearEquiv.apply_symm_apply] at e
    exact e
  · have hx : coord q x ∈ koszulCochains R (Fin d) A q := by
      rw [← koszulCochainsInt_natCast]
      exact (ev q (e[q].hom x)).property
    exact (mem_koszulCochains.mp hx J h).trans
      (mem_koszulCochains.mp (Submodule.coe_mem _) J h).symm

/-- The cup product transported to exterior forms, evaluated on each basis wedge. -/
theorem laurentTowerForms_cup (m n : ℕ)
    (x : (E).homology (m : ℤ)) (y : (E).homology (n : ℤ))
    (s : Set.powersetCard (Fin d) (m + n)) :
    (forms (m + n)).hom (cup m n x y) (exteriorPower.ιMulti_family R (m + n) (basis) s) =
      ∑ T ∈ s.val.powerset, (∏ j ∈ s.val \ T, basisEraseSign j T) •
        (((koszulExteriorForm (basis) m).symm ((forms m).hom x)).val (s.val \ T) *
         ((koszulExteriorForm (basis) n).symm ((forms n).hom y)).val T) := by
  rw [← laurentCoordinates_eq, laurentCoordinates_cup]
  simp only [laurentCoordinates_eq_exterior]

end TopRep
