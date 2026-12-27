/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.LaurentCohomology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.PadicDivided
public import TauCeti.RingTheory.KoszulComplex.ZeroOperators

/-!
# Exterior cohomology of the completed Laurent root tower after décalage

The integral projection and the divided alternating comparison give a single
quasi-isomorphism from the toric continuous complex to a complex with zero differential.
-/

public noncomputable section

namespace TopRep

open CategoryTheory ComplexShape HomologicalComplex CochainComplex TauCeti
  TauCeti.IntegerLattice

variable {p : ℕ} [Fact p.Prime] (d : ℕ)
  {R : Type} [CommRing R] [t : TopologicalSpace R] [IsTopologicalRing R]
  {ζ : ℕ → R} (hR : t = (Ideal.span {(p : R)}).adicTopology)
  (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (hc : ∀ n, ζ (n + 1) ^ p = ζ n)
  [IsAdicComplete (Ideal.span {(p : R)}) R] [IsDomain R] [CharZero R] [T2Space R]
  {ξ : R} (hξ : IsPrimitiveRoot ξ p)

local notation "P" => Ideal.span {(p : R)}
local notation "A" => Ideal.extendedIdealCompletion P (AddMonoidAlgebra R (Fin d → ℤ))
local notation "X" => integralLaurent (Fin d) hR

omit [IsTopologicalRing R] [IsAdicComplete (Ideal.span {(p : R)}) R] [IsDomain R]
  [CharZero R] [T2Space R] in
private theorem integralDifference (a : R) (i : Fin d) :
    differences p d (X) i = a • (0 : Module.End R A) := by
  rw [smul_zero]
  ext x
  exact sub_eq_zero.mpr (integralLaurent_action (Fin d) hR _ x)

/-- Project to integral Laurent coefficients and evaluate on coordinate generators. -/
def laurentAlternating :
    laurentTowerDecalage (Fin d) hR hζ hc hξ ⟶ zeroOperatorKoszul R (Fin d) A :=
  continuousDecalageMap (continuous_laurentTower (Fin d) hR hζ hc)
      (continuous_integralLaurent (Fin d) hR) (laurentTower_regular (Fin d) hR hζ hc hξ)
      (integralLaurent_regular (Fin d) hR hξ) (laurentTowerProjection (Fin d) hR hζ hc) ≫
    continuousDividedMap p d (X) (continuous_integralLaurent (Fin d) hR)
      (integralLaurent_regular (Fin d) hR hξ)
      (fun _ ↦ 0) (fun _ _ _ ↦ Commute.zero_left _) (integralDifference d hR _)

theorem quasiIso_laurentAlternating : QuasiIso (laurentAlternating d hR hζ hc hξ) := by
  have : IsAdicComplete P A :=
    Ideal.isAdicComplete_extendedIdealCompletion P (Submodule.fg_span_singleton _)
  have : IsAdicComplete P (X).V := inferInstanceAs (IsAdicComplete P A)
  unfold laurentAlternating
  exact quasiIso_comp _ _ (hφ := (quasiIso_laurentTower (Fin d) hR hζ hc hξ).2)
    (hφ' := quasiIso_continuousDividedMap_adic p d (X) (continuous_integralLaurent (Fin d) hR)
      (integralLaurent_regular (Fin d) hR hξ) (fun _ ↦ 0)
      (fun _ _ _ ↦ Commute.zero_left _) (integralDifference d hR _) P
      (Ideal.le_radical (Ideal.subset_span (Set.mem_singleton _))) rfl)

/-- Cohomology of the continuous toric model in every integer degree. -/
def laurentTowerZeroOperators (n : ℤ) :
    (laurentTowerDecalage (Fin d) hR hζ hc hξ).homology n ≅
      (zeroOperatorKoszul R (Fin d) A).homology n :=
  have := quasiIso_laurentAlternating d hR hζ hc hξ
  isoOfQuasiIsoAt (laurentAlternating d hR hζ hc hξ) n

theorem laurentTowerZeroOperators_hom (n : ℤ) :
    (laurentTowerZeroOperators d hR hζ hc hξ n).hom =
      homologyMap (laurentAlternating d hR hζ hc hξ) n := (rfl)

/-- The degree q module is the module of exterior forms on the coordinate lattice
with values in the completed ordinary Laurent ring. -/
def laurentTowerForms (q : ℕ) :
    (laurentTowerDecalage (Fin d) hR hζ hc hξ).homology (q : ℤ) ≅
      ModuleCat.of R ((⋀[R]^q (Fin d → R)) →ₗ[R] A) :=
  laurentTowerZeroOperators d hR hζ hc hξ q ≪≫
    zeroOperatorExterior (Pi.basisFun R (Fin d)) q

theorem laurentTowerForms_hom (q : ℕ) :
    (laurentTowerForms d hR hζ hc hξ q).hom =
      homologyMap (laurentAlternating d hR hζ hc hξ) (q : ℤ) ≫
        (zeroOperatorExterior (Pi.basisFun R (Fin d)) q).hom := by
  rw [laurentTowerForms, Iso.trans_hom, laurentTowerZeroOperators_hom]

local notation "T" => laurentTower (Fin d) hR hζ hc
local notation "U" => continuousInhomogeneousCochains (T) (continuous_laurentTower (Fin d) hR hζ hc)

omit [T2Space R] in
/-- Evaluation on a representative is alternating evaluation followed by taking
the integral Laurent coefficients. -/
theorem laurentAlternating_apply (n : ℕ)
    (x : (laurentTowerDecalage (Fin d) hR hζ hc hξ).X (n : ℤ)) (J : Finset (Fin d)) :
    ((laurentAlternating d hR hζ hc hξ).f (n : ℤ) x).val J =
      (laurentTowerProjection (Fin d) hR hζ hc).hom
        (alternatingEval (padicDirection p d) n
          (((U).extendXIso embeddingUpNat (i := n) rfl).hom x.val) J) := by
  unfold laurentAlternating
  erw [comp_f, ModuleCat.comp_apply, continuousDividedMap_apply, principalDecalageMap_f_apply,
    extendMap_f _ embeddingUpNat (i := n) (i' := (n : ℤ)) rfl]
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  let y := ((U).extendXIso embeddingUpNat (i := n) rfl).hom x.val
  let u := laurentTowerProjection (Fin d) hR hζ hc
  let f := continuousInhomogeneousCochainsMap (T) (X) (.id _) u
    (continuous_laurentTower (Fin d) hR hζ hc) (continuous_integralLaurent (Fin d) hR)
  have e : ⇑((f.f n).hom y) = fun t ↦ u.hom (y t) :=
    funext (continuousInhomogeneousCochainsMap_f_apply (.id _) u
      (continuous_laurentTower (Fin d) hR hζ hc) (continuous_integralLaurent (Fin d) hR) n y)
  erw [e]
  exact alternatingEval_map _ u.hom y J

local notation "E" => laurentTowerDecalage (Fin d) hR hζ hc hξ

/-- The basis coordinates of the exterior form of a cohomology class are given
by the signed sums on a cycle, projected to integral Laurent coefficients. -/
theorem laurentTowerForms_apply (q : ℕ) (x : (E).cycles (q : ℤ))
    (s : Set.powersetCard (Fin d) q) :
    (laurentTowerForms d hR hζ hc hξ q).hom ((E).homologyπ (q : ℤ) x)
        (exteriorPower.ιMulti_family R q (Pi.basisFun R (Fin d)) s) =
      (laurentTowerProjection (Fin d) hR hζ hc).hom
        (alternatingEval (padicDirection p d) q
          (((U).extendXIso embeddingUpNat (i := q) rfl).hom
            ((E).iCycles (q : ℤ) x).val) s.val) := by
  let φ := laurentAlternating d hR hζ hc hξ
  have e := ConcreteCategory.congr_hom (homologyπ_naturality φ (q : ℤ)) x
  have e' := ConcreteCategory.congr_hom (cyclesMap_i φ (q : ℤ)) x
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at e e'
  unfold laurentTowerForms
  rw [Iso.trans_hom, ModuleCat.comp_apply, laurentTowerZeroOperators_hom]
  erw [e, zeroOperatorExterior_cycle, e']
  exact laurentAlternating_apply d hR hζ hc hξ q _ s.val

end TopRep
