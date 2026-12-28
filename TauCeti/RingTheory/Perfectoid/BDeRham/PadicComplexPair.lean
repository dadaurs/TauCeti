/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.BKFFullyFaithful
public import TauCeti.RingTheory.Perfectoid.BDeRham.PadicComplex
import TauCeti.Topology.Algebra.Valued.NormedValued
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

/-!
# Fargues realization over the p-adic complex integers

For a primitive compatible system of roots of unity over the p-adic complex
integers, the fraction field of the tilt is algebraically closed and the
cyclotomic generator cuts out Fontaine's kernel. These give the lattice-pair
functor without any auxiliary choice of specialization or period generator.
-/

public section

noncomputable section

open CategoryTheory
open scoped BDeRham

namespace TauCeti.PadicComplexInt

open Perfectoid BKFModule

variable {p : ℕ} [Fact p.Prime] {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem)

/-- Fargues realization over the p-adic complex integers, using the fraction field
of the tilt for Witt specialization. -/
@[expose] def bkfPairFunctor :
    (BKFModule.isFree WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p (PreTilt 𝓞_ℂ_[p] p))).FullSubcategory ⥤
      BDeRhamLatticePair.{0} p 𝓞_ℂ_[p] :=
  let S := PreTilt 𝓞_ℂ_[p] p
  let k := FractionRing S
  letI : IsAlgClosed k := TauCeti.IsAbsolutelyIntegrallyClosed.isAlgClosed (A := S) k
  let h := (map_ne_one_iff _ (IsFractionRing.injective S k)).mpr hε.ne_one
  Perfectoid.bkfPairFunctor h (ker_fontaineTheta_eq_span_xi hε)

instance faithful_bkfPairFunctor : (bkfPairFunctor hε).Faithful := by
  unfold bkfPairFunctor
  infer_instance

/-- The underlying module functor is given by Frobenius invariants after Witt
specialization along the inclusion of the integral tilt into its fraction field. -/
theorem bkfPairFunctor_comp_forget :
    let S := PreTilt 𝓞_ℂ_[p] p
    let k := FractionRing S
    letI : IsAlgClosed k := TauCeti.IsAbsolutelyIntegrallyClosed.isAlgClosed (A := S) k
    let h := (map_ne_one_iff _ (IsFractionRing.injective S k)).mpr hε.ne_one
    let j := xiTildeWittMap p (algebraMap S k) h
    let hj := xiTildeWittMap_frobenius p (algebraMap S k) h
    bkfPairFunctor hε ⋙ LatticePair.forget =
      (BKFModule.isFree WittVector.frobenius (Localization.Away (xiTilde p ε))
        (p : WittVector p S)).ι ⋙ etaleRealization j hj := by
  rfl

instance full_bkfPairFunctor : (bkfPairFunctor hε).Full := by
  let S := PreTilt 𝓞_ℂ_[p] p
  let k := FractionRing S
  have : IsAlgClosed k := TauCeti.IsAbsolutelyIntegrallyClosed.isAlgClosed (A := S) k
  let h := (map_ne_one_iff _ (IsFractionRing.injective S k)).mpr hε.ne_one
  exact Perfectoid.full_bkfPairFunctor h (ker_fontaineTheta_eq_span_xi hε)
    (fun _ _ ↦ (_root_.PadicComplexInt.integers_normedFieldValuation
      (p := p)).exists_dvd_pow_of_not_isUnit) hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm

variable {M N : (BKFModule.isFree WittVector.frobenius (Localization.Away (xiTilde p ε))
  (p : WittVector p (PreTilt 𝓞_ℂ_[p] p))).FullSubcategory}

/-- A linear equivalence of étale realizations carrying one de Rham lattice
onto the other lifts to a unique isomorphism of the original BKF modules. -/
theorem existsUnique_bkfIso_of_map_eq
    (e : (bkfPairFunctor hε).obj M ≃ₗ[ℤ_[p]] (bkfPairFunctor hε).obj N)
    (he : ((bkfPairFunctor hε).obj M).lattice.map
      ((e.toLinearMap.baseChange (BDeRham 𝓞_ℂ_[p] p)).restrictScalars
        (BDeRhamPlus 𝓞_ℂ_[p] p)) =
      ((bkfPairFunctor hε).obj N).lattice) :
    ∃! u : M ≅ N, ((bkfPairFunctor hε).map u.hom).hom = e.toLinearMap := by
  let F := bkfPairFunctor hε
  let i := LatticePair.isoMk e (LatticePair.baseChange_mem_lattice_iff_of_map_eq e he)
  have hi : (F.map (F.preimageIso i).hom).hom = e.toLinearMap := by
    rw [CategoryTheory.Functor.preimageIso_hom, CategoryTheory.Functor.map_preimage]
    exact LatticePair.isoMk_hom_hom _ _
  exact ⟨F.preimageIso i, hi, fun u hu ↦ Iso.ext
    (F.map_injective (LatticePair.hom_ext (hu.trans hi.symm)))⟩

/-- A morphism is invertible exactly when the étale map is bijective and its
extension to the period field reflects lattice membership. -/
theorem isIso_iff_bkfPairFunctor (u : M ⟶ N) :
    let t := ((bkfPairFunctor hε).map u).hom
    IsIso u ↔ Function.Bijective t ∧
      ∀ x, t.baseChange (BDeRham 𝓞_ℂ_[p] p) x ∈ ((bkfPairFunctor hε).obj N).lattice →
        x ∈ ((bkfPairFunctor hε).obj M).lattice :=
  (isIso_iff_of_reflects_iso u (bkfPairFunctor hε)).symm.trans (LatticePair.isIso_iff _)

end TauCeti.PadicComplexInt
