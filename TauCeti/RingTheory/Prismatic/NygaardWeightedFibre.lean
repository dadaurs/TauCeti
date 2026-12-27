/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardFibreBaseChange
public import TauCeti.RingTheory.Prismatic.NygaardFlatFibreCriterion
public import TauCeti.RingTheory.Prismatic.NygaardResidueSpan

-- Evaluate the base coefficient map on representatives.
import all TauCeti.RingTheory.Prismatic.NygaardWeightPresentation

/-!
# The relatively flat fibre of a weighted presentation

On the side of the Nygaard ideals one reduces by `(p,e)`. On the
side of the divided images one reduces by `(p,d)`. The coefficient
map relating the two involves inverse Frobenius on the perfect base.
A basis of divided values over the residue ring gives relative
flatness of the reduced steps and their cokernels.
-/

public noncomputable section

open Ideal
open scoped Pointwise

universe v

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {R A : Type v} {ι : Type*} [CommRing R] [CommRing A]
  [DeltaRing p R] [DeltaRing p A] {P : Prism p R} {Q : Prism p A}
  (f : Hom P Q) (d : P.Orientation) (hR : DeltaRing.IsPerfect p R) {e : R}
  (he : DeltaRing.frobenius p R e = d.gen)

local notation "φ" => DeltaRing.frobenius p R
local notation "ψ" => DeltaRing.frobenius p A
local notation "I" => (span (singleton (p : R)) ⊔ P.ideal)
local notation "J" => (span (singleton (p : A)) ⊔ span (singleton (Orientation.gen (d.map f))))
local notation "H" => (span (singleton (p : A)) ⊔ span (singleton (f e)))

attribute [local instance] weightResidueAlgebra

include hR in
theorem weightCoefficient_surjective (P : Prism p R) :
    Function.Surjective (weightCoefficient P) := by
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := hR.bijective.surjective a
  exact ⟨b, rfl⟩

/-- Transport residue coefficients by inverse Frobenius before mapping
to the special fibre on the source side. -/
def weightFibreMap : R ⧸ I →+* A ⧸ H := by
  let σ := RingEquiv.ofBijective (φ) hR.bijective
  refine Ideal.quotientMap (H) (f.toRingHom.comp σ.symm.toRingHom) ?_
  intro x hx
  obtain ⟨a, rfl⟩ := σ.surjective x
  change f.toRingHom (σ.symm (σ a)) ∈ H
  rw [σ.symm_apply_apply]
  have ha : a ∈ RingHom.ker (weightCoefficient P) :=
    RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  rw [weightCoefficient_ker d hR he] at ha
  have h := Ideal.mem_map_of_mem f.toRingHom ha
  rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
    map_natCast] at h
  exact h

theorem weightFibreMap_apply (a : R) :
    f.weightFibreMap d hR he (weightCoefficient P a) = Ideal.Quotient.mk (H) (f a) := by
  let σ := RingEquiv.ofBijective (φ) hR.bijective
  rw [weightCoefficient, RingHom.comp_apply, weightFibreMap, Ideal.quotientMap_mk]
  change Ideal.Quotient.mk (H) (f (σ.symm (σ a))) = _
  rw [σ.symm_apply_apply]

variable [Algebra R A] {w : ι → ℕ} {u U : ι → A}

namespace WeightPresentation

variable {f d} (h : f.WeightPresentation d e w u U) (ht : Q.IsTransversal)

include h hR ht in
theorem residue (n : ℕ) :
    residueMap ψ (p : A) (d.map f).gen '' ((d.map f).dividedImage n :
      Set (twist ψ (A ⧸ span {(d.map f).gen}))) =
      (Submodule.span (R ⧸ I) ((fun a ↦ Ideal.Quotient.mk (J) (U a)) '' {a | w a ≤ n}) :
        Set (A ⧸ J)) :=
  residueMap_weighted (d.map f).isRegular (map_natCast _ _) (weightCoefficient P)
    (weightCoefficient_surjective hR P) h.coefficient h.image_preimage w u U h.diagonal n
    (h.spans hR ht n)

include h ht in
/-- Relative flatness of the whole divided filtration and the quotients
by its steps follows from spanning by the independent residue values. -/
theorem flatDividedFibre (hspan : Submodule.span (R ⧸ I)
    (Set.range (fun a ↦ Ideal.Quotient.mk (J) (U a))) = ⊤) :
    (d.map f).FlatDividedFibre (Ideal.Quotient.mk (H)) (f.weightFibreMap d hR h.preimage) := by
  let F := residueMap ψ (p : A) (d.map f).gen
  let V := twist ψ (A ⧸ span {(d.map f).gen})
  let W (n : ℕ) := Submodule.span (R ⧸ I)
    ((fun a ↦ Ideal.Quotient.mk (J) (U a)) '' {a | w a ≤ n})
  have he' : ψ (f e) = (d.map f).gen := (f.map_frobenius e).symm.trans (congrArg f h.preimage)
  have hl (a : R) (x : V) : F (f.toRingHom a • x) = weightCoefficient P a • F x := by
    rw [h.base]
    exact residueMap_smul (weightCoefficient P) h.coefficient a x
  have hm (n : ℕ) (x : V) (hx : x ∈ (d.map f).dividedImage n) : F x ∈ W n :=
    (h.residue hR ht n).le ⟨x, hx, rfl⟩
  have hn (n : ℕ) (y : A ⧸ J) (hy : y ∈ W n) :
      ∃ x ∈ (d.map f).dividedImage n, F x = y :=
    (h.residue hR ht n).ge hy
  have hreg := WeightPresentation.regular_cokernel hR d ht h
  refine ⟨hreg, fun n ↦ ?_, fun n ↦ ?_⟩
  · exact flatOnFibre_submodule f.toRingHom (weightCoefficient P)
      (weightCoefficient_surjective hR P) _ (f.weightFibreMap_apply d hR h.preimage)
      le_rfl ((d.map f).smul_twist_zero he') F (residueMap_zero_iff (map_natCast _ _)) hl
      _ _ (hm n) (hn n) (hreg n) (flat_span_image h.independent _)
  · exact flatOnFibre_quotient f.toRingHom (weightCoefficient P)
      (weightCoefficient_surjective hR P) _ (f.weightFibreMap_apply d hR h.preimage)
      le_rfl ((d.map f).smul_twist_zero he') F residueMap_surj
      (residueMap_zero_iff (map_natCast _ _)) hl _ _ (hm n) (hn n)
      (flat_quotient_span_image h.independent hspan _)

end WeightPresentation

end TauCeti.Prism.Hom
