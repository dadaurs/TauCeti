/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardWeightClosure
public import TauCeti.RingTheory.Prismatic.NygaardGoodTransport

/-!
# Weighted presentations over perfect prisms

For a transversal prism over a perfect prism, a diagonal Frobenius
formula and two residue calculations determine the Nygaard filtration,
its divided image, and the saturation needed for completed base change.
The closed spans are explicit candidate steps. Identification with the
geometric conjugate filtration is a separate input.
-/

public noncomputable section

open Ideal
open scoped Pointwise

universe v

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {R A : Type v} {ι : Type*} [CommRing R] [CommRing A]
  [DeltaRing p R] [DeltaRing p A] {P : Prism p R} {Q : Prism p A}
  (f : Hom P Q) (d : P.Orientation)

local notation "φ" => DeltaRing.frobenius p R
local notation "ψ" => DeltaRing.frobenius p A
local notation "I" => (span (singleton (p : R)) ⊔ P.ideal)
local notation "J" => (span (singleton (p : A)) ⊔ span (singleton (Orientation.gen (d.map f))))

/-- The ordinary residue coefficient map, before applying the twist. -/
def weightResidueMap : R ⧸ I →+* A ⧸ J :=
  Ideal.quotientMap (J) f.toRingHom (Ideal.map_le_iff_le_comap.mp (by
    rw [f.map_completionIdeal, (d.map f).ideal_eq]))

/-- Frobenius on the base followed by reduction. -/
def weightCoefficient (P : Prism p R) : R →+* R ⧸ (span {(p : R)} ⊔ P.ideal) :=
  (Ideal.Quotient.mk _).comp (DeltaRing.frobenius p R)

theorem weightCoefficient_ker (hR : DeltaRing.IsPerfect p R) {e : R} (he : φ e = d.gen) :
    RingHom.ker (weightCoefficient P) = span {(p : R)} ⊔ span {e} := by
  have h : (span {(p : R)} ⊔ span {e}).map φ = I := by
    rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton,
      Set.image_singleton, map_natCast, he, d.ideal_eq]
  ext x
  rw [RingHom.mem_ker, weightCoefficient, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
    ← h, Ideal.mem_map_iff_of_surjective _ hR.bijective.surjective]
  exact ⟨fun ⟨y, hy, hy'⟩ ↦ hR.bijective.injective hy' ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

local instance weightResidueAlgebra : Algebra (R ⧸ I) (A ⧸ J) := (f.weightResidueMap d).toAlgebra

variable [Algebra R A] {e : R} {w : ι → ℕ} {u U : ι → A}

/-- Inputs on the ambient module. There is no hypothesis about the
filtration, the grades, or their images. -/
structure WeightPresentation (e : R) (w : ι → ℕ) (u U : ι → A) : Prop where
  base : f.toRingHom = algebraMap R A
  preimage : φ e = d.gen
  diagonal : ∀ a, (d.map f).gen ^ w a * U a = ψ (u a)
  independent : LinearIndependent (R ⧸ I) (fun a ↦ Ideal.Quotient.mk (J) (U a))
  generate : (⊤ : Submodule R A) ≤ Submodule.span R (Set.range u) ⊔
    (e • (⊤ : Submodule R A) ⊔ (p : R) • (⊤ : Submodule R A))

namespace WeightPresentation

variable {f d} (h : f.WeightPresentation d e w u U)

include h in
theorem coefficient (a : R) :
    algebraMap (R ⧸ I) (A ⧸ J) (weightCoefficient P a) =
      Ideal.Quotient.mk (J) (ψ (algebraMap R A a)) := by
  change f.weightResidueMap d (weightCoefficient P a) = _
  rw [weightResidueMap, weightCoefficient, RingHom.comp_apply, Ideal.quotientMap_mk,
    ← h.base]
  exact congrArg (Ideal.Quotient.mk (J)) (f.map_frobenius a)

include h in
theorem image_preimage : ψ (algebraMap R A e) = (d.map f).gen := by
  rw [← h.base]
  exact (f.map_frobenius e).symm.trans (congrArg f h.preimage)

variable (hR : DeltaRing.IsPerfect p R) (ht : Q.IsTransversal)

local notation "δ" => Orientation.gen (d.map f)
local notation "N" => fil ψ (span (singleton (δ)))

include h hR ht in
theorem spans (i : ℕ) :
    SpansStep R (filtration ψ (span {δ})) (p : A) i (weighted e w u i) :=
  spansStep_of_weightLift (d.map f).isRegular (map_natCast _ _)
    ((d.map f).dvd_of_transversal ht) h.image_preimage (map_natCast (algebraMap R A) p)
    w u U h.diagonal (weightCoefficient P) h.coefficient
    (weightCoefficient_ker d hR h.preimage).le h.independent h.generate i

include h hR ht in
theorem kernel : ModKernel ψ (p : A) (d.map f).isRegular (N) (fun _ ↦ le_rfl) :=
  modKernel_of_weightLift (d.map f).isRegular (map_natCast _ _)
    ((d.map f).dvd_of_transversal ht) h.image_preimage (map_natCast (algebraMap R A) p)
    w u U h.diagonal (weightCoefficient P) h.coefficient
    (weightCoefficient_ker d hR h.preimage).le h.independent h.generate

include h hR ht in
theorem boundedCokernel (n : ℕ) : (d.map f).BoundedCokernel n :=
  (d.map f).boundedCokernel_of_modKernel ht (N) (fun _ ↦ le_rfl)
    (h.kernel hR ht) fil_antitone fil_zero n

include h hR ht in
theorem ideal_formula (i : ℕ) :
    (fil ψ Q.ideal i).restrictScalars R =
      ⨅ n : ℕ, Submodule.span R (Set.range (weightLift e w u i)) ⊔
        ((span {(p : A)} ⊔ span {algebraMap R A e}) ^ n).restrictScalars R := by
  rw [(d.map f).ideal_eq]
  exact fil_eq_closed_weightLift (d.map f).isRegular (map_natCast _ _)
    ((d.map f).dvd_of_transversal ht) h.image_preimage (map_natCast (algebraMap R A) p)
    w u U h.diagonal (weightCoefficient P) h.coefficient
    (weightCoefficient_ker d hR h.preimage).le h.independent h.generate
    (Q.isDerivedComplete.of_le le_sup_left) i

include h hR ht in
theorem good :
    GoodForSteps (d.map f).isRegular (fil ψ Q.ideal)
      (fun i ↦ ⨅ n : ℕ, weightSpan ψ (δ) w U i ⊔
        (p : A) ^ n • (⊤ : Submodule A (twist ψ (A ⧸ span {δ})))) := by
  have hψ := Q.le_comap_frobenius
  rw [(d.map f).ideal_eq] at hψ ⊢
  exact goodForSteps_iff.mpr ⟨rfl, fun i ↦ range_of_weightLift (d.map f).isRegular
    (map_natCast _ _) ((d.map f).dvd_of_transversal ht) h.image_preimage
    (map_natCast (algebraMap R A) p) w u U h.diagonal (weightCoefficient P) h.coefficient
    (weightCoefficient_ker d hR h.preimage).le h.independent h.generate hψ
    (Q.isDerivedComplete.of_le le_sup_left) i⟩

end WeightPresentation

end TauCeti.Prism.Hom
