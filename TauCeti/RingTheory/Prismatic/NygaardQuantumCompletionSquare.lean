/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardQuantumCompletionMap
public import TauCeti.RingTheory.Prismatic.NygaardQuantumCompletionModel
public import TauCeti.RingTheory.Prismatic.NygaardQuantumBaseChange
public import TauCeti.RingTheory.Prismatic.NygaardQuantumQuotientIso

-- Evaluate compatible systems of roots on the target.
import all TauCeti.RingTheory.Prismatic.NygaardQuantumBaseChange

/-!
# Completed coordinate rings in a square of prisms

The change of completed coefficients is induced by the base map.
In a square carrying compatible coordinate bases the reduced map
commutes with this coefficient change and preserves divided powers.
The square need only commute for these naturality statements.
-/

public noncomputable section

open Ideal AddMonoidAlgebra

universe v

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard Prismatic.Nygaard.Coordinate

variable {p : ℕ} [Fact p.Prime] {R S A B : Type v}
  [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [DeltaRing p R] [DeltaRing p S] [DeltaRing p A] [DeltaRing p B]
  {P₀ : Prism p R} {Q₀ : Prism p S} {P : Prism p A} {Q : Prism p B}
  (f : Hom P Q) {i : Hom P₀ P} {j : Hom Q₀ Q} {k : Hom P₀ Q₀}
  (h : f.toRingHom.comp i.toRingHom = j.toRingHom.comp k.toRingHom)
  (d : P₀.Orientation)

local notation "δ" => d.map i
local notation "ε" => Orientation.map (d.map k) j
local notation "K" => (R ⧸ span (singleton d.gen))
local notation "K'" => (S ⧸ span (singleton (Orientation.gen (d.map k))))
local notation "L" => (A ⧸ span (singleton (Orientation.gen δ)))
local notation "L'" => (B ⧸ span (singleton (Orientation.gen ε)))
local notation "T" => AddMonoidAlgebra K (exponents p)
local notation "T'" => AddMonoidAlgebra K' (exponents p)
local notation "X" => span (singleton (variableOne p K))
local notation "X'" => span (singleton (variableOne p K'))
local notation "C" => AdicCompletion (span (singleton (p : T ⧸ X))) (T ⧸ X)
local notation "C'" => AdicCompletion (span (singleton (p : T' ⧸ X'))) (T' ⧸ X')
local notation "σ" => k.coordinateCoefficients d
local notation "τ" => mapCompletedQuotient p (σ)
local notation "F" => f.mapCoordinateReduction h d

/-- The two reductions use the given orientations on the vertical maps. -/
def mapCoordinateReduction : L →+* L' :=
  Ideal.quotientMap _ f.toRingHom (Ideal.map_le_iff_le_comap.mp (by
    have hh : f.toRingHom (δ).gen = (ε).gen := RingHom.congr_fun h d.gen
    rw [Ideal.map_span, Set.image_singleton, hh]))

theorem mapCoordinateReduction_mk (x : A) :
    F (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x) := by rfl

theorem map_coordinateEval (Y : Perfection A p) (a : T) :
    F (i.coordinateEval d Y a) =
      j.coordinateEval (d.map k) (mapRoots f.toRingHom Y)
        (AddMonoidAlgebra.mapRingHom _ (σ) a) := by
  rw [← sum_coeff_single a, Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun l _ ↦ ?_)
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (a.coeff l)
  have hh : f (i r) = j (k r) := RingHom.congr_fun h r
  rw [← hr, mapRingHom_single, coordinateEval_single, coordinateEval_single,
    coordinateCoefficients_mk, coordinateCoefficients_mk, coordinateCoefficients_mk,
    map_mul, mapCoordinateReduction_mk, mapCoordinateReduction_mk, hh, f.map_frobenius,
    value_mapRoots]
  rfl

variable [Algebra R A] [Algebra S B] {q : R} {q' : S}
  {Y : Perfection A p} {u : exponents p → A} {u' : exponents p → B}
  (b : i.QuantumBasis d q Y u)
  (c : j.QuantumBasis (d.map k) q' (mapRoots f.toRingHom Y) u')
  (hP : P.IsTransversal) (hQ : Q.IsTransversal)

theorem map_evalQuotient (a : T ⧸ X) :
    F (b.evalQuotient hP a) = c.evalQuotient hQ (mapVariableQuotient p (σ) a) := by
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [mapVariableQuotient_mk, QuantumBasis.evalQuotient_mk, QuantumBasis.evalQuotient_mk,
    map_coordinateEval]

theorem map_completedEval (a : C) :
    F (b.completedEval hP a) = c.completedEval hQ (τ a) := by
  let := QuantumBasis.complete_reduction hQ (ε)
  have e : (F).comp (b.completedEval hP) = (c.completedEval hQ).comp (τ) := by
    apply completedEvaluation_ext p
    intro t
    rw [RingHom.comp_apply, RingHom.comp_apply, mapCompletedQuotient_algebraMap,
      QuantumBasis.completedEval_algebraMap, QuantumBasis.completedEval_algebraMap,
      f.map_evalQuotient h d b c hP hQ]
  exact RingHom.congr_fun e a

variable {x : A} (hx : Y.val 0 ^ p = (d.map i).gen * x)

include h hx in
omit [Algebra R A] [Algebra S B] in
theorem map_divided_variable : (mapRoots f.toRingHom Y).val 0 ^ p = (ε).gen * f x := by
  have he : f (δ).gen = (ε).gen := RingHom.congr_fun h d.gen
  change f (Y.val 0) ^ p = _
  rw [← map_pow, hx, map_mul, he]

theorem map_dividedPower (n : ℕ) :
    F (b.dividedPower hP hx n) =
      c.dividedPower hQ (f.map_divided_variable h d hx) n := by
  apply (c.existsUnique_divided_power hQ (f.map_divided_variable h d hx) n).unique
  · rw [← map_natCast (F), ← map_mul, b.factorial_mul_dividedPower,
      mapCoordinateReduction_mk, map_pow]
  · exact c.factorial_mul_dividedPower hQ _ n

include h in
theorem map_firstQuotientEquiv (hR : DeltaRing.IsPerfect p R) (hS : DeltaRing.IsPerfect p S)
    (a : A ⧸ fil (DeltaRing.frobenius p A) P.ideal 1) :
    τ (b.firstQuotientEquiv hR hP a) =
      c.firstQuotientEquiv hS hQ
        (Ideal.quotientMap _ f.toRingHom
          (fil_le_comap_fil f.comp_frobenius f.map_ideal_le 1) a) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
  apply c.completedEval_injective hS hQ
  rw [← f.map_completedEval h d b c hP hQ, b.firstQuotientEquiv_mk,
    Ideal.quotientMap_mk, c.firstQuotientEquiv_mk, RingHom.comp_apply,
    mapCoordinateReduction_mk, RingHom.comp_apply, f.map_frobenius]
  rfl

end TauCeti.Prism.Hom
