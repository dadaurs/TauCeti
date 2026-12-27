/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CosimplicialObject.AlgebraReduction
public import TauCeti.RingTheory.Prismatic.Orientation.Map

/-!
# Hodge–Tate reduction of alternating cochains of prisms

Over an orientable prism, a map between cosimplicial algebras whose terms are
prisms over the base induces a quasi-isomorphism on cochains if and only if
it does so on the ordinary quotients by the base prism ideal. No choice of
generator or compatibility of the comparison map with delta is needed in the
statement. This is a comparison criterion for the cosimplicial models.
-/

public section

open CategoryTheory CommAlgCat HomologicalComplex

namespace TauCeti.Prism

universe u v

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A] (P : Prism p A)

/-- An algebra which can be made into a prism over the base. By rigidity
the target ideal is necessarily the extension of the base ideal. -/
def AdmitsPrismStructure (B : Type*) [CommRing B] [Algebra A B] : Prop :=
  ∃ (_ : DeltaRing p B) (Q : Prism p B),
    DeltaRing.IsDeltaMap p (algebraMap A B) ∧ P.ideal.map (algebraMap A B) ≤ Q.ideal

variable {P} {B : Type*} [CommRing B] [Algebra A B]

theorem AdmitsPrismStructure.isDerivedComplete (h : P.AdmitsPrismStructure B) :
    IsDerivedComplete P.ideal B := by
  obtain ⟨_, Q, hδ, h⟩ := h
  rw [← isDerivedComplete_map_iff (S := B), P.map_ideal_eq Q hδ h]
  exact Q.isDerivedComplete.of_le le_sup_right

theorem AdmitsPrismStructure.isSMulRegular (h : P.AdmitsPrismStructure B) (d : P.Orientation) :
    IsSMulRegular B d.gen := by
  obtain ⟨_, Q, hδ, h⟩ := h
  exact d.isSMulRegular_gen Q hδ h

variable {X Y : CosimplicialObject (CommAlgCat.{v} A)}
  (hP : P.IsOrientable)
  (hX : ∀ i, P.AdmitsPrismStructure (X.obj i))
  (hY : ∀ i, P.AdmitsPrismStructure (Y.obj i))
  (f : X ⟶ Y)

include hP hX in
/-- Projection to the Hodge–Tate quotient gives a short exact sequence
with kernel identified by multiplication by an orientation. -/
theorem exists_regularReduction_hodgeTate :
    ∃ d : P.Orientation,
      CochainComplex.IsRegularReduction d.gen (reduceCochains P.ideal X) := by
  obtain ⟨d⟩ := hP.nonempty_orientation
  refine ⟨d, ?_⟩
  rw [d.ideal_eq]
  exact isRegularReduction_reduceCochains _ fun i ↦ (hX i).isSMulRegular d

include hP hX hY

/-- Hodge–Tate comparison detects integral comparison for alternating cochains
of termwise prisms over an orientable base. -/
theorem quasiIso_iff_hodgeTateReduction :
    QuasiIso ((alternatingCochains A).map f) ↔
      QuasiIso ((alternatingCochains A).map (Functor.whiskerRight f (reduction P.ideal))) := by
  obtain ⟨d⟩ := hP.nonempty_orientation
  rw [d.ideal_eq]
  exact quasiIso_iff_reduction f d.gen
    (fun i ↦ d.ideal_eq ▸ (hX i).isDerivedComplete)
    (fun i ↦ d.ideal_eq ▸ (hY i).isDerivedComplete)
    (fun i ↦ (hX i).isSMulRegular d) (fun i ↦ (hY i).isSMulRegular d)

/-- Comparison may also be tested on any positive thickening of the
Hodge–Tate locus. -/
theorem quasiIso_iff_hodgeTateThickening (n : ℕ) :
    QuasiIso ((alternatingCochains A).map f) ↔
      QuasiIso ((alternatingCochains A).map
        (Functor.whiskerRight f (reduction (P.ideal ^ (n + 1))))) := by
  obtain ⟨d⟩ := hP.nonempty_orientation
  have hle : Ideal.span {d.gen ^ (n + 1)} ≤ P.ideal := by
    rw [← Ideal.span_singleton_pow, ← d.ideal_eq]
    exact Ideal.pow_le_self (Nat.succ_ne_zero _)
  rw [d.ideal_eq, Ideal.span_singleton_pow]
  exact quasiIso_iff_reduction f _
    (fun i ↦ (hX i).isDerivedComplete.of_le hle)
    (fun i ↦ (hY i).isDerivedComplete.of_le hle)
    (fun i ↦ ((hX i).isSMulRegular d).pow _) (fun i ↦ ((hY i).isSMulRegular d).pow _)

end TauCeti.Prism
