/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardGradeFibre
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.SquareReduction
public import TauCeti.RingTheory.Prismatic.NygaardTransversalFibre
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Basic
import TauCeti.Algebra.Homology.BalancedTor.Commutative

-- Use the canonical coefficient action on the residue fibre.
import all TauCeti.RingTheory.Prismatic.NygaardWeightPresentation

/-!
# Nygaard base change from graded flatness on the residue fibre

For a completed square over perfect prisms it suffices to know
the image comparison and the flat residue grade conditions on the
source. No diagonal coordinates, flatness of the base change or
comparison with a proposed filtration on the target is required.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe w w' v u

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {R S A B : Type u}
  [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [DeltaRing p R] [DeltaRing p S] [DeltaRing p A] [DeltaRing p B]
  {P₀ : Prism p R} {Q₀ : Prism p S} {P : Prism p A} {Q : Prism p B}
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (f : Hom P Q) {i : Hom P₀ P} {j : Hom Q₀ Q} {k : Hom P₀ Q₀}
  (hR : DeltaRing.IsPerfect p R) (hS : DeltaRing.IsPerfect p S)
  {h : f.toRingHom.comp i.toRingHom = j.toRingHom.comp k.toRingHom}
  (hs : IsCompleteSquare (span {(p : A)} ⊔ P.ideal) h)
  (d : P₀.Orientation) (hP : P.IsTransversal) (hQ : Q.IsTransversal)

attribute [local instance] weightResidueAlgebra stepAlgebra

local notation "δ" => d.map i
local notation "ε" => Orientation.map (d.map i) f
local notation "φ" => DeltaRing.frobenius p A
local notation "ψ" => DeltaRing.frobenius p B
local notation "J" => (span (singleton (p : B)) ⊔ Q.ideal)
local notation "Z" => Functor.obj (ModuleCat.extendScalars (weightCoefficient P₀))
  (viaRing k.toRingHom)

variable {C : ℕ → Submodule A (twist (DeltaRing.frobenius p A) (A ⧸ span {(d.map i).gen}))}
  (a : i.ResidueGrades d C) (hc : ∀ n, (d.map i).dividedImage n = C n)

include hP hQ hs a in
/-- The ordinary fibre of the square models both derived tensors. -/
theorem discreteFibre_of_grades {e : R} (he : DeltaRing.frobenius p R e = d.gen) :
    DiscreteFibre f.toRingHom (Ideal.Quotient.mk (span {(p : A)} ⊔ span {i e}))
      (i.weightFibreMap d hR he) Z := by
  have he' : φ (i e) = (δ).gen := (i.map_frobenius e).symm.trans (congrArg i he)
  refine ⟨f.tor_preimage δ hP hQ he', ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have := a.flat_preimage hR he
    exact (ModuleCat.isZero_Tor_succ_of_flat (viaRing (i.weightFibreMap d hR he))
      Z m).of_iso (((torSwapIso _ (m + 1)).app _).app _)
  · have hq : span {(p : A)} ⊔ P.ideal ≤
        RingHom.ker (Ideal.Quotient.mk (span {(p : A)} ⊔ span {i e})) := by
      rw [Ideal.mk_ker]
      exact (δ).le_sup_preimage he'
    exact ⟨hs.reductionIso hq _ _ (RingHom.ext (i.weightFibreMap_apply d hR he))⟩

include hR hP hQ hs a hc in
/-- The Tor bounds on the source steps and their cokernels follow
from the special fibre, independently of any target filtration. -/
theorem bounds_of_grades :
    (∀ n, ((transport f.completedExtension).obj (.of A (C n))).IsGE 0) ∧
    (∀ n, ((transport f.completedExtension).obj
      (.of A (twist φ (A ⧸ span {(δ).gen}) ⧸ C n))).IsGE 0) := by
  obtain ⟨e, he⟩ := hR.bijective.surjective d.gen
  have sq := f.discreteFibre_of_grades hR hs d hP hQ a he
  have hf := a.flatDividedFibre hR he hc
  rw [← funext hc]
  exact ⟨f.isGE_image_of_fibre hR d hP sq hf, f.isGE_cokernel_of_fibre hR d sq hf⟩

/-- Derived completed comparison of the actual Nygaard ideals. -/
def nygaardIsoOfGrades (n : ℕ) :
    (transport f.completedExtension).obj (.of A (fil φ P.ideal n)) ≅
      (singleFunctor _ 0).obj (ModuleCat.of B (fil ψ Q.ideal n)) :=
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  let hb := f.bounds_of_grades hR hs d hP hQ a hc
  f.completedNygaardIso δ C hc hb.1 hb.2 n

/-- The completed grade is the target Nygaard grade. -/
def nygaardGrIsoOfGrades (n : ℕ) :
    (transport f.completedExtension).obj (.of A (gr φ P.ideal n)) ≅
      (singleFunctor _ 0).obj (ModuleCat.of B (gr ψ Q.ideal n)) :=
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  let hb := f.bounds_of_grades hR hs d hP hQ a hc
  f.completedNygaardGrIso δ C hc hb.1 hb.2 n

/-- A transported filtration step gives an entire Nygaard grade. -/
def stepIsoOfGrades (n : ℕ) :
    (transport f.completedExtension).obj (.of A (C n)) ≅
      (singleFunctor _ 0).obj (ModuleCat.of B (gr ψ Q.ideal n)) :=
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  let hb := f.bounds_of_grades hR hs d hP hQ a hc
  f.completedConjugateStepIso δ C hc hb.1 hb.2 n

end TauCeti.Prism.Hom
