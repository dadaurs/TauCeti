/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.SquareReduction
public import TauCeti.RingTheory.Prismatic.NygaardResidueBasis
public import TauCeti.RingTheory.Prismatic.NygaardTransversalFibre
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Basic
import TauCeti.Algebra.Homology.BalancedTor.Commutative

/-!
# Completed Nygaard comparison from a diagonal residue basis

Consider a completed square of prisms over perfect base prisms. The
two upper rings carrying the Nygaard filtrations are transversal. On
the source alone, assume a residue basis and the diagonal Frobenius
calculation with unit factors. We prove the Tor conditions, the
completed comparison, its finite reductions, and the comparison on
the derived inverse limits. The map of perfect bases may be nonflat.

This gives the formal base change argument for the coordinate model
of Bhatt–Scholze, Proposition 12.8. It does not construct the model
from a QRSP algebra.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal
open scoped Pointwise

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
  [Algebra R A] {ι : Type*} {e : R} {t : ι → ℕ} {u : ι → A} {ρ : ι ≃ ι} {c : ι → Rˣ}
  (b : i.DiagonalBasis d e t u ρ c)

local notation "δ" => d.map i
local notation "ε" => Orientation.map (d.map i) f
local notation "φ" => DeltaRing.frobenius p A
local notation "ψ" => DeltaRing.frobenius p B
local notation "J" => (span (singleton (p : B)) ⊔ Q.ideal)
local notation "H" => (span (singleton (p : A)) ⊔ span (singleton (i e)))
local notation "Z" => Functor.obj (ModuleCat.extendScalars (weightCoefficient P₀))
  (viaRing k.toRingHom)

include hP hQ hs in
/-- Both sides of the ordinary residue square are the corresponding
derived tensors. -/
theorem discreteFibre_of_diagonal :
    DiscreteFibre f.toRingHom (Ideal.Quotient.mk (H)) (i.weightFibreMap d hR b.preimage) Z := by
  have he : φ (i e) = (δ).gen := (i.map_frobenius e).symm.trans (congrArg i b.preimage)
  refine ⟨f.tor_preimage δ hP hQ he, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have := b.flat_preimage hR
    exact (ModuleCat.isZero_Tor_succ_of_flat (viaRing (i.weightFibreMap d hR b.preimage))
      Z m).of_iso (((torSwapIso _ (m + 1)).app _).app _)
  · have hq : span {(p : A)} ⊔ P.ideal ≤ RingHom.ker (Ideal.Quotient.mk (H)) := by
      rw [Ideal.mk_ker]
      exact (δ).le_sup_preimage he
    exact ⟨hs.reductionIso hq _ _ (RingHom.ext (i.weightFibreMap_apply d hR b.preimage))⟩

/-- Derived completed base change of the actual Nygaard ideals. -/
def nygaardIsoOfDiagonalBasis (n : ℕ) :
    (transport f.completedExtension).obj (.of A (fil φ P.ideal n)) ≅
      (singleFunctor _ 0).obj (ModuleCat.of B (fil ψ Q.ideal n)) :=
  f.nygaardIsoOfDiscreteFibre hR hS hs d hP
    (f.discreteFibre_of_diagonal hR hs d hP hQ b) (b.flatDividedFibre hR hP) n

/-- The comparison on the actual grades. -/
def nygaardGrIsoOfDiagonalBasis (n : ℕ) :
    (transport f.completedExtension).obj (.of A (gr φ P.ideal n)) ≅
      (singleFunctor _ 0).obj (ModuleCat.of B (gr ψ Q.ideal n)) :=
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  have sq := f.discreteFibre_of_diagonal hR hs d hP hQ b
  have hf := b.flatDividedFibre hR hP
  f.completedNygaardGrIso δ (δ).dividedImage (fun _ ↦ rfl)
    (f.isGE_image_of_fibre hR d hP sq hf) (f.isGE_cokernel_of_fibre hR d sq hf) n

/-- In particular the tensor of the closed source span is a single
module in degree zero, identified with the target Nygaard grade. -/
def closedStepIsoOfDiagonalBasis (n : ℕ) :
    (transport f.completedExtension).obj (.of A ↥(⨅ m : ℕ,
      weightSpan φ (δ).gen t (fun a ↦ u (ρ a)) n ⊔
        (p : A) ^ m • (⊤ : Submodule A (twist φ (A ⧸ span {(δ).gen}))))) ≅
      (singleFunctor _ 0).obj (ModuleCat.of B (gr ψ Q.ideal n)) := by
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  have sq := f.discreteFibre_of_diagonal hR hs d hP hQ b
  have hf := b.flatDividedFibre hR hP
  rw [← (goodForSteps_iff.mp (b.good hR hP)).2 n]
  exact f.completedConjugateStepIso δ (δ).dividedImage (fun _ ↦ rfl)
    (f.isGE_image_of_fibre hR d hP sq hf) (f.isGE_cokernel_of_fibre hR d sq hf) n

include hR hS hs hP hQ b in
theorem dividedImage_sup_pow_of_diagonal (n m : ℕ) :
    (ε).dividedImage n ⊔ J ^ m • (⊤ : Submodule B (twist ψ (B ⧸ span {(ε).gen}))) =
      dividedImageSpan f.comp_frobenius (δ).isRegular n ⊔
        J ^ m • (⊤ : Submodule B (twist ψ (B ⧸ span {(ε).gen}))) :=
  f.dividedImage_sup_pow_of_fibre hR hS hs d hP (f.discreteFibre_of_diagonal hR hs d hP hQ b)
    (b.flatDividedFibre hR hP) n m

include hR hS hs hP hQ b in
theorem isIso_power_of_diagonal (m n : ℕ) [HasDerivedCategory.{v} (ModuleCat.{u} (B ⧸ J ^ m))] :
    IsIso ((derivedExtendScalars (Ideal.Quotient.mk (J ^ m))).map
      (derivedFilMap f.comp_frobenius f.map_ideal_le n)) :=
  f.isIso_power_of_fibre hR hS hs d hP (f.discreteFibre_of_diagonal hR hs d hP hQ b)
    (b.flatDividedFibre hR hP) m n

include hR hS hs hP hQ b in
theorem isIso_limit_of_diagonal (n : ℕ) [HasDerivedCategory.{v} (ModuleTower.{u} B)] :
    IsIso ((powerQuotientLimit (p : B) ⋙ powerQuotientLimit (ε).gen).map
      (derivedFilMap f.comp_frobenius f.map_ideal_le n)) :=
  f.isIso_limit_of_fibre hR hS hs d hP (f.discreteFibre_of_diagonal hR hs d hP hQ b)
    (b.flatDividedFibre hR hP) n

end TauCeti.Prism.Hom
