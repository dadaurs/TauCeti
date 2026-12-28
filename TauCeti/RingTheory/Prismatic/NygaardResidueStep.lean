/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardClosedStep
public import TauCeti.RingTheory.Prismatic.NygaardResidueComparison

/-!
# Comparison of proposed conjugate steps before Nygaard recognition

Flatness on the twisted fibre gives discreteness of transport of
each step and of its cokernel. The cokernel remains regular after
transport, identifying the resulting range with the closed span.
No comparison with divided images on either side is needed.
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
local notation "V" => twist φ (A ⧸ span (singleton (Orientation.gen δ)))
local notation "W" => twist ψ (B ⧸ span (singleton (Orientation.gen ε)))
local notation "hJ" => Submodule.FG.sup (Submodule.fg_span_singleton (p : B)) Q.fg_ideal

variable {C : ℕ → Submodule A (twist (DeltaRing.frobenius p A) (A ⧸ span {(d.map i).gen}))}
  (a : i.ResidueGrades d C)

include hR hs hP hQ a in
theorem bounds_of_residue_steps (n : ℕ) :
    ((transport f.completedExtension).obj (.of A (C n))).IsGE 0 ∧
    ((transport f.completedExtension).obj (.of A (V ⧸ C n))).IsGE 0 ∧
    IsSMulRegular ((transportH0 f.completedExtension).obj (.of A (V ⧸ C n))) (p : B) := by
  obtain ⟨e, he⟩ := hR.bijective.surjective d.gen
  have he' : φ (i e) = (δ).gen := (i.map_frobenius e).symm.trans (congrArg i he)
  have sq := f.discreteFibre_of_grades hR hs d hP hQ a he
  have hf := a.flatSteps hR he
  have ht := sq.isGE_transport hJ f.map_completionIdeal p
    (Ideal.mem_sup_left (mem_span_singleton_self _)) (i e) ((δ).le_sup_preimage he')
  exact ⟨ht (.of A (C n)) (regular_twisted_step δ hP _)
      (fun x ↦ Subtype.ext ((δ).smul_twist_zero he' x.val)) (hf.1 n),
    ht (.of A (V ⧸ C n)) (a.regular n) ((δ).smul_twist_quotient_zero he' _) (hf.2 n),
    sq.regular_transportH0 hJ f.map_completionIdeal p (i e) ((δ).le_sup_preimage he')
      (.of A (V ⧸ C n)) (a.regular n) ((δ).smul_twist_quotient_zero he' _) (hf.2 n)⟩

/-- The derived comparison of an arbitrary proposed filtration step with
its closed span is independent of the image condition. -/
def comparisonOfResidueSteps (n : ℕ) :
    have := f.isIso_homology_completedFrobenius_of_square hR hS hs
    StepComparison (f.nygaardTransport δ) (δ).isRegular (C n) (f.closedStep δ (C n)) := by
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  have hb := f.bounds_of_residue_steps hR hs d hP hQ a n
  let u := (transportH0 f.completedExtension).map (ModuleCat.ofHom (C n).subtype) ≫
    ((f.nygaardTransport δ).modEquiv (δ).isRegular).toModuleIso.hom
  let D : Submodule B W := u.hom.range
  let E := StepComparison.ofRange (f.nygaardTransport δ) (δ).isRegular (C n) D
    hb.1 hb.2.1 rfl
  have he : f.closedStep δ (C n) = D := by
    obtain ⟨e, he⟩ := exists_frobenius_preimage hR d i
    have hu : ψ (f e) = (ε).gen := (f.map_frobenius e).symm.trans (congrArg f he)
    exact f.closedStep_eq_of_regular δ E hu
      ((E.cokernelH0Equiv.isSMulRegular_congr _).mp hb.2.2)
  rw [he]
  exact E

end TauCeti.Prism.Hom
