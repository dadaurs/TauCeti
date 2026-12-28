/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardFibreBaseChange
public import TauCeti.RingTheory.Prismatic.NygaardFlatGradesFibre
public import TauCeti.RingTheory.Prismatic.NygaardStepRange

/-!
# Saturation of transported divided Frobenius images

For a completed square over perfect prisms with discrete fibre, relative flatness
of the source divided images and cokernels modulo the prime yields a comparison
of the images. Their cokernels remain torsion-free after completed transport.
This also proves transversality of the target prism.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe w w' u

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {R S A B C L : Type u}
  [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C] [CommRing L]
  [DeltaRing p R] [DeltaRing p S] [DeltaRing p A] [DeltaRing p B]
  {P₀ : Prism p R} {Q₀ : Prism p S} {P : Prism p A} {Q : Prism p B}
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (f : Hom P Q) {i : Hom P₀ P} {j : Hom Q₀ Q} {k : Hom P₀ Q₀}
  (hR : DeltaRing.IsPerfect p R) (hS : DeltaRing.IsPerfect p S)
  {h : f.toRingHom.comp i.toRingHom = j.toRingHom.comp k.toRingHom}
  (hs : IsCompleteSquare (span {(p : A)} ⊔ P.ideal) h)
  (d : P₀.Orientation) (ht : P.IsTransversal)
  {q : A →+* C} {g : L →+* C} {Z : ModuleCat.{u} L}
  (sq : DiscreteFibre f.toRingHom q g Z) (hflat : (d.map i).FlatDividedFibre q g)

local notation "δ" => d.map i
local notation "ε" => Orientation.map (d.map i) f
local notation "φ" => DeltaRing.frobenius p A
local notation "ψ" => DeltaRing.frobenius p B
local notation "V" => twist φ (A ⧸ span (singleton (Orientation.gen δ)))
local notation "W" => twist ψ (B ⧸ span (singleton (Orientation.gen ε)))
local notation "hJ" => Submodule.FG.sup (Submodule.fg_span_singleton (p : B)) Q.fg_ideal

/-- The actual divided images commute with derived completed base change,
compatibly with their inclusions in the twisted reductions. -/
def stepComparisonOfFibre (n : ℕ) :
    have := f.isIso_homology_completedFrobenius_of_square hR hS hs
    StepComparison (f.nygaardTransport δ) (δ).isRegular
      ((δ).dividedImage n) ((ε).dividedImage n) := by
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  have hc := f.isGE_image_of_fibre hR d ht sq hflat
  have hq := f.isGE_cokernel_of_fibre hR d sq hflat
  refine StepComparison.ofRange _ _ _ _ (hc n) (hq n) ?_
  exact (range_grDividedFrobenius_transport (δ).isRegular (δ).dividedImage (fun _ ↦ rfl)
    (f.nygaardTransport δ) (ε).isRegular hc hq n).symm

local notation "E" => f.stepComparisonOfFibre hR hS hs d ht sq hflat

include hR hS hs ht sq hflat in
/-- Saturation of the target step follows from the source fibre calculation. -/
theorem regular_cokernel_of_fibre (n : ℕ) :
    IsSMulRegular (W ⧸ (ε).dividedImage n) (p : B) := by
  obtain ⟨e, he⟩ := exists_frobenius_preimage hR d i
  apply ((E n).cokernelH0Equiv.isSMulRegular_congr _).mp
  exact sq.regular_transportH0 hJ f.map_completionIdeal p e ((δ).le_sup_preimage he)
    (.of A (V ⧸ (δ).dividedImage n)) (hflat.regular n)
    ((δ).smul_twist_quotient_zero he _) (hflat.cokernel n)

include hR hS hs ht sq hflat in
/-- The target is transversal, as both a divided image and its quotient
have regular multiplication by the prime. -/
theorem isTransversal_of_fibre : Q.IsTransversal := by
  obtain ⟨e, he⟩ := exists_frobenius_preimage hR d i
  have hr : IsSMulRegular ((ε).dividedImage 0) (p : B) := by
    apply ((discreteH0 (E 0).iso).toLinearEquiv.isSMulRegular_congr _).mp
    exact sq.regular_transportH0 hJ f.map_completionIdeal p e ((δ).le_sup_preimage he)
      (.of A ((δ).dividedImage 0)) ((δ).regular_dividedImage ht 0)
      (fun x ↦ Subtype.ext ((δ).smul_twist_zero he x.val)) (hflat.image 0)
  have hw : IsSMulRegular W (p : B) := by
    apply isSMulRegular_iff_right_eq_zero_of_smul.mpr
    intro x hx
    have hm := (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp
      (f.regular_cokernel_of_fibre hR hS hs d ht sq hflat 0) x (by rw [hx]; exact zero_mem _)
    exact congrArg Subtype.val (isSMulRegular_iff_right_eq_zero_of_smul.mp hr
      ⟨x, hm⟩ (Subtype.ext hx))
  rw [Q.isTransversal_iff, (ε).ideal_eq]
  intro x y hxy
  apply hw
  change Ideal.Quotient.mk _ (ψ p) * x = Ideal.Quotient.mk _ (ψ p) * y
  rw [map_natCast, map_natCast]
  exact hxy

end TauCeti.Prism.Hom
