/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardFibreTransport
public import TauCeti.RingTheory.Prismatic.NygaardWeightPresentation

-- Identify the transport with its canonical construction.
import all TauCeti.RingTheory.Prismatic.NygaardPrismBaseChange

/-!
# Completed Nygaard comparison via a relatively flat fibre

For a completed square over perfect prisms it suffices to have a
discrete comparison of the ambient derived reductions and relative
flatness of the mod-`p` divided images and cokernels. The source is
transversal and the divided images are `p`-saturated. The change of
coefficient ring need not be flat.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe w w' v u

namespace TauCeti.Prism.Orientation

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {A C L : Type u} [CommRing A] [CommRing C] [CommRing L]
  [DeltaRing p A] {P : Prism p A} (d : P.Orientation)

local notation "φ" => DeltaRing.frobenius p A
local notation "V" => twist φ (A ⧸ span (singleton d.gen))

/-- Relative conditions on the two modules in the divided image calculation. -/
structure FlatDividedFibre (q : A →+* C) (g : L →+* C) : Prop where
  regular : ∀ n, IsSMulRegular (V ⧸ d.dividedImage n) (p : A)
  image : ∀ n, FlatOnFibre q g (.of A (QuotSMulTop (p : A) (d.dividedImage n)))
  cokernel : ∀ n, FlatOnFibre q g (.of A (QuotSMulTop (p : A) (V ⧸ d.dividedImage n)))

theorem regular_dividedImage (ht : P.IsTransversal) (n : ℕ) :
    IsSMulRegular (d.dividedImage n) (p : A) := by
  intro x y h
  obtain ⟨a, ha⟩ := x.property
  obtain ⟨b, hb⟩ := y.property
  have he : (p : A) • a = (p : A) • b := by
    apply grDividedFrobenius_injective φ d.isRegular
    change (gradeToTwist φ d.isRegular n).hom ((p : A) • a) =
      (gradeToTwist φ d.isRegular n).hom ((p : A) • b)
    rw [map_smul, map_smul, ha, hb]
    exact congrArg Subtype.val h
  have h' := grade_smul_eq_zero d.isRegular (map_natCast _ _) (d.dvd_of_transversal ht)
    n (a - b) (by rw [smul_sub, he, sub_self])
  exact Subtype.ext (ha.symm.trans ((congrArg (gradeToTwist φ d.isRegular n).hom
    (sub_eq_zero.mp h')).trans hb))

end TauCeti.Prism.Orientation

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
local notation "J" => (span (singleton (p : B)) ⊔ Q.ideal)

include hR sq hflat ht in
theorem isGE_image_of_fibre (n : ℕ) :
    ((transport f.completedExtension).obj (.of A ((δ).dividedImage n))).IsGE 0 := by
  obtain ⟨e, he⟩ := exists_frobenius_preimage hR d i
  exact sq.isGE_transport ((Submodule.fg_span_singleton _).sup Q.fg_ideal)
    f.map_completionIdeal p (Ideal.mem_sup_left (mem_span_singleton_self _)) e
    ((δ).le_sup_preimage he) (.of A ((δ).dividedImage n)) ((δ).regular_dividedImage ht n)
    (fun x ↦ Subtype.ext ((δ).smul_twist_zero he x.val)) (hflat.image n)

include hR sq hflat in
theorem isGE_cokernel_of_fibre (n : ℕ) :
    ((transport f.completedExtension).obj (.of A (V ⧸ (δ).dividedImage n))).IsGE 0 := by
  obtain ⟨e, he⟩ := exists_frobenius_preimage hR d i
  exact sq.isGE_transport ((Submodule.fg_span_singleton _).sup Q.fg_ideal)
    f.map_completionIdeal p (Ideal.mem_sup_left (mem_span_singleton_self _)) e
    ((δ).le_sup_preimage he) (.of A (V ⧸ (δ).dividedImage n)) (hflat.regular n)
    ((δ).smul_twist_quotient_zero he _) (hflat.cokernel n)

/-- Completed comparison without any flatness assumption on the prism map. -/
def nygaardIsoOfDiscreteFibre (n : ℕ) :
    (transport f.completedExtension).obj (.of A (fil φ P.ideal n)) ≅
      (singleFunctor _ 0).obj (ModuleCat.of B (fil ψ Q.ideal n)) :=
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  f.completedNygaardIso δ (δ).dividedImage (fun _ ↦ rfl)
    (f.isGE_image_of_fibre hR d ht sq hflat) (f.isGE_cokernel_of_fibre hR d sq hflat) n

include hR hS hs ht sq hflat in
theorem dividedImage_sup_pow_of_fibre (n m : ℕ) :
    (ε).dividedImage n ⊔ J ^ m • (⊤ : Submodule B W) =
      dividedImageSpan f.comp_frobenius (δ).isRegular n ⊔ J ^ m • (⊤ : Submodule B W) := by
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  have he := congrFun (transportIdeal_eq_fil (δ).isRegular (δ).dividedImage (fun _ ↦ rfl)
    (f.nygaardTransport δ) (ε).isRegular
    (f.isGE_image_of_fibre hR d ht sq hflat) (f.isGE_cokernel_of_fibre hR d sq hflat)) n
  exact range_gradeToTwist_sup_pow f.comp_frobenius
    ((Submodule.fg_span_singleton _).sup Q.fg_ideal) Q.isDerivedComplete Q.le_comap_frobenius
    (δ).isRegular (ε).isRegular n he m

include hR hS hs ht sq hflat in
theorem isIso_power_of_fibre (m n : ℕ)
    [HasDerivedCategory.{v} (ModuleCat.{u} (B ⧸ J ^ m))] :
    IsIso ((derivedExtendScalars (Ideal.Quotient.mk (J ^ m))).map
      (derivedFilMap f.comp_frobenius f.map_ideal_le n)) := by
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  suffices ∀ (D : Ideal A) (E : Ideal B) (h : D.map f.toRingHom ≤ E),
      D = span {(δ).gen} → E = span {(ε).gen} →
      IsIso ((derivedExtendScalars (Ideal.Quotient.mk (J ^ m))).map
        (derivedFilMap f.comp_frobenius h n)) from
    this _ _ _ (δ).ideal_eq (ε).ideal_eq
  rintro _ _ _ rfl rfl
  exact isIso_power_derivedFilMap f.comp_frobenius
    ((Submodule.fg_span_singleton _).sup Q.fg_ideal) Q.isDerivedComplete Q.le_comap_frobenius
    (δ).isRegular (ε).isRegular (δ).dividedImage (fun _ ↦ rfl)
    (f.isGE_image_of_fibre hR d ht sq hflat) (f.isGE_cokernel_of_fibre hR d sq hflat) m n

include hR hS hs ht sq hflat in
theorem isIso_limit_of_fibre (n : ℕ) [HasDerivedCategory.{v} (ModuleTower.{u} B)] :
    IsIso ((powerQuotientLimit (p : B) ⋙ powerQuotientLimit (ε).gen).map
      (derivedFilMap f.comp_frobenius f.map_ideal_le n)) := by
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  suffices ∀ (D : Ideal A) (E : Ideal B) (h : D.map f.toRingHom ≤ E),
      D = span {(δ).gen} → E = span {(ε).gen} →
      IsIso ((powerQuotientLimit (p : B) ⋙ powerQuotientLimit (ε).gen).map
        (derivedFilMap f.comp_frobenius h n)) from
    this _ _ _ (δ).ideal_eq (ε).ideal_eq
  rintro _ _ _ rfl rfl
  exact isIso_limit_derivedFilMap f.comp_frobenius
    ((Submodule.fg_span_singleton _).sup Q.fg_ideal) Q.isDerivedComplete Q.le_comap_frobenius
    (δ).isRegular (ε).isRegular (δ).dividedImage (fun _ ↦ rfl)
    (f.isGE_image_of_fibre hR d ht sq hflat) (f.isGE_cokernel_of_fibre hR d sq hflat)
    _ _ (by rw [(ε).ideal_eq]) n

omit [HasDerivedCategory (ModuleCat A)] in
include hR ht in
theorem WeightPresentation.regular_cokernel [Algebra R A] {ι : Type*} {e : R} {w : ι → ℕ}
    {u U : ι → A} (hw : i.WeightPresentation d e w u U) (n : ℕ) :
    IsSMulRegular (V ⧸ (δ).dividedImage n) (p : A) := by
  have hφ := P.le_comap_frobenius
  rw [(δ).ideal_eq] at hφ
  intro x y he
  exact sub_eq_zero.mp (ModKernel.smul_eq_zero (δ).isRegular (map_natCast _ _)
    ((δ).dvd_of_transversal ht) _ _ (hw.kernel hR ht) fil_antitone hφ
    (P.isDerivedComplete.of_le le_sup_left) fil_zero n (x - y)
    (by rw [smul_sub]; exact sub_eq_zero.mpr he))

end TauCeti.Prism.Hom
