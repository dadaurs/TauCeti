/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardFlatGradesCokernel
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# Finite Nygaard quotients modulo powers of the prime

Regularity on the grades ensures that reduction preserves the short exact
sequences between successive quotients. Thus a fibre calculation for the
divided images controls the uncompleted derived tensors of all the finite
quotients modulo every power of the prime.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure Ideal

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  (M : ℕ → Ideal A) (hzero : M 0 = ⊤) (hanti : Antitone M) (x : A)
  (hreg : ∀ i, IsSMulRegular (M i ⧸ Submodule.comap (M i).subtype (M (i + 1))) x)

include hzero hanti hreg in
/-- A scalar regular on successive grades is regular on every finite quotient. -/
theorem regular_quotient_of_gr (n : ℕ) : IsSMulRegular (A ⧸ M n) x := by
  induction n with
  | zero =>
    rw [hzero]
    exact fun _ _ _ ↦ Subsingleton.elim _ _
  | succ n ih =>
    refine (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr fun y hy ↦ ?_
    have h : y ∈ M n :=
      mem_of_isSMulRegular_quotient_of_smul_mem ih (hanti (Nat.le_succ n) hy)
    exact mem_of_isSMulRegular_quotient_of_smul_mem (hreg n) (x := ⟨y, h⟩) hy

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (F : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
  [F.CommShift ℤ] [F.IsTriangulated]

private theorem isGE_transport_reduced_subquotient {K L : Ideal A} (h : L ≤ K)
    (hk : IsSMulRegular (A ⧸ K) x)
    (hgr : ((transport F).obj
      (.of A (QuotSMulTop x (K ⧸ Submodule.comap K.subtype L)))).IsGE 0)
    (hQ : ((transport F).obj (.of A (QuotSMulTop x (A ⧸ K)))).IsGE 0) :
    ((transport F).obj (.of A (QuotSMulTop x (A ⧸ L)))).IsGE 0 := by
  let f := (Submodule.comap K.subtype L).mapQ L K.subtype le_rfl
  have hex : Function.Exact f (Submodule.factor h) := by
    rw [LinearMap.exact_iff, Submodule.factor, Submodule.ker_mapQ, Submodule.comap_id,
      Submodule.range_mapQ, Submodule.range_subtype]
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, Submodule.mkQ_map_self]
  have he := QuotSMulTop.map_exact x hex (Submodule.factor_surjective h)
  have hs := ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero _ _ he.linearMap_comp_eq_zero) he
    (injective_quotSMulTop_map_of_isSMulRegular hex hinj hk)
    (QuotSMulTop.map_surjective x (Submodule.factor_surjective h))
  exact t.isGE₂ _ (F.map_distinguished _ hs.singleTriangle_distinguished) 0 hgr hQ

include hzero hanti hreg in
/-- Lower bounds after reduction on the grades give lower bounds after
reduction on the whole quotient tower. -/
theorem isGE_transport_reduced_quotient
    (hgr : ∀ i, ((transport F).obj (.of A
      (QuotSMulTop x (M i ⧸ Submodule.comap (M i).subtype (M (i + 1)))))).IsGE 0)
    (n : ℕ) : ((transport F).obj (.of A (QuotSMulTop x (A ⧸ M n)))).IsGE 0 := by
  induction n with
  | zero =>
    rw [hzero]
    apply t.isGE_of_isZero
    apply (transport F).map_isZero
    exact ModuleCat.isZero_of_subsingleton _
  | succ n ih =>
    exact isGE_transport_reduced_subquotient x F (hanti (Nat.le_succ n))
      (regular_quotient_of_gr M hzero hanti x hreg n) (hgr n) ih

end TauCeti.Prismatic.Nygaard

namespace TauCeti.Prism.Orientation

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {A B C L : Type u}
  [CommRing A] [CommRing B] [CommRing C] [CommRing L] [DeltaRing p A] {P : Prism p A}
  (d : P.Orientation) (ht : P.IsTransversal)

local notation "φ" => DeltaRing.frobenius p A

include d ht in
/-- Multiplication by the prime is injective on each Nygaard grade. -/
theorem regular_nygaard_gr (n : ℕ) : IsSMulRegular (gr φ P.ideal n) (p : A) := by
  rw [d.ideal_eq]
  exact ((gradeStepIso d.isRegular d.dividedImage (fun _ ↦ rfl) n).toLinearEquiv
    |>.isSMulRegular_congr _).mpr (d.regular_dividedImage ht n)

include d ht in
/-- Every Nygaard quotient of a transversal oriented prism is free of prime torsion. -/
theorem regular_nygaard_quotient (n : ℕ) :
    IsSMulRegular (A ⧸ fil φ P.ideal n) (p : A) :=
  regular_quotient_of_gr _ fil_zero fil_antitone _ (d.regular_nygaard_gr ht) n

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  {f : A →+* B} {q : A →+* C} {g : L →+* C} {Z : ModuleCat.{u} L}
  (sq : DiscreteFibre f q g Z) (hflat : d.FlatDividedFibre q g)

local notation "D" => transport (derivedExtendScalars f)

include sq hflat in
/-- Vanishing of higher Tor for each Nygaard grade modulo the prime. -/
theorem isGE_extend_reduced_gr (n : ℕ) :
    ((D).obj (.of A (QuotSMulTop (p : A) (gr φ P.ideal n)))).IsGE 0 := by
  rw [d.ideal_eq]
  have := sq.isGE_extend _ (hflat.image n)
  let c := gradeStepIso d.isRegular d.dividedImage (fun _ ↦ rfl) n
  exact t.isGE_of_iso ((D).mapIso (QuotSMulTop.congr (p : A) c.toLinearEquiv).toModuleIso).symm 0

include ht sq hflat in
/-- Vanishing of higher Tor for every finite Nygaard quotient modulo the prime. -/
theorem isGE_extend_reduced_quotient (n : ℕ) :
    ((D).obj (.of A (QuotSMulTop (p : A) (A ⧸ fil φ P.ideal n)))).IsGE 0 :=
  isGE_transport_reduced_quotient _ fil_zero fil_antitone _ (d.regular_nygaard_gr ht)
    _ (d.isGE_extend_reduced_gr sq hflat) n

include ht sq hflat in
/-- Vanishing of higher Tor simultaneously in the two finite indices. -/
theorem isGE_extend_quotient_mod_pow (n m : ℕ) :
    ((D).obj (.of A (QuotSMulTop ((p : A) ^ m) (A ⧸ fil φ P.ideal n)))).IsGE 0 :=
  isGE_transport_mod_pow _ (X := .of A (A ⧸ fil φ P.ideal n))
    (d.regular_nygaard_quotient ht n) (d.isGE_extend_reduced_quotient ht sq hflat n) m

end TauCeti.Prism.Orientation
