/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardRegularQuotient

/-!
# Lifting the regular sequence calculation from the special fibre

For derived `r`-complete modules without `r`-torsion, weak regularity
modulo `r` implies weak regularity before reduction, and the quotient
remains free of `r`-torsion. For `r = p` this yields a completed quotient
calculation under special fibre hypotheses in the torsion-free case
of the coordinate reduction in Bhatt–Scholze, Proposition 12.8.
-/

public noncomputable section

open CategoryTheory DerivedCategory RingTheory.Sequence Ideal
open scoped Pointwise

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A : Type u} [CommRing A] {X : Type*} [AddCommGroup X] [Module A X]
  {r a : A} (hc : IsDerivedComplete (span {r}) X) (hr : IsSMulRegular X r)
  (ha : IsSMulRegular (QuotSMulTop r X) a)

include hc hr ha in
/-- Lift regularity by derived Nakayama applied to the kernel. -/
theorem regular_of_regular_mod : IsSMulRegular X a := by
  let f := a • (LinearMap.id : X →ₗ[A] X)
  have hk := hc.ker hc f
  have hs : span {r} • (⊤ : Submodule A (LinearMap.ker f)) = ⊤ := by
    rw [Submodule.ideal_span_singleton_smul, eq_top_iff]
    intro x _
    have hx : a • x.val = 0 := x.property
    have hx' : Submodule.Quotient.mk x.val = (0 : QuotSMulTop r X) := by
      apply ha
      dsimp only
      rw [← Submodule.Quotient.mk_smul, hx, Submodule.Quotient.mk_zero, smul_zero]
    rw [Submodule.Quotient.mk_eq_zero] at hx'
    obtain ⟨y, _, hy⟩ := hx'
    have hy' : y ∈ LinearMap.ker f := by
      change a • y = 0
      apply hr
      change r • y = x.val at hy
      change r • (a • y) = r • (0 : X)
      rw [smul_comm, hy, hx, smul_zero]
    exact ⟨⟨y, hy'⟩, Submodule.mem_top, Subtype.ext hy⟩
  have hz := hk.subsingleton_of_smul_top_eq_top (Submodule.fg_span_singleton _) hs
  exact (injective_iff_map_eq_zero f).mpr fun x hx ↦
    congrArg Subtype.val (hz.elim (⟨x, hx⟩ : LinearMap.ker f) 0)

include hr ha in
/-- Regularity of the parameter survives the new quotient. -/
theorem regular_mod_of_regular_mod : IsSMulRegular (QuotSMulTop a X) r := by
  refine (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr fun y ⟨z, _, hz⟩ ↦ ?_
  change a • z = r • y at hz
  have hz' : Submodule.Quotient.mk z = (0 : QuotSMulTop r X) := by
    apply ha
    dsimp only
    rw [← Submodule.Quotient.mk_smul, hz, smul_zero, Submodule.Quotient.mk_eq_zero]
    exact ⟨y, Submodule.mem_top, rfl⟩
  rw [Submodule.Quotient.mk_eq_zero] at hz'
  obtain ⟨w, _, hw⟩ := hz'
  change r • w = z at hw
  refine ⟨w, Submodule.mem_top, hr ?_⟩
  change r • (a • w) = r • y
  rw [smul_comm, hw, hz]

include hc in
theorem complete_mod (a : A) : IsDerivedComplete (span {r}) (QuotSMulTop a X) := by
  have h := hc.quotient_range hc (a • (LinearMap.id : X →ₗ[A] X))
  have he : (a • (LinearMap.id : X →ₗ[A] X)).range = a • (⊤ : Submodule A X) := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, Submodule.mem_top, hy⟩, fun ⟨y, _, hy⟩ ↦ ⟨y, hy⟩⟩
  rw [he] at h
  exact h

private def swapQuotients (X : Type*) [AddCommGroup X] [Module A X] (r a : A) :
    QuotSMulTop a (QuotSMulTop r X) ≃ₗ[A] QuotSMulTop r (QuotSMulTop a X) := by
  have e := (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner X r [a]).symm.trans
    (Submodule.quotOfListConsSMulTopEquivQuotSMulTopOuter X r [a])
  rw [Ideal.ofList_singleton, Submodule.ideal_span_singleton_smul,
    Submodule.ideal_span_singleton_smul] at e
  exact e

include hc hr in
/-- Move the regular parameter past a sequence regular on the special
fibre. No Noetherian or finite generation assumptions on the module. -/
theorem regular_sequence_of_regular_mod (rs : List A)
    (h : IsWeaklyRegular (QuotSMulTop r X) rs) :
    IsWeaklyRegular X (rs ++ [r]) := by
  induction rs generalizing X with
  | nil => exact (isWeaklyRegular_singleton_iff X r).mpr hr
  | cons a rs ih =>
    obtain ⟨ha, htail⟩ := (isWeaklyRegular_cons_iff _ _ _).mp h
    exact IsWeaklyRegular.cons (regular_of_regular_mod hc hr ha)
      (ih (complete_mod hc a) (regular_mod_of_regular_mod hr ha)
        (((swapQuotients X r a).isWeaklyRegular_congr rs).mp htail))

variable {B : Type u} [CommRing B] [HasDerivedCategory.{w} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (f : A →+* B) (p : ℕ) (hA : IsDerivedComplete (span {(p : A)}) A)
  (hB : IsDerivedComplete (span {(p : B)}) B)
  (hp : IsSMulRegular A (p : A)) (hp' : IsSMulRegular B (p : B))
  (rs : List A) (hx : IsWeaklyRegular (QuotSMulTop (p : A) A) rs)
  (hy : IsWeaklyRegular (QuotSMulTop (p : B) B) (rs.map f))

/-- Derived `p`-completed comparison when regularity of the coordinates
is known only after reduction modulo `p`, and both rings lack `p`-torsion. -/
def completedRegularQuotientIsoOfMod :
    (transport (derivedCompletedBaseChange (span {(p : B)})
      (Submodule.fg_span_singleton _) f)).obj (.of A (A ⧸ ofList rs)) ≅
        (singleFunctor _ 0).obj (.of B (B ⧸ ofList (rs.map f))) :=
  completedRegularQuotientIso f _ hB rs
    ((isWeaklyRegular_append_iff A rs _).mp
      (regular_sequence_of_regular_mod hA hp rs hx)).1
    ((isWeaklyRegular_append_iff B (rs.map f) _).mp
      (regular_sequence_of_regular_mod hB hp' (rs.map f) hy)).1

end TauCeti.Prismatic.Nygaard
