/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.KisinModule.DividedInverse
public import TauCeti.RingTheory.QuotSMulTop.Factorization

/-!
# The special fibre of a bounded-height Kisin module

Reducing the linearization and its divided inverse modulo `E ^ h` gives a two-periodic
exact sequence. In particular the divided inverse identifies the cokernel of Frobenius
with the kernel of reduced Frobenius. At height one these are modules on the divisor `E = 0`.
-/

public section

open scoped nonZeroDivisors

namespace TauCeti.KisinModule

universe u

variable {S : Type u} [CommRing S] {σ : S →+* S} {E : S} {h : ℕ}
  (M : KisinModule σ E) (hE : E ^ h ∈ S⁰) (hM : M.frobenius.HasHeightLE E h)

/-- Exactness on the reduction of the Frobenius pullback. -/
theorem exact_dividedInverse_linearization :
    Function.Exact (QuotSMulTop.map (E ^ h) (M.dividedInverse hE hM))
      (QuotSMulTop.map (E ^ h) M.linearization.hom) :=
  QuotSMulTop.exact_map_of_comp_eq_smul (M.linearization_injective_of_hasHeightLE hE hM)
    (M.linearization_dividedInverse hE hM)

/-- Exactness on the reduction of the underlying module. -/
theorem exact_linearization_dividedInverse :
    Function.Exact (QuotSMulTop.map (E ^ h) M.linearization.hom)
      (QuotSMulTop.map (E ^ h) (M.dividedInverse hE hM)) :=
  QuotSMulTop.exact_map_of_comp_eq_smul (M.dividedInverse_injective hE hM)
    (M.dividedInverse_linearization hE hM)

/-- The cokernel of the linearization is the kernel of its reduction modulo the
height scalar. The forward map is induced by the divided inverse. -/
noncomputable def cokernelEquivKerReduction (hE : E ^ h ∈ S⁰)
    (hM : M.frobenius.HasHeightLE E h) :
    (M ⧸ LinearMap.range M.linearization.hom) ≃ₗ[S]
      LinearMap.ker (QuotSMulTop.map (E ^ h) M.linearization.hom) :=
  QuotSMulTop.quotientRangeEquivKerMap (M.dividedInverse_injective hE hM)
    (M.linearization_injective_of_hasHeightLE hE hM)
    (M.linearization_dividedInverse hE hM) (M.dividedInverse_linearization hE hM)

@[simp]
theorem cokernelEquivKerReduction_apply_mk (x : M) :
    (M.cokernelEquivKerReduction hE hM (Submodule.Quotient.mk x) :
      QuotSMulTop (E ^ h) ((ModuleCat.extendScalars σ).obj M.toModuleCat)) =
      Submodule.Quotient.mk (M.dividedInverse hE hM x) :=
  QuotSMulTop.quotientRangeEquivKerMap_apply_mk _ _ _ _ x

end TauCeti.KisinModule
