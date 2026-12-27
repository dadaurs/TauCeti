/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Nygaard
public import TauCeti.RingTheory.Prismatic.PerfectLift

/-!
# Recovering perfect coefficients from the first Nygaard quotient

Let `α : A →+* B` intertwine the Frobenius of a perfect coefficient prism
`(A, I)` with an endomorphism `ψ` of `B`, and let `J` contain `I B`.
Then the map from `A ⧸ I` to `B ⧸ ψ⁻¹(J)` is induced by `α ∘ φ⁻¹`.
Consequently a map from this first quotient to the reduction of a bounded
prism determines a unique map from the coefficient prism. This construction
applies before a prism structure on the model ring has been chosen.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

open DeltaRing Ideal

variable {p : ℕ} [Fact p.Prime] {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]
  [DeltaRing p A] [DeltaRing p D] {P : Prism p A} {T : Prism p D}
  (hA : IsPerfect p A) {α : A →+* B} {ψ : B →+* B} {J : Ideal B}
  (hψ : ∀ a, ψ (α a) = α (DeltaRing.frobenius p A a)) (hJ : P.ideal.map α ≤ J)

local notation "N" => fil ψ J 1
local notation "π" => Ideal.Quotient.mk N
local notation "ρ" => Ideal.Quotient.mk T.ideal
local notation "φ" => DeltaRing.frobenius p A

/-- The coefficient map on the first quotient, shifted by inverse Frobenius. -/
def firstCoefficients : A ⧸ P.ideal →+* B ⧸ N :=
  Ideal.quotientMap N (α.comp hA.frobeniusEquiv.symm.toRingHom) (by
    intro a ha
    rw [mem_comap, mem_fil_iff, pow_one, RingHom.comp_apply, RingEquiv.coe_toRingHom, hψ,
      hA.frobenius_frobeniusEquiv_symm]
    exact hJ (mem_map_of_mem _ ha))

/-- On Frobenius images of scalars the shift cancels. -/
theorem firstCoefficients_mk_frobenius (a : A) :
    firstCoefficients hA hψ hJ (Ideal.Quotient.mk P.ideal (φ a)) = π (α a) := by
  rw [firstCoefficients, Ideal.quotientMap_mk, RingHom.comp_apply, RingEquiv.coe_toRingHom,
    hA.frobeniusEquiv_symm_frobenius]

variable (hT : T.IsBounded) (r : B ⧸ fil ψ J 1 →+* D ⧸ T.ideal)

/-- The map of coefficient prisms forced by a given map on the first quotient. -/
def liftFirstCoefficients : P.Hom T :=
  (Prism.reductionEquiv P hA hT).symm (r.comp (firstCoefficients hA hψ hJ))

theorem liftFirstCoefficients_spec (a : A) :
    ρ (liftFirstCoefficients hA hψ hJ hT r (φ a)) = r (π (α a)) := by
  rw [← Prism.Hom.reduction_mk, liftFirstCoefficients, Prism.reduction_reductionEquiv_symm,
    RingHom.comp_apply, firstCoefficients_mk_frobenius]

include hA hψ hJ hT in
/-- Agreement on all Frobenius-shifted coefficients determines a unique prism map. -/
theorem existsUnique_firstCoefficients :
    ∃! g : P.Hom T, ∀ a, ρ (g (φ a)) = r (π (α a)) := by
  refine ⟨liftFirstCoefficients hA hψ hJ hT r, liftFirstCoefficients_spec hA hψ hJ hT r,
    fun k hk ↦ ?_⟩
  apply (Prism.reductionEquiv P hA hT).injective
  rw [Prism.reductionEquiv_apply, liftFirstCoefficients, Equiv.apply_symm_apply]
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := hA.bijective.surjective a
  rw [Prism.Hom.reduction_mk, RingHom.comp_apply, firstCoefficients_mk_frobenius, hk]

include P hT hA hψ in
/-- Any two lifts of the same map on the first quotient agree on perfect
coefficients. Neither lift needs to be known to preserve δ. -/
theorem comp_eq_of_agree_first {g k : B →+* D}
    (hg : ∀ x, ρ (g (ψ x)) = r (π x)) (hk : ∀ x, ρ (k (ψ x)) = r (π x)) :
    g.comp α = k.comp α := by
  have := P.isAdicComplete_natCast_of_isPerfect hA
  have := hT.isAdicComplete
  refine hA.ringHom_ext_of_mk_comp_eq
    (show (p : D) ∈ span {(p : D)} ⊔ T.ideal from mem_sup_left (mem_span_singleton_self _))
    (RingHom.ext fun a ↦ ?_)
  obtain ⟨b, rfl⟩ := hA.bijective.surjective a
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, ← hψ]
  exact congrArg (Ideal.Quotient.factor (show T.ideal ≤ span {(p : D)} ⊔ T.ideal from le_sup_right))
    ((hg (α b)).trans (hk (α b)).symm)

end TauCeti.Prismatic.Nygaard
