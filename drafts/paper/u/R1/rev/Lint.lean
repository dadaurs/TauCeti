/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.Algebra.Category.Ring.PlaceSpace
public import TauCeti.RingTheory.RingHom.VCover
import Batteries.Tactic.Lint

import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.Perfect.Colimit
import TauCeti.RingTheory.Perfect.UniversalHomeomorphism
import TauCeti.RingTheory.RingHom.VCover.IsPRadical

/-!
# v-covers by products of valuation rings

Every commutative ring `A` has a v-cover by a product of valuation domains. The factors are the
valuation subrings `V` of the residue fields `κ(𝔭)` of `A` which contain the image of `A`, that is,
the residue places of the identity of `A`. A homomorphism `φ` from `A` to a valuation domain `V'`
with kernel `𝔭` factors through one of them: `κ(𝔭)` embeds into the fraction field of `V'`, and `φ`
factors through the valuation subring `V' ∩ κ(𝔭)`. So `φ` lifts to the product without an extension
of `V'`.

If `A` is perfect and `p = 0` in `A`, then the residue fields of `A` are perfect. The valuation
subrings are integrally closed in them, so they are perfect too. Every ring in which `p = 0` has a
v-cover by a perfect ring, its perfection. Hence it has a v-cover by a product of perfect valuation
domains of characteristic `p`.

## Main results

* `RingHom.IsVCover.pi_residuePlace`: the homomorphism from a ring to the product of the valuation
  subrings of its residue fields which contain its image is a v-cover.
* `TauCeti.exists_isVCover_pi_valuationRing`: a ring in which `p = 0`, for instance a perfect
  ring of characteristic `p`, has a v-cover by a product of perfect valuation domains of
  characteristic `p`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 6.2.
-/

public section

universe u

open TauCeti

/-- **A v-cover by valuation rings.** Let `A` be a commutative ring. The homomorphism from `A` to
the product of all valuation subrings of residue fields of `A` which contain the image of `A` is a
v-cover. -/
theorem RingHom.IsVCover.pi_residuePlace (A : Type u) [CommRing A] :
    (RingHom.pi fun j : ResiduePlace (RingHom.id A) ↦
      (algebraMap A j.prime.asIdeal.ResidueField).codRestrict j.valuationSubring
        j.base_mem).IsVCover := by
  refine .of_forall_exists_comp_eq fun V _ _ _ φ ↦ ?_
  let K := FractionRing V
  have h𝔭 : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  -- The residue field at the kernel of `φ` embeds into the fraction field of `V`.
  let ι : (RingHom.ker φ).ResidueField →+* K :=
    Ideal.ResidueField.lift _ ((algebraMap V K).comp φ)
      (fun a ha ↦ by simpa using ha) (fun a ha ↦ by simpa [IsUnit.mem_submonoid_iff] using ha)
  have hι (a : A) : ι (algebraMap A _ a) = algebraMap V K (φ a) :=
    Ideal.ResidueField.lift_algebraMap ..
  -- `φ` factors through the restriction of `V` to this residue field.
  let U : ValuationSubring K := (ValuationRing.valuation V K).valuationSubring
  let j : ResiduePlace (RingHom.id A) := ⟨⟨RingHom.ker φ, h𝔭⟩, U.comap ι, fun a ↦ by
    rw [ValuationSubring.mem_comap, RingHom.id_apply, hι]
    exact (ValuationRing.mem_integer_iff V K _).mpr ⟨φ a, rfl⟩⟩
  let e : V ≃+* U := ValuationRing.equivInteger V K
  let ψ : j.valuationSubring →+* V :=
    e.symm.toRingHom.comp (ι.restrict j.valuationSubring U fun _ ↦ ValuationSubring.mem_comap.mp)
  refine ⟨ψ.comp (Pi.evalRingHom _ j), RingHom.ext fun a ↦ e.symm_apply_eq.mpr (Subtype.ext ?_)⟩
  exact (hι a).trans (ValuationRing.coe_equivInteger_apply V K _).symm

namespace TauCeti

/-- **A v-cover by perfect valuation rings.** A commutative ring `A` in which the prime `p` vanishes
has a v-cover `A →+* Π i, V i` in which every `V i` is a perfect valuation domain of characteristic
`p`. The index type and the valuation rings lie in the universe of `A`. -/
theorem exists_isVCover_pi_valuationRing {p : ℕ} [Fact p.Prime] (A : Type u) [CommRing A]
    (hA : (p : A) = 0) :
    ∃ (ι : Type u) (V : ι → Type u) (_ : ∀ i, CommRing (V i)) (_ : ∀ i, IsDomain (V i))
      (_ : ∀ i, ValuationRing (V i)) (_ : ∀ i, CharP (V i) p) (_ : ∀ i, PerfectRing (V i) p)
      (f : A →+* ∀ i, V i), f.IsVCover := by
  let B := ColimitPerfection A p hA
  have hB : (p : B) = 0 := ColimitPerfection.natCast_eq_zero
  have hchar {C : Type u} [CommRing C] [Nontrivial C] (f : B →+* C) : CharP C p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by rw [← map_natCast f, hB, map_zero])
  refine ⟨ResiduePlace (RingHom.id B), fun j ↦ j.valuationSubring, inferInstance, inferInstance,
    inferInstance, fun j ↦ hchar ((algebraMap B _).codRestrict j.valuationSubring j.base_mem),
    fun j ↦ ?_, _, (RingHom.IsVCover.of_isPRadical (ColimitPerfection.of A p hA) p).comp
      (RingHom.IsVCover.pi_residuePlace B)⟩
  -- A valuation subring is integrally closed in the residue field, which is perfect.
  have := hchar (algebraMap B j.prime.asIdeal.ResidueField)
  have := PerfectRing.perfectField_residueField p hB j.prime.asIdeal
  have : IsIntegrallyClosedIn j.valuationSubring.toSubring j.prime.asIdeal.ResidueField :=
    inferInstanceAs (IsIntegrallyClosedIn j.valuationSubring _)
  exact inferInstanceAs (PerfectRing j.valuationSubring.toSubring p)

end TauCeti

#lint
