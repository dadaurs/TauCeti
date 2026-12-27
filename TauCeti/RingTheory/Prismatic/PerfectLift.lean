/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.PerfectLift
public import TauCeti.RingTheory.Prismatic.Bounded
public import TauCeti.RingTheory.Prismatic.Hom

import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.DeltaRing.Torsion

/-!
# Coefficient maps from perfect prisms

A map from the reduction of a perfect prism to the reduction of a bounded
prism lifts uniquely to a prism map. In particular, when constructing
Nygaard models relative to a perfect coefficient prism, the map of
coefficient rings is determined by the map on the reductions.
-/

public noncomputable section

namespace TauCeti.Prism

open DeltaRing Ideal

variable {p : ℕ} [Fact p.Prime] {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [DeltaRing p A] [DeltaRing p B] [DeltaRing p C] {P : Prism p A} {Q : Prism p B} {R : Prism p C}

/-- The map of reductions induced by a map of prisms. -/
def Hom.reduction (g : P.Hom Q) : A ⧸ P.ideal →+* B ⧸ Q.ideal :=
  Ideal.quotientMap Q.ideal g.toRingHom (Ideal.map_le_iff_le_comap.mp g.map_ideal_le)

@[simp]
theorem Hom.reduction_mk (g : P.Hom Q) (x : A) :
    g.reduction (Ideal.Quotient.mk P.ideal x) = Ideal.Quotient.mk Q.ideal (g x) :=
  Ideal.quotientMap_mk

@[simp]
theorem Hom.reduction_id (P : Prism p A) : (Hom.id P).reduction = RingHom.id _ := by
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Hom.reduction_mk, Hom.id_apply, RingHom.id_apply]

@[simp]
theorem Hom.reduction_comp (g : Q.Hom R) (f : P.Hom Q) :
    (g.comp f).reduction = g.reduction.comp f.reduction := by
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Hom.reduction_mk, Hom.comp_apply, RingHom.comp_apply, Hom.reduction_mk, Hom.reduction_mk]

/-- Perfect prisms are p-complete since p is regular. -/
theorem isAdicComplete_natCast_of_isPerfect (P : Prism p A) (hA : IsPerfect p A) :
    IsAdicComplete (span {(p : A)}) A :=
  (P.isDerivedComplete.of_le le_sup_left).isAdicComplete_span_singleton_of_isSMulRegular
    hA.isRegular_natCast.left

/-- Ring maps between reductions lift uniquely from a perfect prism to a bounded prism. -/
theorem existsUnique_hom_of_isPerfect (hA : IsPerfect p A) (hQ : Q.IsBounded)
    (r : A ⧸ P.ideal →+* B ⧸ Q.ideal) : ∃! g : P.Hom Q, g.reduction = r := by
  have := P.isAdicComplete_natCast_of_isPerfect hA
  have := hQ.isAdicComplete
  let I := span {(p : B)} ⊔ Q.ideal
  have : IsHausdorff (I.map (Ideal.Quotient.mk Q.ideal)) (B ⧸ Q.ideal) := by
    have hc := hQ.isAdicComplete_quotient_ideal_pow 1
    rw [pow_one] at hc
    unfold I
    rw [Ideal.map_sup, Ideal.map_quotient_self, sup_bot_eq,
      ← Ideal.Quotient.algebraMap_eq, IsHausdorff.map_algebraMap_iff]
    infer_instance
  have : IsHausdorff (span {(p : B)}) B := IsHausdorff.of_le (show span {(p : B)} ≤ I from
    le_sup_left)
  obtain ⟨g, hg, hu⟩ := hA.existsUnique_lift_of_le (I := I)
    (mem_sup_left (mem_span_singleton_self _)) le_sup_right (r.comp (Ideal.Quotient.mk P.ideal))
  have hm : P.ideal.map g ≤ Q.ideal := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
    change g x ∈ Q.ideal
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← RingHom.comp_apply, hg, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  refine ⟨⟨g, hA.isDeltaMap g, hm⟩, RingHom.ext fun x ↦ ?_, fun k hk ↦ Hom.ext (hu _ ?_)⟩
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Hom.reduction_mk]
    exact RingHom.congr_fun hg a
  · rw [← hk]
    exact RingHom.ext fun x ↦ (Hom.reduction_mk k x).symm

/-- Reduction gives a bijection of morphisms out of a perfect prism with maps
of residue rings, for any bounded target prism. -/
def reductionEquiv (P : Prism p A) (hA : IsPerfect p A) (hQ : Q.IsBounded) :
    P.Hom Q ≃ (A ⧸ P.ideal →+* B ⧸ Q.ideal) :=
  Equiv.ofBijective Hom.reduction
    ((Function.bijective_iff_existsUnique _).mpr (existsUnique_hom_of_isPerfect hA hQ))

@[simp]
theorem reductionEquiv_apply (hA : IsPerfect p A) (hQ : Q.IsBounded) (g : P.Hom Q) :
    reductionEquiv P hA hQ g = g.reduction := by rfl

@[simp]
theorem reduction_reductionEquiv_symm (hA : IsPerfect p A) (hQ : Q.IsBounded)
    (r : A ⧸ P.ideal →+* B ⧸ Q.ideal) :
    ((reductionEquiv P hA hQ).symm r).reduction = r :=
  (reductionEquiv P hA hQ).apply_symm_apply r

/-- Naturality of the lift in the target prism. -/
theorem comp_reductionEquiv_symm (hA : IsPerfect p A) (hQ : Q.IsBounded) (hR : R.IsBounded)
    (g : Q.Hom R) (r : A ⧸ P.ideal →+* B ⧸ Q.ideal) :
    g.comp ((reductionEquiv P hA hQ).symm r) =
      (reductionEquiv P hA hR).symm (g.reduction.comp r) := by
  apply (reductionEquiv P hA hR).injective
  rw [Equiv.apply_symm_apply, reductionEquiv_apply, Hom.reduction_comp,
    reduction_reductionEquiv_symm]

/-- Naturality of the lift in the perfect source. -/
theorem reductionEquiv_symm_comp (hA : IsPerfect p A) (hB : IsPerfect p B) (hR : R.IsBounded)
    (r : B ⧸ Q.ideal →+* C ⧸ R.ideal) (f : P.Hom Q) :
    ((reductionEquiv Q hB hR).symm r).comp f =
      (reductionEquiv P hA hR).symm (r.comp f.reduction) := by
  apply (reductionEquiv P hA hR).injective
  rw [Equiv.apply_symm_apply, reductionEquiv_apply, Hom.reduction_comp,
    reduction_reductionEquiv_symm]

end TauCeti.Prism
