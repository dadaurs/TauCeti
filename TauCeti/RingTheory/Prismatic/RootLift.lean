/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.PerfectMonoid
public import TauCeti.RingTheory.Prismatic.Hom
public import TauCeti.RingTheory.Prismatic.Nygaard
public import TauCeti.RingTheory.Prismatic.Reduction
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.DeltaRing.RankOne

/-!
# Compatible roots in a bounded prism

A multiplicative map from a perfect monoid to the reduction of a bounded prism
lifts uniquely to the prism. The lift commutes with maps of prisms and every
lifted element has rank one. This determines the first Nygaard step of a lifted
root family directly from the family in the reduction.

For the coordinate calculation of Bhatt and Scholze, *Prisms and prismatic
cohomology*, §12.2, the monoid is the multiplicative version of `ℕ[1/p]`.
The target reduction need not be of characteristic `p`.
-/

public noncomputable section

namespace TauCeti.Prism.IsBounded

open Ideal DeltaRing Prismatic.Nygaard

variable {D E M : Type*} [CommRing D] [CommRing E] [CommMonoid M]
  {p : ℕ} [hp : Fact p.Prime] [DeltaRing p D] [DeltaRing p E] [PerfectRing M p]
  {P : Prism p D} {Q : Prism p E} (h : P.IsBounded)

include h in
/-- Reduction induces a bijection on monoid maps from a perfect monoid. -/
theorem bijective_mk_comp_monoidHom :
    Function.Bijective fun f : M →* D ↦
      (Ideal.Quotient.mk P.ideal : D →* D ⧸ P.ideal).comp f := by
  have := h.isAdicComplete
  have := h.isAdicComplete_reduction
  exact IsAdicComplete.bijective_mk_comp_monoidHom_of_le
    (I := span {(p : D)} ⊔ P.ideal) (p := p)
    (mem_sup_left (mem_span_singleton_self _)) le_sup_right

/-- The multiplicative lift of a compatible family of roots in a prism reduction. -/
def liftRoots (f : M →* D ⧸ P.ideal) : M →* D :=
  (Equiv.ofBijective _ h.bijective_mk_comp_monoidHom).symm f

variable (f : M →* D ⧸ P.ideal)

/-- The lift recovers the given coordinates in the reduction. -/
@[simp]
theorem mk_liftRoots (x : M) :
    Ideal.Quotient.mk P.ideal (h.liftRoots f x) = f x :=
  DFunLike.congr_fun ((Equiv.ofBijective _ h.bijective_mk_comp_monoidHom).apply_symm_apply f) x

/-- A compatible family in the prism is determined by all its images in the reduction. -/
theorem eq_liftRoots_iff (g : M →* D) :
    g = h.liftRoots f ↔ ∀ x, Ideal.Quotient.mk P.ideal (g x) = f x := by
  refine ⟨fun e x ↦ by rw [e, mk_liftRoots], fun e ↦ ?_⟩
  apply h.bijective_mk_comp_monoidHom.injective
  exact MonoidHom.ext fun x ↦ (e x).trans (h.mk_liftRoots f x).symm

/-- Lifting commutes with maps of prisms. -/
theorem map_liftRoots (k : Q.IsBounded) (g : Prism.Hom P Q) (x : M) :
    g (h.liftRoots f x) =
      k.liftRoots ((Ideal.quotientMap (I := P.ideal) Q.ideal g.toRingHom
        (Ideal.map_le_iff_le_comap.mp g.map_ideal_le)).toMonoidHom.comp f) x := by
  let F := Ideal.quotientMap (I := P.ideal) Q.ideal g.toRingHom
    (Ideal.map_le_iff_le_comap.mp g.map_ideal_le)
  have e : g.toRingHom.toMonoidHom.comp (h.liftRoots f) = k.liftRoots (F.toMonoidHom.comp f) := by
    rw [eq_liftRoots_iff]
    intro m
    change Ideal.Quotient.mk _ (g.toRingHom (h.liftRoots f m)) = F (f m)
    rw [← h.mk_liftRoots f m]
    exact Ideal.quotientMap_mk.symm
  exact DFunLike.congr_fun e x

/-- Root coordinates have vanishing δ even when the prism has p-torsion. -/
@[simp]
theorem delta_liftRoots (x : M) : delta p (h.liftRoots f x) = 0 := by
  have := h.isAdicComplete
  have : IsHausdorff (span {(p : D)}) D :=
    IsHausdorff.of_le (show span {(p : D)} ≤ span {(p : D)} ⊔ P.ideal from le_sup_left)
  apply delta_eq_zero_of_forall_exists_pow_eq
  intro n
  have hs : Function.Surjective fun m : M ↦ m ^ p :=
    PerfectRing.bijective_frobenius.surjective
  obtain ⟨y, rfl⟩ := hs.iterate n x
  exact ⟨h.liftRoots f y, by rw [pow_iterate, map_pow]⟩

/-- Frobenius scales the root exponent by p. -/
theorem frobenius_liftRoots (x : M) :
    DeltaRing.frobenius p D (h.liftRoots f x) = h.liftRoots f (x ^ p) := by
  rw [map_pow, frobenius_apply_of_delta_eq_zero (h.delta_liftRoots f x)]

/-- A lifted root is in the first Nygaard ideal exactly when its p-th power
vanishes in the reduction. -/
theorem liftRoots_mem_fil_one_iff (x : M) :
    h.liftRoots f x ∈ fil (DeltaRing.frobenius p D) P.ideal 1 ↔ f x ^ p = 0 := by
  rw [mem_fil_iff, pow_one, ← Ideal.Quotient.eq_zero_iff_mem, frobenius_liftRoots,
    mk_liftRoots, map_pow]

end TauCeti.Prism.IsBounded
