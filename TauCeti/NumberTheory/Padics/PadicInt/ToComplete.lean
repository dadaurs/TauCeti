/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.PadicInt.AdicCompletion
public import TauCeti.NumberTheory.Padics.PadicInt.Basic
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Module
public import TauCeti.Topology.Algebra.Ring.Compact

/-!
# The canonical scalar map to a p-adically complete ring

For a ring complete and separated for the powers of p, the canonical map from
the p-adic integers is obtained by completion of the integer map. It is the
unique continuous ring map when the target has its p-adic topology.
-/

public noncomputable section

namespace PadicInt

variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]

/-- The scalar map to a p-adically complete commutative ring. -/
def toComplete [IsAdicComplete (Ideal.span {(p : R)}) R] : ℤ_[p] →+* R := by
  let I := Ideal.span {(p : ℤ)}
  let J := Ideal.span {(p : R)}
  let f := Algebra.ofId ℤ R
  have hf : I ≤ J.comap f := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact (AdicCompletion.ofAlgEquiv J).symm.toRingEquiv.toRingHom.comp
    ((AdicCompletion.mapₐ f hf).toRingHom.comp (adicCompletionRingEquiv p).toRingHom)

variable {p R} [t : TopologicalSpace R]

/-- Every ring homomorphism out of the p-adic integers is continuous for the
p-adic topology on the target. -/
theorem continuous_ringHom_of_padic (hR : t = (Ideal.span {(p : R)}).adicTopology)
    (f : ℤ_[p] →+* R) : Continuous f := by
  let I := Ideal.span {(p : ℤ)}
  have hp : (inferInstance : TopologicalSpace ℤ_[p]) = I.adicModuleTopology ℤ_[p] := by
    rw [← Ideal.adicTopology_map_algebraMap, show I = Ideal.span {(p : ℤ)} from rfl,
      Ideal.map_span, Set.image_singleton, map_natCast, ← maximalIdeal_eq_span_p]
    exact IsLocalRing.isAdic_maximalIdeal _
  have ht : t = I.adicModuleTopology R := by
    rw [← Ideal.adicTopology_map_algebraMap, show I = Ideal.span {(p : ℤ)} from rfl,
      Ideal.map_span, Set.image_singleton, map_natCast, hR]
  have h := LinearMap.continuous_adicModuleTopology f.toAddMonoidHom.toIntLinearMap I
  rw [← hp, ← ht] at h
  exact h

variable [IsAdicComplete (Ideal.span {(p : R)}) R]

theorem continuous_toComplete (hR : t = (Ideal.span {(p : R)}).adicTopology) :
    Continuous (toComplete p R) :=
  continuous_ringHom_of_padic hR _

/-- Uniqueness follows from the density of the integers. -/
theorem toComplete_unique [T2Space R] (hR : t = (Ideal.span {(p : R)}).adicTopology)
    (f : ℤ_[p] →+* R) : f = toComplete p R := by
  apply DFunLike.coe_injective
  refine denseRange_intCast.equalizer (continuous_ringHom_of_padic hR f)
    (continuous_toComplete hR) ?_
  funext z
  simp

end PadicInt
