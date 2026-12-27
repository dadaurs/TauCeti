/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.TopologicalBasis
public import TauCeti.RingTheory.Prismatic.Bounded

/-!
# Boundedness for prisms with an adic basis

The reduction of a completed divided power algebra can be tested on its
coordinates if the reduction is separated. When the prism ideal is extended
from the coefficient ring, the same bound on p-power torsion works in
both reductions. The descent direction only needs one basis vector.
-/

public section

namespace TauCeti

open Ideal

variable {ι A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {I J : Ideal A}
  (c : AdicBasis ι I B)

namespace AdicBasis

/-- A coefficient of an element of an extended ideal lies in the original ideal. -/
theorem coord_mem_of_mem_map {x : B} (hx : x ∈ J.map (algebraMap A B)) (i : ι) :
    c.coord i x ∈ J := by
  have hx' : x ∈ J • (⊤ : Submodule A B) := by rwa [Ideal.smul_top_eq_map]
  have h := Submodule.smul_top_le_comap_smul_top J (c.coord i) hx'
  rwa [Submodule.mem_comap, Ideal.smul_eq_mul, Ideal.mul_top] at h

include c in
/-- If the quotient is separated, membership in the extended ideal can be
checked coefficient by coefficient. -/
theorem mem_map_iff_forall_coord_mem {K : Ideal B} (hK : K = J.map (algebraMap A B))
    [hs : IsHausdorff I (B ⧸ K)] (x : B) : x ∈ K ↔ ∀ i, c.coord i x ∈ J := by
  constructor
  · intro hx
    exact c.coord_mem_of_mem_map (hK ▸ hx)
  · intro hx
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    refine hs.haus _ fun n ↦ SModEq.zero.mpr ?_
    let L := (Ideal.Quotient.mkₐ A K).toLinearMap
    change x ∈ Submodule.comap L (I ^ n • ⊤)
    refine c.mem_of_coord (Submodule.smul_top_le_comap_smul_top _ L) fun i ↦ ?_
    have he : L (c.coord i x • c.b i) = 0 := by
      change Ideal.Quotient.mk K _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hK, Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ (mem_map_of_mem _ (hx i))
    rw [Submodule.mem_comap, he]
    exact zero_mem _

end AdicBasis

namespace Prism.IsBounded

variable {p : ℕ} [Fact p.Prime] [DeltaRing p A] [DeltaRing p B] {P : Prism p A}
  {Q : Prism p B} (hQ : Q.ideal = P.ideal.map (algebraMap A B))

include c hQ in
/-- Bounded p-power torsion ascends to a prism with an adic basis and
separated reduction, with the original exponent. -/
theorem map_of_adicBasis [IsHausdorff I (B ⧸ Q.ideal)] (h : P.IsBounded) : Q.IsBounded := by
  obtain ⟨k, hk⟩ := P.isBounded_iff_exists_forall_pow_mul_mem.mp h
  refine Q.isBounded_iff_exists_forall_pow_mul_mem.mpr ⟨k, fun m x hx ↦ ?_⟩
  have he (n : ℕ) (i : ι) : c.coord i ((p : B) ^ n * x) = (p : A) ^ n * c.coord i x := by
    rw [← smul_eq_mul ((p : A) ^ n), ← map_smul, Algebra.smul_def, map_pow, map_natCast]
  rw [c.mem_map_iff_forall_coord_mem hQ] at hx ⊢
  intro i
  rw [he]
  exact hk m _ (by rw [← he]; exact hx i)

include c hQ in
/-- A single basis vector detects the torsion bound on the base, even
without separatedness of the extension modulo the prism ideal. -/
theorem of_map_adicBasis (i : ι) (h : Q.IsBounded) : P.IsBounded := by
  obtain ⟨k, hk⟩ := Q.isBounded_iff_exists_forall_pow_mul_mem.mp h
  refine P.isBounded_iff_exists_forall_pow_mul_mem.mpr ⟨k, fun m x hx ↦ ?_⟩
  have he (n : ℕ) : (p : B) ^ n * (x • c.b i) = ((p : A) ^ n * x) • c.b i := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, map_natCast, mul_assoc]
  have h' : (p : B) ^ m * (x • c.b i) ∈ Q.ideal := by
    rw [he, hQ, Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (mem_map_of_mem _ hx)
  have hy := hk m _ h'
  rw [he, hQ] at hy
  simpa only [map_smul, c.coord_b_self, smul_eq_mul, mul_one] using
    c.coord_mem_of_mem_map hy i

end Prism.IsBounded

end TauCeti
