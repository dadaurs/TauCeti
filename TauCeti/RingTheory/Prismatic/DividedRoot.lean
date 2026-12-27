/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.DividedRootTower
public import TauCeti.RingTheory.Prismatic.NygaardGamma
public import TauCeti.RingTheory.Prismatic.RootLift
import TauCeti.RingTheory.Prismatic.Orientation

/-!
# Divided coordinates in a q-oriented prism

A rank-one element `x` in the first Nygaard ideal gives a canonical tower
starting with `x` and `γ(x)`. Every map of prisms preserves these divided
coordinates. Only the initial denominator has to be cancelled, and its
regularity follows from the prism axioms.

Compatible roots in the reduction supply such elements whenever their
p-th powers vanish. This applies to the shift by one root in the coordinate
example of Bhatt and Scholze, *Prisms and prismatic cohomology*, §12.2.
-/

public noncomputable section

namespace TauCeti.Prism

open Ideal QCrys DeltaRing Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {D E : Type*} [CommRing D] [CommRing E]
  [DeltaRing p D] [DeltaRing p E] {P : Prism p D} {Q : Prism p E} {q x : D}
  (hI : P.ideal = span {qInteger q p})
  (hx : x ∈ fil (DeltaRing.frobenius p D) P.ideal 1) (hδ : delta p x = 0)

/-- The datum generating all higher divided coordinates for a rank-one element. -/
def qRootDatum (hI : P.ideal = span {qInteger q p})
    (hx : x ∈ fil (DeltaRing.frobenius p D) P.ideal 1) (hδ : delta p x = 0) :
    RootDatum p D where
  d := qInteger q p
  x := x
  y := gamma p q x
  c := 0
  distinguished := (⟨_, hI⟩ : Orientation P).isDistinguished
  mem_jacobson := P.ideal_le_jacobson (hI.symm ▸ mem_span_singleton_self _)
  natCast_mem_jacobson := P.natCast_mem_jacobson
  pow_eq := by
    rw [hI, fil_one_qInteger] at hx
    simpa only [hδ, add_zero, frobenius_apply_of_delta_eq_zero hδ] using
      (pAnalog_mul_gamma hx).symm
  delta_eq := hδ.trans (zero_mul _).symm

/-- The denominator is the q-integer of the orientation. -/
@[simp]
theorem qRootDatum_d : (qRootDatum hI hx hδ).d = qInteger q p := by rfl

/-- The initial δ-coefficient vanishes for a rank-one element. -/
@[simp]
theorem qRootDatum_c : (qRootDatum hI hx hδ).c = 0 := by rfl

/-- The zeroth coordinate is the original element. -/
@[simp]
theorem qRootDatum_x : (qRootDatum hI hx hδ).x = x := by rfl

/-- The first coordinate is the q-divided power. -/
@[simp]
theorem qRootDatum_y : (qRootDatum hI hx hδ).y = gamma p q x := by rfl

/-- The accumulated denominators for the p-power subsequence of the tower. -/
theorem pow_eq_prod_mul_qRootDatum_coord (n : ℕ) :
    x ^ p ^ n =
      (∏ i ∈ Finset.range n, ((DeltaRing.frobenius p D)^[i] (qInteger q p)) ^
        (p ^ (n - 1 - i))) * (qRootDatum hI hx hδ).coord n := by
  simpa only [RootDatum.coord_zero, qRootDatum_x, qRootDatum_d, zero_add] using
    (qRootDatum hI hx hδ).pow_pow_coord 0 n

/-- At a rank-one parameter every successive denominator is another q-integer. -/
theorem iterate_frobenius_qInteger (hq : delta p q = 0) (n : ℕ) :
    (DeltaRing.frobenius p D)^[n] (qInteger q p) = qInteger (q ^ p ^ n) p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_qInteger, map_pow,
      frobenius_apply_of_delta_eq_zero hq, ← pow_mul, ← pow_succ']

include hI hx hδ in
/-- The explicit product of cyclotomic factors dividing each p-power of a rank-one
coordinate. No regularity of the higher factors is needed. -/
theorem prod_qInteger_dvd_pow_pow (hq : delta p q = 0) (n : ℕ) :
    (∏ i ∈ Finset.range n, qInteger (q ^ p ^ i) p ^ p ^ (n - 1 - i)) ∣ x ^ p ^ n := by
  refine ⟨(qRootDatum hI hx hδ).coord n, ?_⟩
  simpa only [iterate_frobenius_qInteger hq] using pow_eq_prod_mul_qRootDatum_coord hI hx hδ n

variable (g : Hom P Q)

include hI in
/-- Rigidity transports the q-orientation along a prism morphism. -/
theorem Hom.ideal_eq_span_qInteger : Q.ideal = span {qInteger (g q) p} := by
  rw [← g.map_ideal_eq, hI, Ideal.map_span, Set.image_singleton, map_qInteger]
  rfl

include hx in
/-- A morphism of prisms carries the first Nygaard ideal into the first Nygaard ideal. -/
theorem Hom.mem_fil_one : g x ∈ fil (DeltaRing.frobenius p E) Q.ideal 1 :=
  fil_le_comap_fil g.comp_frobenius g.map_ideal_le 1 hx

include hδ in
/-- Vanishing of δ is preserved along prism morphisms. -/
theorem Hom.delta_eq_zero : delta p (g x) = 0 := by rw [← g.map_delta, hδ, map_zero]

/-- Every divided coordinate commutes with maps of prisms, with no assumption
of regularity on the Frobenius images of the orientation. -/
theorem Hom.map_qRootDatum_coord (n : ℕ) :
    g ((qRootDatum hI hx hδ).coord n) =
      (qRootDatum (g.ideal_eq_span_qInteger hI) (g.mem_fil_one hx)
        (g.delta_eq_zero hδ)).coord n := by
  have hr : IsRegular (qInteger (g q) p) :=
    (⟨_, g.ideal_eq_span_qInteger hI⟩ : Orientation Q).isRegular
  have he : x ∈ frobeniusPreimageIdeal p q := by rw [← fil_one_qInteger, ← hI]; exact hx
  exact RootDatum.map_coord _ _ g.isDeltaMap (map_qInteger g.toRingHom q p)
    (map_zero g.toRingHom) rfl (g.isDeltaMap.map_gamma hr he) n

namespace IsBounded

variable {M : Type*} [CommMonoid M] [PerfectRing M p]
  (h : P.IsBounded) (f : M →* D ⧸ P.ideal) {m : M}

include hI h in
/-- Compatible roots of a nilpotent coordinate in the reduction have integral
divided coordinates at every p-power index. -/
theorem prod_qInteger_dvd_pow_pow_liftRoots (hq : delta p q = 0) (hm : f m ^ p = 0)
    (n : ℕ) :
    (∏ i ∈ Finset.range n, qInteger (q ^ p ^ i) p ^ p ^ (n - 1 - i)) ∣
      h.liftRoots f m ^ p ^ n :=
  prod_qInteger_dvd_pow_pow hI ((h.liftRoots_mem_fil_one_iff f m).mpr hm)
    (h.delta_liftRoots f m) hq n

end IsBounded
end TauCeti.Prism
