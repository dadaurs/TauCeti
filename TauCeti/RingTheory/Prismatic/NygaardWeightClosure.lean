/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardWeightInduction

/-!
# Closed formula for weighted Nygaard ideals

The ambient residue presentation determines the Nygaard ideals as
closures of scalar spans. Closure uses the preimage coefficient `e`
and the fixed parameter. Only the target thickenings by powers of `d`
need to be separated.
-/

public noncomputable section

open Ideal
open scoped Pointwise

namespace TauCeti.Prismatic.Nygaard

variable {D R ι : Type*} [CommRing D] [CommRing R] [Algebra R D]
  {θ : D →+* D} {r d : D} {e s : R} (hd : IsRegular d)
  (hr : θ r = r) (ht : ∀ x : D, d ∣ r * x → d ∣ x)
  (he : θ (algebraMap R D e) = d) (hs : algebraMap R D s = r)

local notation "N" => fil θ (span (singleton d))
local notation "P" i:max => Submodule.restrictScalars R (N i)
local notation "J" => (span (singleton r) ⊔ span (singleton (algebraMap R D e)))
local notation "I" => (span (singleton r) ⊔ span (singleton d))

include hs in
/-- Iterating residue generation gives approximations at every precision. -/
theorem pair_approx (Q W : Submodule R D) (h : Q ≤ W ⊔ (e • Q ⊔ s • Q)) (n : ℕ) :
    Q ≤ W ⊔ (J ^ n).restrictScalars R := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (h hx)
    obtain ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hb
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (ih hy)
    obtain ⟨t, ht', w, hw, rfl⟩ := Submodule.mem_sup.mp (ih hz)
    change a + (e • (u + v) + s • (t + w)) ∈ _
    refine Submodule.mem_sup.mpr ⟨_, W.add_mem ha (W.add_mem (W.smul_mem e hu)
      (W.smul_mem s ht')), e • v + s • w, ?_, by rw [smul_add, smul_add]; abel⟩
    change e • v + s • w ∈ J ^ (n + 1)
    rw [Algebra.smul_def, Algebra.smul_def, hs, pow_succ']
    exact Ideal.add_mem _ (Ideal.mul_mem_mul (mem_sup_right (mem_span_singleton_self _)) hv)
      (Ideal.mul_mem_mul (mem_sup_left (mem_span_singleton_self _)) hw)

include hd hr ht he in
theorem fil_closed_pair (hD : IsDerivedComplete (span {r}) D) (i : ℕ) :
    (⨅ n : ℕ, P i ⊔ (J ^ n).restrictScalars R) = P i := by
  refine le_antisymm (fun x hx ↦ ?_) (le_iInf fun _ ↦ le_sup_left)
  have him : Ideal.map θ (J) = I := by
    rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton,
      Set.image_singleton, hr, he]
  change x ∈ N i
  rw [mem_fil_iff]
  have hcl := iInf_fil_sup_pow (φ := RingHom.id D) hd (dvd_pow_mul_of_transverse ht)
    (by rw [Ideal.comap_id]) hD i
  suffices θ x ∈ fil (RingHom.id D) (span {d}) i from
    (mem_fil_iff (φ := RingHom.id D) (x := θ x)).mp this
  rw [← hcl, Submodule.mem_iInf]
  intro n
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp ((Submodule.mem_iInf _).mp hx n)
  have hb' := Ideal.mem_map_of_mem θ (show b ∈ J ^ n from hb)
  rw [Ideal.map_pow, him] at hb'
  rw [map_add]
  have ha' := mem_fil_iff.mp (show a ∈ N i from ha)
  exact Submodule.mem_sup.mpr ⟨θ a, mem_fil_iff.mpr ha', _, hb', rfl⟩

variable (w : ι → ℕ) (u U : ι → D) (hU : ∀ a, d ^ w a * U a = θ (u a))
  {K : Type*} [CommRing K] [Algebra K (D ⧸ (span {r} ⊔ span {d}))]
  (σ : R →+* K)
  (hσ : ∀ a : R, algebraMap K (D ⧸ (span {r} ⊔ span {d})) (σ a) =
    Ideal.Quotient.mk (span {r} ⊔ span {d}) (θ (algebraMap R D a)))
  (hk : RingHom.ker σ ≤ span {s} ⊔ span {e})
  (hind : LinearIndependent K (fun a ↦ Ideal.Quotient.mk (span {r} ⊔ span {d}) (U a)))
  (hgen : (⊤ : Submodule R D) ≤ Submodule.span R (Set.range u) ⊔
    (e • (⊤ : Submodule R D) ⊔ s • (⊤ : Submodule R D)))

include hd hr ht he hs hU hσ hk hind hgen in
/-- The completed-sum formula with exponent `max(n - w, 0)`. -/
theorem fil_eq_closed_weightLift (hD : IsDerivedComplete (span {r}) D) (i : ℕ) :
    P i = ⨅ n : ℕ, Submodule.span R (Set.range (weightLift e w u i)) ⊔
      (J ^ n).restrictScalars R := by
  refine le_antisymm (le_iInf (pair_approx hs _ _
    (weightLift_generate hd hr ht he hs w u U hU σ hσ hk hind hgen i))) ?_
  have hw : Submodule.span R (Set.range (weightLift e w u i)) ≤ P i := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact weightLift_mem he w u U hU i a
  exact (iInf_mono fun n ↦ sup_le_sup_right hw ((J ^ n).restrictScalars R)).trans
    (fil_closed_pair hd hr ht he hD i).le

end TauCeti.Prismatic.Nygaard
