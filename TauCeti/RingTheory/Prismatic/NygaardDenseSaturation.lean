/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardClosedImage
public import TauCeti.RingTheory.Prismatic.NygaardBoundedBaseChange

-- Cancel the parameter modulo the next power and unfold the dense kernel condition.
import all TauCeti.RingTheory.Prismatic.NygaardClosedRecognition

/-!
# Saturation of the divided image from a dense kernel bound

In the transversal case the mod-`p` calculation used to recognize the
closed convolution also implies `p`-torsionfreeness of the actual
divided cokernels. In particular it supplies the source bound needed
for completed flat base change without identifying conjugate steps.
-/

public noncomputable section

open Ideal

namespace TauCeti.Prismatic.Nygaard

variable {D : Type*} [CommRing D] {θ : D →+* D} {r d : D} (hd : IsRegular d)
  (hr : θ r = r) (ht : ∀ x : D, d ∣ r * x → d ∣ x)
  (M : ℕ → Ideal D) (hM : ∀ i, M i ≤ fil θ (span {d}) i)
  (hK : ModKernel θ r hd M hM) (ha : Antitone M)
  (hθ : span {r} ⊔ span {d} ≤ (span {r} ⊔ span {d}).comap θ)
  (hD : IsDerivedComplete (span {r}) D) (hzero : M 0 = ⊤)

local notation "I" => (span (singleton r) ⊔ span (singleton d))
local notation "J" n:max => (span (singleton r) ^ n ⊔ span (singleton d))
local notation "N" i:max => fil θ (span (singleton d)) i
local notation "F" => dividedFrobenius θ hd

include hr ht hK ha hθ hD hzero in
/-- The actual divided image is saturated with respect to the parameter. -/
theorem ModKernel.saturated (i : ℕ) (w : D)
    (hw : Ideal.Quotient.mk (span {d}) (r * w) ∈ Set.range (grDividedFrobenius θ hd i)) :
    Ideal.Quotient.mk (span {d}) w ∈ Set.range (grDividedFrobenius θ hd i) := by
  apply ModKernel.mem_range_of_approx hd hr ht M hM hK ha hθ hD
  intro n
  obtain ⟨x, hx, he⟩ := (ModKernel.mem_range_iff hd hr ht M hM hK ha hθ hD hzero i
    (r * w)).mp hw (n + 1)
  have h : F i x ∈ I :=
    ((I).sub_mem_iff_left ((I).mul_mem_right w
      (Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))))).mp
        ((show J(n + 1) ≤ I from sup_le_sup_right
          (Ideal.pow_le_self (Nat.succ_ne_zero n)) _) he)
  obtain ⟨y, hy, z, hz, hxz⟩ := hK i ⟨_, hx⟩ h
  let v : N i := ⟨y, hM i (ha i.le_succ hy)⟩
  let u : N i := ⟨z, hM i hz⟩
  have hxu : x = v + r • u := Subtype.ext hxz
  have hv : F i v ∈ J(n + 1) :=
    Submodule.mem_sup_right ((dividedFrobenius_mem_span_singleton_iff hd v).mpr (hM _ hy))
  refine ⟨u, hz, cancel_mem_sup_pow ht n _ ?_⟩
  rw [hxu, map_add, map_smulₛₗ, hr, smul_eq_mul] at he
  have hh := (J(n + 1)).sub_mem he hv
  rwa [sub_right_comm, add_sub_cancel_left, ← mul_sub] at hh

include hr ht hK ha hθ hD hzero in
theorem ModKernel.smul_eq_zero (i : ℕ)
    (x : twist θ (D ⧸ span {d}) ⧸ (gradeToTwist θ hd i).hom.range) (hx : r • x = 0) :
    x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (show D ⧸ span {d} from y)
  rw [← map_smul] at hx
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  have hy : r • y ∈ (gradeToTwist θ hd i).hom.range :=
    (Submodule.Quotient.mk_eq_zero _).mp hx
  have h : Ideal.Quotient.mk (span {d}) (r * w) = (show D ⧸ span {d} from r • y) := by
    change _ = Ideal.Quotient.mk (span {d}) (θ r) * (show D ⧸ span {d} from y)
    rw [hr, map_mul, hw]
  change (show D ⧸ span {d} from y) ∈ Set.range (grDividedFrobenius θ hd i)
  rw [← hw]
  apply ModKernel.saturated hd hr ht M hM hK ha hθ hD hzero
  rw [h]
  exact hy

end TauCeti.Prismatic.Nygaard

namespace TauCeti.Prism.Orientation

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A] {P : Prism p A}
  (d : P.Orientation)

local notation "φ" => DeltaRing.frobenius p A

theorem dvd_of_transversal (ht : P.IsTransversal) (x : A)
    (hx : d.gen ∣ (p : A) * x) : d.gen ∣ x := by
  have h := P.isTransversal_iff.mp ht
  rw [d.ideal_eq] at h
  rw [← mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
  rw [map_mul, map_natCast] at hx
  exact h (hx.trans (mul_zero _).symm)

/-- A mod-`p` kernel bound on a dense family is enough for every
actual divided cokernel to have torsion exponent zero. -/
theorem boundedCokernel_of_modKernel (ht : P.IsTransversal)
    (M : ℕ → Ideal A) (hM : ∀ n, M n ≤ fil φ (span {d.gen}) n)
    (hK : ModKernel φ (p : A) d.isRegular M hM) (ha : Antitone M) (hzero : M 0 = ⊤)
    (n : ℕ) : d.BoundedCokernel n := by
  have hφ := P.le_comap_frobenius
  rw [d.ideal_eq] at hφ
  refine ⟨0, fun x hx ↦ ?_⟩
  rw [pow_one] at hx
  rw [pow_zero, one_smul]
  exact ModKernel.smul_eq_zero d.isRegular (map_natCast _ _) (d.dvd_of_transversal ht)
    M hM hK ha hφ (P.isDerivedComplete.of_le le_sup_left) hzero n x hx

end TauCeti.Prism.Orientation
