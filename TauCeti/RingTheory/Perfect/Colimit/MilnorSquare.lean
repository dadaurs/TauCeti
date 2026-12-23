/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.Colimit
public import TauCeti.RingTheory.Pullback

/-!
# Milnor squares of colimit perfections

Let `p` be a prime and `A` a commutative ring with `p = 0`, with colimit perfection `A_perf`.
Passing to colimit perfections turns the square of quotients of `A` by two ideals whose product is
nilpotent into a fibre product square of rings, although the square of quotients itself is a fibre
product only when the two ideals meet in zero.

Precisely, let `g₁ : A →+* B₁` and `g₂ : A →+* B₂` be surjective with
`ker g₁ * ker g₂ ≤ nilradical A`, and let `q₁ : B₁ →+* B` and `q₂ : B₂ →+* B` satisfy
`q₁ ∘ g₁ = q₂ ∘ g₂`, with the kernel of this composite contained in `ker g₁ ⊔ ker g₂`. Then

```
  A_perf  ──▶ B₁_perf
    │           │
    ▼           ▼
  B₂_perf ──▶ B_perf
```

is a fibre product square: the map `A_perf →+* B₁_perf ×_{B_perf} B₂_perf` to Mathlib's
`RingHom.pullback` is bijective (`TauCeti.ColimitPerfection.bijective_pullbackLift_map`). The case
of two ideals `J₁` and `J₂` of `A` with `J₁ * J₂ ≤ nilradical A`, the quotients `A ⧸ J₁` and
`A ⧸ J₂`, and `B = A ⧸ J₁ ⊔ J₂` is
`TauCeti.ColimitPerfection.bijective_pullbackLift_map_quotientMk`. The two maps out of `A_perf`
are surjective (`TauCeti.ColimitPerfection.map_surjective`), and so are the other two when `q₁`
and `q₂` are, so this is a Milnor square: finitely generated projective modules over `A_perf` are
obtained by patching modules over `B₁_perf` and `B₂_perf` along an isomorphism over `B_perf`.
Geometrically, a perfect affine scheme covered by two closed subschemes is their union along
their intersection, and vector bundles glue along it.

Two facts about kernels give the result. The class of `x` in any copy of `A` vanishes in `A_perf`
exactly when `x` is nilpotent (`TauCeti.ColimitPerfection.ker_mk`), so the kernels of
`A_perf → B₁_perf` and `A_perf → B₂_perf` meet in zero exactly when `ker g₁ * ker g₂` consists of
nilpotents (`TauCeti.ColimitPerfection.ker_map_inf_ker_map_eq_bot_iff`). And taking the kernel of
the induced map of colimit perfections commutes with sums of kernels
(`TauCeti.ColimitPerfection.ker_map_eq_ker_map_sup_ker_map`): if `x ^ p ^ k = a + b` then the
class of `x` is the sum of the `p ^ k`-th roots of the classes of `a` and `b`. So the sum of the
two kernels in `A_perf` is again the kernel of a map to a perfect ring, with no radical to take:
it is the kernel of `A_perf → B_perf` when `ker (q₁ ∘ g₁) = ker g₁ ⊔ ker g₂`. This is the form
that `Ideal.IsRadical.sup`, on sums of radical ideals of a perfect ring, takes for these kernels.

## Main results

* `TauCeti.ColimitPerfection.ker_mk`: the kernel of `mk A p hA n` is the nilradical of `A`.
* `TauCeti.ColimitPerfection.mk_mem_ker_map_iff`: the class of `x` is in the kernel of the map
  induced by `g` exactly when some `x ^ p ^ k` is in the kernel of `g`.
* `TauCeti.ColimitPerfection.ker_map_inf_ker_map_eq_bot_iff`: the kernels of the maps induced by
  `g₁` and `g₂` meet in zero exactly when `ker g₁ * ker g₂ ≤ nilradical A`.
* `TauCeti.ColimitPerfection.ker_map_eq_ker_map_sup_ker_map`: if `ker g = ker g₁ ⊔ ker g₂`, the
  same holds for the induced maps of colimit perfections.
* `TauCeti.ColimitPerfection.bijective_pullbackLift_map`: the square of colimit perfections above
  is a fibre product square.
* `TauCeti.ColimitPerfection.bijective_pullbackLift_map_quotientMk`: the case of the quotients by
  two ideals whose product is contained in the nilradical.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 3.1 and Lemma 3.4 (perfections), and Theorem 4.1 (descent of vector
  bundles on perfect schemes for the v-topology, of which patching along a cover by two closed
  subschemes is a case).
* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §2
  (projective modules over a fibre product of rings).
-/

public section

namespace TauCeti.ColimitPerfection

open RingHom (ker)

variable {p : ℕ} [hp : Fact p.Prime] {A B B₁ B₂ : Type*} [CommRing A] [CommRing B] [CommRing B₁]
  [CommRing B₂] {hA : (p : A) = 0} {hB : (p : B) = 0} {hB₁ : (p : B₁) = 0} {hB₂ : (p : B₂) = 0}

/-! ## Kernels of maps of colimit perfections -/

variable (hA) in
/-- The class of `x` in the `n`-th copy of `A` vanishes in the colimit perfection exactly when `x`
is nilpotent. -/
@[simp]
theorem ker_mk (n : ℕ) : ker (mk A p hA n) = nilradical A := by
  ext x
  rw [RingHom.mem_ker, mk_eq_zero_iff, ← mem_pNilradical, pNilradical_prime hp.out]

/-- The class of `x` in the `n`-th copy of `A` is in the kernel of the map of colimit perfections
induced by `g` exactly when some power `x ^ p ^ k` is in the kernel of `g`. -/
theorem mk_mem_ker_map_iff {g : A →+* B} {n : ℕ} {x : A} :
    mk A p hA n x ∈ ker (map hA hB g) ↔ ∃ k : ℕ, x ^ p ^ k ∈ ker g := by
  simp only [RingHom.mem_ker, map_mk, mk_eq_zero_iff, map_pow]

/-- The kernel of the map of colimit perfections induced by `g` is monotone in the kernel of
`g`. -/
theorem ker_map_le_ker_map {g : A →+* B} {g₁ : A →+* B₁} (h : ker g₁ ≤ ker g) :
    ker (map hA hB₁ g₁) ≤ ker (map hA hB g) := by
  intro z hz
  obtain ⟨n, x, rfl⟩ := exists_eq_mk z
  exact mk_mem_ker_map_iff.mpr ((mk_mem_ker_map_iff.mp hz).imp fun _ hk ↦ h hk)

/-- The kernels of the maps of colimit perfections induced by `g₁` and `g₂` meet in zero exactly
when the product of the kernels of `g₁` and `g₂` consists of nilpotent elements. -/
theorem ker_map_inf_ker_map_eq_bot_iff {g₁ : A →+* B₁} {g₂ : A →+* B₂} :
    ker (map hA hB₁ g₁) ⊓ ker (map hA hB₂ g₂) = ⊥ ↔ ker g₁ * ker g₂ ≤ nilradical A := by
  refine ⟨fun h ↦ Ideal.mul_le.mpr fun x hx y hy ↦ ?_, fun h ↦ eq_bot_iff.mpr fun z hz ↦ ?_⟩
  · have hxy : mk A p hA 0 (x * y) ∈ ker (map hA hB₁ g₁) ⊓ ker (map hA hB₂ g₂) :=
      ⟨mk_mem_ker_map_iff.mpr ⟨0, by simpa using Ideal.mul_mem_right y _ hx⟩,
        mk_mem_ker_map_iff.mpr ⟨0, by simpa using Ideal.mul_mem_left _ x hy⟩⟩
    rwa [h, Ideal.mem_bot, ← RingHom.mem_ker, ker_mk] at hxy
  · obtain ⟨n, x, rfl⟩ := exists_eq_mk z
    obtain ⟨k₁, hk₁⟩ := mk_mem_ker_map_iff.mp hz.1
    obtain ⟨k₂, hk₂⟩ := mk_mem_ker_map_iff.mp hz.2
    have hx : x ^ (p ^ k₁ + p ^ k₂) ∈ nilradical A := pow_add x _ _ ▸ h (Ideal.mul_mem_mul hk₁ hk₂)
    rw [Ideal.mem_bot, ← RingHom.mem_ker, ker_mk]
    exact mem_nilradical.mpr (mem_nilradical.mp hx).of_pow

/-- If the kernel of `g` is contained in the sum of the kernels of `g₁` and `g₂`, then the same
holds for the induced maps of colimit perfections: a `p ^ k`-th root of `a + b` is the sum of
`p ^ k`-th roots of `a` and `b`. -/
theorem ker_map_le_ker_map_sup_ker_map {g : A →+* B} {g₁ : A →+* B₁} {g₂ : A →+* B₂}
    (h : ker g ≤ ker g₁ ⊔ ker g₂) :
    ker (map hA hB g) ≤ ker (map hA hB₁ g₁) ⊔ ker (map hA hB₂ g₂) := by
  intro z hz
  obtain ⟨n, x, rfl⟩ := exists_eq_mk z
  obtain ⟨k, hk⟩ := mk_mem_ker_map_iff.mp hz
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h hk)
  rw [← mk_add_apply_pow_pow n k x, ← hab, map_add]
  exact Submodule.add_mem_sup (mk_mem_ker_map_iff.mpr ⟨0, by simpa using ha⟩)
    (mk_mem_ker_map_iff.mpr ⟨0, by simpa using hb⟩)

/-- If the kernel of `g` is the sum of the kernels of `g₁` and `g₂`, then the same holds for the
induced maps of colimit perfections. In particular the sum of the kernels of two maps of colimit
perfections is again such a kernel, although a sum of two radical ideals of a general ring need
not be radical. Compare `Ideal.IsRadical.sup` for perfect rings of exponential characteristic `p`,
which the colimit perfection of the zero ring is not. -/
theorem ker_map_eq_ker_map_sup_ker_map {g : A →+* B} {g₁ : A →+* B₁} {g₂ : A →+* B₂}
    (h : ker g = ker g₁ ⊔ ker g₂) :
    ker (map hA hB g) = ker (map hA hB₁ g₁) ⊔ ker (map hA hB₂ g₂) :=
  le_antisymm (ker_map_le_ker_map_sup_ker_map h.le)
    (sup_le (ker_map_le_ker_map (le_sup_left.trans h.ge))
      (ker_map_le_ker_map (le_sup_right.trans h.ge)))

/-! ## The fibre product square -/

/-- **The Milnor square of colimit perfections.** Let `g₁ : A →+* B₁` and `g₂ : A →+* B₂` be
surjective ring homomorphisms such that `ker g₁ * ker g₂` consists of nilpotent elements, and let
`q₁ : B₁ →+* B` and `q₂ : B₂ →+* B` satisfy `q₁ ∘ g₁ = q₂ ∘ g₂`, with the kernel of this composite
contained in `ker g₁ ⊔ ker g₂`. Then the colimit perfection of `A` is the fibre product of those of
`B₁` and `B₂` over that of `B`. -/
theorem bijective_pullbackLift_map {g₁ : A →+* B₁} {g₂ : A →+* B₂} {q₁ : B₁ →+* B}
    {q₂ : B₂ →+* B} (hq : q₁.comp g₁ = q₂.comp g₂) (hg₁ : Function.Surjective g₁)
    (hg₂ : Function.Surjective g₂) (hmul : ker g₁ * ker g₂ ≤ nilradical A)
    (hsup : ker (q₁.comp g₁) ≤ ker g₁ ⊔ ker g₂) :
    Function.Bijective ((map hB₁ hB q₁).pullbackLift (map hB₂ hB q₂) (map hA hB₁ g₁)
      (map hA hB₂ g₂) (by rw [← map_comp, ← map_comp, hq])) := by
  refine ⟨(RingHom.injective_iff_ker_eq_bot _).mpr ?_, ?_⟩
  · rw [RingHom.ker_pullbackLift, ker_map_inf_ker_map_eq_bot_iff.mpr hmul]
  · rw [RingHom.pullbackLift_surjective_iff _ (map_surjective hA hB₁ hg₁)
      (map_surjective hA hB₂ hg₂), ← map_comp]
    exact ker_map_le_ker_map_sup_ker_map hsup

/-- **The Milnor square of the colimit perfections of two quotients.** For ideals `J₁` and `J₂` of
`A` whose product consists of nilpotent elements, the colimit perfection of `A` is the fibre
product of those of `A ⧸ J₁` and `A ⧸ J₂` over that of `A ⧸ J₁ ⊔ J₂`. -/
theorem bijective_pullbackLift_map_quotientMk {J₁ J₂ : Ideal A} (h : J₁ * J₂ ≤ nilradical A)
    (h₁ : (p : A ⧸ J₁) = 0) (h₂ : (p : A ⧸ J₂) = 0) (h₁₂ : (p : A ⧸ J₁ ⊔ J₂) = 0) :
    Function.Bijective
      ((map h₁ h₁₂ (Ideal.Quotient.factor le_sup_left)).pullbackLift
        (map h₂ h₁₂ (Ideal.Quotient.factor le_sup_right))
        (map hA h₁ (Ideal.Quotient.mk J₁)) (map hA h₂ (Ideal.Quotient.mk J₂))
        (by rw [← map_comp, ← map_comp, Ideal.Quotient.factor_comp_mk,
          Ideal.Quotient.factor_comp_mk])) :=
  bijective_pullbackLift_map
    (by rw [Ideal.Quotient.factor_comp_mk, Ideal.Quotient.factor_comp_mk])
    Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective
    (by rwa [Ideal.mk_ker, Ideal.mk_ker])
    (by rw [Ideal.Quotient.factor_comp_mk, Ideal.mk_ker, Ideal.mk_ker, Ideal.mk_ker])

end TauCeti.ColimitPerfection
