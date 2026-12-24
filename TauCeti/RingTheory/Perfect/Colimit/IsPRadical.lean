/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.Colimit

/-!
# The colimit perfection and `p`-radical maps

Let `p` be a prime and `K` a commutative ring with `p = 0`. The map from `K` to its colimit
perfection `K → K^{1/p} → K^{1/p²} → ⋯` is `p`-radical (Mathlib's `IsPRadical`) with perfect target,
and it is the only such map: every `p`-radical map `i : K →+* L` to a perfect ring identifies `L`
with the colimit perfection of `K` (`TauCeti.ColimitPerfection.equivOfIsPRadical`). Mathlib's
`PerfectRing.equiv` is the corresponding statement for rings with an exponential characteristic; the
version here has no such assumption, so it applies to the zero ring.

## Main declarations

* `IsPRadical.of_ringEquiv`: a ring isomorphism is `p`-radical.
* `TauCeti.ColimitPerfection.equivOfIsPRadical`: the isomorphism from the colimit perfection of `K`
  to a perfect `p`-radical extension of `K`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 3.
-/

public section

universe u v

/-- A ring isomorphism is `p`-radical. -/
theorem IsPRadical.of_ringEquiv {K L : Type*} [CommSemiring K] [CommSemiring L] {p : ℕ}
    (e : K ≃+* L) :
    IsPRadical (e : K →+* L) p where
  pow_mem' x := ⟨0, e.symm x, by simp⟩
  ker_le' x hx := by
    rw [(e.injective.eq_iff' (map_zero e)).1 hx]
    exact zero_mem _

namespace TauCeti.ColimitPerfection

variable {K : Type u} {L : Type v} [CommRing K] [CommRing L] {p : ℕ} [Fact p.Prime]

/-- **The colimit perfection is the only perfect `p`-radical extension.** If `p = 0` in `K` and
`i : K →+* L` is `p`-radical with `L` a perfect ring, then `L` is the colimit perfection of `K`:
the extension of `i` to the colimit perfection is an isomorphism. The ring `L` may be zero. -/
noncomputable def equivOfIsPRadical (i : K →+* L) [IsPRadical i p] [PerfectRing L p]
    (hK : (p : K) = 0) : ColimitPerfection K p hK ≃+* L :=
  let e := IsPRadical.liftEquiv i p hK (M := ColimitPerfection K p hK)
  .ofRingHom (lift hK i) (e (of K p hK))
    ((IsPRadical.liftEquiv i p hK).symm.injective <| by
      rw [IsPRadical.liftEquiv_symm_apply, IsPRadical.liftEquiv_symm_apply, RingHom.comp_assoc,
        IsPRadical.liftEquiv_comp, lift_comp_of, RingHom.id_comp])
    (hom_ext <| by
      rw [RingHom.comp_assoc, lift_comp_of, IsPRadical.liftEquiv_comp, RingHom.id_comp])

/-- The isomorphism from the colimit perfection of `K` to a perfect `p`-radical extension `L`
restricts to the given map on `K`. -/
@[simp]
theorem equivOfIsPRadical_comp_of (i : K →+* L) [IsPRadical i p] [PerfectRing L p]
    (hK : (p : K) = 0) : (equivOfIsPRadical i hK : _ →+* L).comp (of K p hK) = i :=
  lift_comp_of i

end TauCeti.ColimitPerfection
