/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Basic

/-!
# A pointwise criterion for semiampleness

A line bundle `L` on a scheme is semiample if a single positive power `L^{⊗ n}` has, at every point,
a global section that does not vanish there. On a quasi-compact scheme the exponent may depend on
the point: finitely many sections suffice, and all of them have powers that are sections of the
same tensor power of `L`.

## References

* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Ergebnisse der Mathematik 48, Springer,
  2004, Definition 2.1.26.
-/

public section

open AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X : Scheme.{u}}

/-- **Semiampleness is a pointwise condition.** On a quasi-compact scheme, a line-bundle class `a`
is semiample exactly when for every point `x` some positive power of `a` has a global section that
does not vanish at `x`. -/
theorem isSemiample_iff_forall_exists_mem_nonvanishingLocus [CompactSpace X]
    {a : LineBundleClass X} : a.IsSemiample ↔ ∀ x : X, ∃ n : ℕ, 0 < n ∧
      ∃ (L : InvertibleSheaf X) (_ : mk L = a ^ n) (s : Γ(L.obj, ⊤)),
        x ∈ L.obj.nonvanishingLocus s := by
  rw [isSemiample_iff]
  constructor
  · rintro ⟨n, hn, h⟩ x
    obtain ⟨L, hL, h⟩ := isGloballyGenerated_iff.mp h
    exact ⟨n, hn, L, hL, InvertibleSheaf.isGloballyGenerated_iff.mp h x⟩
  · intro h
    choose n hn L hL s hs using h
    obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
      (fun x ↦ ((L x).obj.nonvanishingLocus (s x) : Set X))
      (fun x ↦ ((L x).obj.nonvanishingLocus (s x)).isOpen)
      fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hs x⟩
    obtain ⟨K, hK⟩ := mk_surjective (a ^ ∏ x ∈ T, n x)
    have hpos : 0 < ∏ x ∈ T, n x := Finset.prod_pos fun x _ ↦ hn x
    refine ⟨_, hpos, isGloballyGenerated_iff.mpr
      ⟨K, hK, InvertibleSheaf.isGloballyGenerated_iff.mpr fun y ↦ ?_⟩⟩
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ y))
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem n hx
    obtain ⟨t, ht⟩ := InvertibleSheaf.exists_nonvanishingLocus_eq_of_mk_eq_pow (L := K)
      (Nat.pos_of_mul_pos_left (hd ▸ hpos)) (by rw [hK, hL, hd, pow_mul]) (s x)
    exact ⟨t, ht.ge hy⟩

end TauCeti.AlgebraicGeometry.LineBundleClass
