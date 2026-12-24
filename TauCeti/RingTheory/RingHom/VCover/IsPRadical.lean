/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsPerfectClosure
public import TauCeti.RingTheory.RingHom.VCover
import TauCeti.RingTheory.Perfect.IsPRadical.Basic

/-!
# `p`-radical ring maps are v-covers

A `p`-radical ring map `i : A → A'` is integral and a homeomorphism on prime spectra, hence a
v-cover. If `p` is a prime which vanishes in `A'`, then `g : A' → B` is a v-cover as soon as `g ∘ i`
is one, because ring maps from `A'` to a reduced ring of characteristic `p` are determined by their
restriction to `A` (Mathlib's `IsPRadical.injective_comp`). So a v-cover can be tested after a
`p`-radical extension of its source, for instance after passing to the perfection.

## Main results

* `RingHom.IsVCover.of_isPRadical`: a `p`-radical ring map is a v-cover.
* `RingHom.IsVCover.of_comp_isPRadical`: if `g ∘ i` is a v-cover and `i` is `p`-radical with
  `p = 0`, then `g` is a v-cover.
-/

public section

universe u

namespace RingHom.IsVCover

variable {A A' B : Type u} [CommRing A] [CommRing A'] [CommRing B]

/-- A `p`-radical ring map is a v-cover: it is integral and a homeomorphism on prime spectra. -/
theorem of_isPRadical (i : A →+* A') (p : ℕ) [NeZero p] [IsPRadical i p] : i.IsVCover :=
  of_isIntegral_of_comap_surjective (IsPRadical.isIntegral i p)
    (IsPRadical.isHomeomorph_comap i p).surjective

/-- If `g ∘ i` is a v-cover and `i` is a `p`-radical map to a ring in which `p = 0`, then `g` is
a v-cover. On spectra: if `Spec B → Spec A' → Spec A` is a v-cover and the second map is
`p`-radical, then `Spec B → Spec A'` is a v-cover. The converse cancellation
`RingHom.IsVCover.of_comp` needs no hypothesis but concerns the other factor. -/
theorem of_comp_isPRadical (i : A →+* A') (p : ℕ) [hp : Fact p.Prime] [IsPRadical i p]
    (hA' : (p : A') = 0) {g : A' →+* B} (h : (g.comp i).IsVCover) : g.IsVCover := by
  rw [isVCover_iff] at h ⊢
  intro V _ _ _ φ
  obtain ⟨W, i₁, i₂, i₃, e, ψ, he, he', hψ⟩ := h V (φ.comp i)
  refine ⟨W, i₁, i₂, i₃, e, ψ, he, he', ?_⟩
  have : CharP W p := (CharP.charP_iff_prime_eq_zero hp.out).2
    (by rw [← map_natCast (e.comp φ), hA', map_zero])
  exact IsPRadical.injective_comp W i p hψ

end RingHom.IsVCover
