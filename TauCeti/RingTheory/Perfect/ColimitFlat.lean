/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.RingTheory.Perfect.Colimit
public import TauCeti.RingTheory.RingHom.VCover

/-!
# The colimit perfection of flat maps and of v-covers

Let `p` be a prime and `g : A →+* B` a homomorphism of rings in which `p = 0`. We show that the
induced map `ColimitPerfection.map hA hB g` of colimit perfections is flat when `g` is, and that it
is a v-cover exactly when `g` is.

Flatness is checked with the equational criterion. A relation `∑ i, f i • x i = 0` in the colimit
perfection of `B` has all its terms in one copy of `A` and of `B`, where it reads
`∑ i, g (u i) * v i = 0` up to a power `p ^ k`. Raising to that power, which is additive, gives a
relation `∑ i, g (u i ^ p ^ k) * v i ^ p ^ k = 0` in `B`. It is trivial because `g` is flat, and
the elements witnessing this, read `k` copies further, witness that the original relation is
trivial. No base change or colimit of modules is needed.

For v-covers, the map `ColimitPerfection.of` is integral and a homeomorphism on spectra, hence a
v-cover. The square `map g ∘ of = of ∘ g` and the fact that ring maps from a `p`-radical extension
to a domain are determined by their restriction give the rest.

## Main results

* `TauCeti.ColimitPerfection.exists_forall_eq_mk`: finitely many elements of the colimit perfection
  come from one copy of the ring, and from every later one.
* `TauCeti.ColimitPerfection.map_flat`: the colimit perfection of a flat ring map is flat.
* `IsPRadical.comp_injective_of_isDomain`: ring maps from a `p`-radical extension to a domain in
  which `p = 0` agree once they agree on the base.
* `RingHom.IsVCover.of_isPRadical`: a `p`-radical ring map is a v-cover.
* `RingHom.IsVCover.of_comp_isPRadical`: if `g ∘ i` is a v-cover and `i` is `p`-radical with
  `p = 0`, then `g` is a v-cover.
* `TauCeti.ColimitPerfection.of_isVCover`: the map from a ring to its colimit perfection is a
  v-cover.
* `TauCeti.ColimitPerfection.map_isVCover_iff`: the colimit perfection of `g` is a v-cover exactly
  when `g` is.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 3.4 (xii) and Section 4.
-/

public section

universe u

section IsPRadical

variable {K L W : Type*} [CommRing K] [CommRing L] [CommRing W]

/-- Ring maps from a `p`-radical extension `L` of `K` to a domain in which `p = 0` agree once they
agree on `K`: a power `p ^ n` of each element of `L` comes from `K`, and `p ^ n`-th powers are
injective in such a domain. -/
theorem IsPRadical.comp_injective_of_isDomain (i : K →+* L) (p : ℕ) [hp : Fact p.Prime]
    [IsPRadical i p] [IsDomain W] (hW : (p : W) = 0) :
    Function.Injective fun f : L →+* W ↦ f.comp i := by
  intro f₁ f₂ h
  have : CharP W p := (CharP.charP_iff_prime_eq_zero hp.out).2 hW
  refine RingHom.ext fun z ↦ ?_
  obtain ⟨n, x, hx⟩ := IsPRadical.pow_mem i p z
  refine iterateFrobenius_inj W p n ?_
  rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← map_pow, ← hx]
  exact RingHom.congr_fun h x

end IsPRadical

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
theorem of_comp_isPRadical (i : A →+* A') (p : ℕ) [Fact p.Prime] [IsPRadical i p]
    (hA' : (p : A') = 0) {g : A' →+* B} (h : (g.comp i).IsVCover) : g.IsVCover := by
  intro V _ _ _ φ
  obtain ⟨W, i₁, i₂, i₃, e, ψ, he, he', hψ⟩ := h V (φ.comp i)
  refine ⟨W, i₁, i₂, i₃, e, ψ, he, he', ?_⟩
  have hW : (p : W) = 0 := by rw [← map_natCast (e.comp φ), hA', map_zero]
  exact IsPRadical.comp_injective_of_isDomain i p hW hψ

end RingHom.IsVCover

namespace TauCeti.ColimitPerfection

variable {p : ℕ} [hp : Fact p.Prime]

section Flat

variable {A B : Type*} [CommRing A] [CommRing B] {hA : (p : A) = 0}

/-- The class of `x` in the `n`-th copy of `A` is the class of `x ^ p ^ (m - n)` in the `m`-th
copy, for `n ≤ m`. -/
theorem mk_eq_mk_of_le {n m : ℕ} (h : n ≤ m) (x : A) :
    mk A p hA n x = mk A p hA m (x ^ p ^ (m - n)) := by
  have key := mk_add_apply_pow_pow (hA := hA) n (m - n) x
  rw [Nat.add_sub_cancel' h] at key
  exact key.symm

/-- Finitely many elements of the colimit perfection come from one copy of `A`, and then from
every later copy. -/
theorem exists_forall_eq_mk {ι : Type*} [Finite ι] (z : ι → ColimitPerfection A p hA) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∃ x : ι → A, ∀ i, z i = mk A p hA n (x i) := by
  choose m y hy using fun i ↦ exists_eq_mk (z i)
  obtain ⟨N, hN⟩ := Set.finite_range m |>.bddAbove
  refine ⟨N, fun n hn ↦ ⟨fun i ↦ y i ^ p ^ (n - m i), fun i ↦ ?_⟩⟩
  rw [hy i]
  exact mk_eq_mk_of_le ((hN ⟨i, rfl⟩).trans hn) (y i)

/-- **The colimit perfection of a flat ring map is flat** (Bhatt–Scholze 2017, Lemma 3.4 (xii)).
A relation in the colimit perfection of `B` with coefficients in that of `A` is, after raising to
a power of `p`, a relation in one copy of `B` with coefficients in `A`; this one is trivial by the
equational criterion of flatness, and so is the original one. -/
theorem map_flat (hB : (p : B) = 0) {g : A →+* B} (hg : g.Flat) : (map hA hB g).Flat := by
  algebraize [g, map hA hB g]
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} h ↦ ?_
  -- Put the coefficients and the elements of the relation in the `n`-th copies of `A` and `B`.
  obtain ⟨N₁, h₁⟩ := exists_forall_eq_mk f
  obtain ⟨N₂, h₂⟩ := exists_forall_eq_mk x
  obtain ⟨u, hu⟩ := h₁ (max N₁ N₂) (le_max_left _ _)
  obtain ⟨v, hv⟩ := h₂ (max N₁ N₂) (le_max_right _ _)
  generalize max N₁ N₂ = n at hu hv
  -- The relation holds in `B` after raising to the power `p ^ k`.
  have hrel : mk B p hB n (∑ i, g (u i) * v i) = 0 := by
    rw [← h, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hu i, hv i, map_mk, map_mul]
  obtain ⟨k, hk⟩ := mk_eq_zero_iff.1 hrel
  have hsum : ∑ i, u i ^ p ^ k • v i ^ p ^ k = 0 := by
    rw [← hk, ← iterate_powRingHom hB, ← RingHom.coe_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RingHom.coe_pow, iterate_powRingHom, mul_pow, ← map_pow, Algebra.smul_def,
      RingHom.algebraMap_toAlgebra]
  -- By flatness of `g` this relation is trivial; read the witnesses in the `(n + k)`-th copies.
  obtain ⟨κ, a, y, hy, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hsum
  refine ⟨κ, fun i j ↦ mk A p hA (n + k) (a i j), fun j ↦ mk B p hB (n + k) (y j), fun i ↦ ?_,
    fun j ↦ ?_⟩
  · rw [hv i, ← mk_add_apply_pow_pow n k (v i), hy i, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
      RingHom.algebraMap_toAlgebra, map_mk, map_mul]
  · rw [← map_zero (mk A p hA (n + k)), ← ha j, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hu i, ← mk_add_apply_pow_pow n k (u i), map_mul]

end Flat

section VCover

variable {A B : Type u} [CommRing A] [CommRing B] {hA : (p : A) = 0}

variable (A p hA) in
/-- The map from a ring to its colimit perfection is a v-cover: it is integral and a
homeomorphism on prime spectra. -/
theorem of_isVCover : (of A p hA).IsVCover :=
  .of_isPRadical (of A p hA) p

/-- **The colimit perfection of a ring map is a v-cover exactly when the map is.** Both `of` maps
in the square `map g ∘ of = of ∘ g` are `p`-radical v-covers. -/
@[simp]
theorem map_isVCover_iff (hB : (p : B) = 0) {g : A →+* B} :
    (map hA hB g).IsVCover ↔ g.IsVCover := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc : ((map hA hB g).comp (of A p hA)).IsVCover := (of_isVCover A p hA).comp h
    rw [map_comp_of] at hc
    exact hc.of_comp
  · have hc : ((of B p hB).comp g).IsVCover := h.comp (of_isVCover B p hB)
    rw [← map_comp_of] at hc
    exact hc.of_comp_isPRadical (of A p hA) p natCast_eq_zero

/-- **The colimit perfection of a v-cover is a v-cover.** -/
theorem map_isVCover (hB : (p : B) = 0) {g : A →+* B} (hg : g.IsVCover) :
    (map hA hB g).IsVCover :=
  (map_isVCover_iff hB).2 hg

end VCover

end TauCeti.ColimitPerfection
