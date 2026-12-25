/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Basic
import Mathlib.CategoryTheory.Subfunctor.Image
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Reduction
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Local
import TauCeti.RingTheory.Grassmannian.Basic
import TauCeti.RingTheory.Perfect.PerfectClosure

/-!
# Lattices contained in the standard lattice

Let `p` be a prime. This file studies the functor on perfect rings `A` with `p = 0` of the finite
projective `W(A)`-lattices `Λ` in `W(A)[1/p]ⁿ` which are contained in the standard lattice `W(A)ⁿ`
(`TauCeti.AffineGrassmannian.effectiveWittLatticeSubfunctor`), the *effective* lattices. It is the
part of the Witt vector affine Grassmannian of `GL_n` on which the determinant of the module
`W(A)ⁿ ⧸ Λ` is defined.

All Schubert bounds `Gr_{≤μ}` for `μ : Fin n → ℕ`, and the unions `Gr_S` of such bounds, consist of
effective lattices. Conversely, a given effective lattice lies in `Gr_S` for a finite set `S`. So
the Demazure resolutions of all types `μ` together cover the functor of effective lattices for the
v-topology, and constructions which are local for the v-topology can be made on the resolutions.

## Main definitions

* `TauCeti.AffineGrassmannian.effectiveWittLatticeSubfunctor p n`: the functor of effective
  lattices.
* `TauCeti.AffineGrassmannian.wittTypeι p n S`: the inclusion of `Gr_S`.
* `TauCeti.AffineGrassmannian.demazureResolutionToEffective μ`: the last lattice of a point of the
  Demazure resolution, as an effective lattice.

## Main results

* `TauCeti.AffineGrassmannian.wittTypeSubfunctor_le_effective`: `Gr_S` consists of effective
  lattices.
* `TauCeti.AffineGrassmannian.exists_finite_mem_wittTypeSubfunctor`: every effective lattice lies in
  `Gr_S` for a finite set `S`.
* `TauCeti.AffineGrassmannian.exists_isVCover_and_demazureResolutionToEffective_eq`: every effective
  lattice lifts to Demazure resolutions locally for the v-topology.
* `TauCeti.AffineGrassmannian.exists_apply_sup_eq_of_demazureFiltration`: if `W(A)ⁿ ⧸ Λ` has a
  Demazure filtration, of any type, then `Λ` lifts to a Demazure resolution over `A`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8, in particular Definition 8.4, Remark 8.5 and 8.8.
-/

public section

open CategoryTheory Finset

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A : PerfAlg.{u} p}

local notation "𝕎" => WittVector p

/-- **The functor of effective lattices**: its points over a perfect ring `A` with `p = 0` are the
finite projective `W(A)`-lattices in `W(A)[1/p]ⁿ` which are contained in the standard lattice
`W(A)ⁿ`. -/
noncomputable def effectiveWittLatticeSubfunctor (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Subfunctor (perfectWittLatticeFunctor.{u} p n) where
  obj A := {Λ | (show WittLattice n A from Λ) ≤ standard _ _ _}
  map {A B} f Λ hΛ := by
    have h := awayNatCastBaseChange_mono (WittVector.map f.hom.hom) hΛ
    rwa [awayNatCastBaseChange_standard] at h

/-- A lattice is effective exactly when it is contained in the standard lattice. -/
@[simp]
theorem mem_effectiveWittLatticeSubfunctor {Λ : WittLattice n A} :
    Λ ∈ (effectiveWittLatticeSubfunctor p n).obj A ↔ Λ ≤ standard _ _ _ :=
  Iff.rfl

/-- The points of the unions `Gr_S` of Schubert bounds are lattices contained in the standard
lattice. -/
theorem le_standard_of_mem_wittTypeSubfunctor {S : Set (Fin n → ℕ)} {Λ : WittLattice n A}
    (hΛ : Λ ∈ (wittTypeSubfunctor p n S).obj A) : Λ ≤ standard _ _ _ := by
  refine (wittIncidenceIdeal_eq_bot_iff A.natCast_eq_zero).mp (eq_bot_iff.mpr fun a ha ↦
    eq_zero_of_forall_map_perfectField_eq_zero p A.natCast_eq_zero fun K _ _ _ φ ↦
      (wittIncidenceIdeal_le_ker_iff (CharP.cast_eq_zero K p) φ).mpr ?_ ha)
  obtain ⟨μ, -, h⟩ := mem_wittTypeSubfunctor.mp hΛ φ
  rw [awayNatCastBaseChange_standard]
  exact h.le_standard

/-- The unions `Gr_S` of Schubert bounds are contained in the functor of effective lattices. -/
theorem wittTypeSubfunctor_le_effective (S : Set (Fin n → ℕ)) :
    wittTypeSubfunctor.{u} p n S ≤ effectiveWittLatticeSubfunctor p n :=
  fun _ _ h ↦ le_standard_of_mem_wittTypeSubfunctor h

/-- **Every effective lattice lies in a finite union of Schubert bounds.** If `p ^ m W(A)ⁿ ⊆ Λ`, no
part of the type of `Λ` at a perfect field over `A` exceeds `m`. -/
theorem exists_finite_mem_wittTypeSubfunctor {Λ : WittLattice n A} (hΛ : Λ ≤ standard _ _ _) :
    ∃ S : Set (Fin n → ℕ), S.Finite ∧ Λ ∈ (wittTypeSubfunctor p n S).obj A := by
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := exists_smul_mem (Submonoid.powers (p : 𝕎 A.obj))
    (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) Λ
  refine ⟨{μ | ∀ i, μ i ≤ m}, Set.Finite.pi' fun _ ↦ Set.finite_Iic m,
    mem_wittTypeSubfunctor.mpr fun K _ _ _ φ ↦ ?_⟩
  have hmK := awayNatCastBaseChange_mono (WittVector.map φ)
    ((diagonal_const_natCast_le_iff m
      (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A.obj))).mpr hm)
  rw [awayNatCastBaseChange_diagonal _ _ _
    (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)), diagonal_const_natCast_le_iff] at hmK
  obtain ⟨μ, ⟨e⟩⟩ := exists_linearEquiv_relQuotient_standard (Submonoid.powers (p : 𝕎 K))
    (Λ.awayNatCastBaseChange (WittVector.map φ))
  have hle := awayNatCastBaseChange_mono (WittVector.map φ) hΛ
  rw [awayNatCastBaseChange_standard] at hle
  refine ⟨μ, fun i ↦ ?_, (hasQuotientTypeLE_iff_sum_min_le hle e).mpr ⟨rfl, fun _ ↦ le_rfl⟩⟩
  -- As `p ^ m` kills the quotient, it kills its factor `W(K) ⧸ p ^ μ i`.
  have h (q) : (p : 𝕎 K) ^ m • e q = 0 := by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← map_smul, ← Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero _).mpr, map_zero]
    exact hmK v v.property
  have hi := congrFun (h (e.symm (Pi.single i 1))) i
  rw [LinearEquiv.apply_symm_apply, Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply,
    Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem,
    (WittVector.irreducible p).maximalIdeal_eq, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hi
  exact (pow_dvd_pow_iff (WittVector.irreducible p).ne_zero
    (WittVector.irreducible p).not_isUnit).mp hi

/-- The inclusion of the union `Gr_S` of the Schubert bounds `Gr_{≤μ}`, `μ ∈ S`, in the functor of
effective lattices. -/
noncomputable abbrev wittTypeι (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Set (Fin n → ℕ)) :
    (wittTypeSubfunctor.{u} p n S).toFunctor ⟶ (effectiveWittLatticeSubfunctor p n).toFunctor :=
  Subfunctor.homOfLe (wittTypeSubfunctor_le_effective S)

/-- The last lattice of a point of the Demazure resolution of type `μ`, as an effective lattice. -/
noncomputable def demazureResolutionToEffective (μ : Fin n → ℕ) :
    demazureResolution.{u} p n μ ⟶ (effectiveWittLatticeSubfunctor p n).toFunctor :=
  Subfunctor.lift (demazureResolutionEnd μ) <| by
    rintro A _ ⟨c, rfl⟩
    exact wittTypeSubfunctor_le_effective {μ} A (demazureResolutionEnd_mem c)

/-- Forgetting that the last lattice of a chain is effective gives the last lattice, as a map to the
Witt vector affine Grassmannian. -/
@[reassoc (attr := simp)]
theorem demazureResolutionToEffective_ι (μ : Fin n → ℕ) :
    demazureResolutionToEffective.{u} (p := p) μ ≫ (effectiveWittLatticeSubfunctor p n).ι =
      demazureResolutionEnd μ :=
  Subfunctor.lift_ι _ _

/-- `TauCeti.AffineGrassmannian.demazureResolutionToEffective` sends a chain to its last lattice. -/
@[simp]
theorem coe_demazureResolutionToEffective_app (μ : Fin n → ℕ)
    (c : (demazureResolution p n μ).obj A) :
    ((demazureResolutionToEffective μ).app A c).val = c.val (univ.sup μ) :=
  congr(($(demazureResolutionToEffective_ι μ)).app A c).trans
    (demazureResolutionStep_app_apply μ _ c)

/-- **The Demazure resolutions cover the effective lattices for the v-topology.** For an effective
lattice `Λ` over a perfect ring `A` with `p = 0` there is a finite family of perfect rings `B k`
over `A` which is jointly a v-cover, such that the base change of `Λ` to `B k` is the last lattice
of a point of some Demazure resolution. -/
theorem exists_isVCover_and_demazureResolutionToEffective_eq
    (Λ : (effectiveWittLatticeSubfunctor p n).toFunctor.obj A) :
    ∃ (κ : Type) (_ : _root_.Finite κ) (μ : κ → Fin n → ℕ) (B : κ → PerfAlg.{u} p)
      (f : ∀ k, A ⟶ B k), (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover ∧
        ∀ k, ∃ c : (demazureResolution p n (μ k)).obj (B k),
          (demazureResolutionToEffective (μ k)).app (B k) c =
            (effectiveWittLatticeSubfunctor p n).toFunctor.map (f k) Λ := by
  obtain ⟨S, hS, hΛ⟩ := exists_finite_mem_wittTypeSubfunctor Λ.property
  obtain ⟨B, f, hf, h⟩ := exists_isVCover_and_demazureResolutionEnd_eq hΛ
  exact ⟨S, hS, Subtype.val, B, f, hf, fun k ↦ (h k).imp fun c hc ↦ Subtype.ext hc⟩

/-- The number of nonzero parts of the type of a Demazure filtration of `W(A)ⁿ ⧸ Λ` is at most `n`,
if `A` is not the zero ring: the first graded piece is a quotient of `W(A)ⁿ`. -/
private theorem IsModification.rank_le [Nontrivial A.obj] {r : ℕ} {Λ Λ' : WittLattice n A}
    (h : IsModification (p : 𝕎 A.obj) r Λ Λ') : r ≤ n := by
  by_contra! hr
  have q : PrimeSpectrum A.obj := Nonempty.some inferInstance
  have := isVectorBundle_latticeReduction.finite Λ
  have := isVectorBundle_latticeReduction.projective Λ
  exact (Module.Grassmannian.isEmpty_of_rankAtStalk_lt (R := A.obj)
    (M := (latticeReduction p n).value Λ)
      ⟨q, (isVectorBundle_latticeReduction.rank Λ q).trans_lt hr⟩).false
        (modificationEquiv r Λ ⟨Λ', h⟩)

/-- A family with at most `n` nonzero members has a family indexed by `Fin n` with the same numbers
of members greater than `i`, for every `i`. -/
private theorem exists_card_filter_lt_eq {κ : Type*} [Fintype κ] {μ : κ → ℕ}
    (h : #{j | 0 < μ j} ≤ n) : ∃ ν : Fin n → ℕ, ∀ i, #{j | i < ν j} = #{j | i < μ j} := by
  classical
  obtain ⟨g⟩ : Nonempty ({j // 0 < μ j} ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using h)
  refine ⟨Function.extend g (μ ·) 0, fun i ↦ (card_bij (fun j hj ↦
    g ⟨j, (Nat.zero_le i).trans_lt (mem_filter.mp hj).2⟩) ?_ ?_ ?_).symm⟩
  · intro j hj
    simpa [g.injective.extend_apply] using hj
  · intro j _ j' _ hjj'
    simpa using hjj'
  · intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, g j = k := by
      by_contra hk'
      simp [Function.extend_apply' _ _ _ hk'] at hk
    exact ⟨j, by simpa [g.injective.extend_apply] using hk, rfl⟩

/-- **A lattice whose quotient has a Demazure filtration comes from a Demazure resolution.** Let
`Λ ⊆ W(A)ⁿ` be a lattice such that `W(A)ⁿ ⧸ Λ` has a Demazure filtration of some type `μ`, indexed
by an arbitrary finite set. Then `Λ` is the last lattice of a point over `A` of the Demazure
resolution of some type `ν : Fin n → ℕ`. -/
theorem exists_apply_sup_eq_of_demazureFiltration {κ : Type*} [Fintype κ] {μ : κ → ℕ}
    {Λ : WittLattice n A} (hΛ : Λ ≤ standard _ _ _)
    (F : (Ideal.span {(p : 𝕎 A.obj)}).DemazureFiltration μ (RelQuotient (standard _ _ _) Λ)) :
    ∃ (ν : Fin n → ℕ) (c : (demazureResolution p n ν).obj A), c.val (univ.sup ν) = Λ := by
  cases subsingleton_or_nontrivial A.obj
  · -- Over the zero ring all lattices are equal.
    have : Subsingleton (𝕎 A.obj) := ⟨fun _ _ ↦ WittVector.ext fun _ ↦ Subsingleton.elim _ _⟩
    have := (algebraMap (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj))).codomain_trivial
    have : Subsingleton (WittLattice n A) := toSubmodule_injective.subsingleton
    exact ⟨0, ⟨fun _ ↦ standard _ _ _, rfl, fun i ↦ by simp⟩, Subsingleton.elim _ _⟩
  · obtain ⟨c, h₀, hc, h₁⟩ :=
      (demazureChainEquiv (IsLocalization.Away.algebraMap_isUnit _) μ hΛ).symm F
    obtain ⟨ν, hν⟩ := exists_card_filter_lt_eq (IsModification.rank_le (hc 0))
    have hc' : IsDemazureChain (p : 𝕎 A.obj) ν c := fun i ↦ (hν i).symm ▸ hc i
    exact ⟨ν, ⟨c, h₀, hc'⟩, (hc'.eq_of_sup_le (le_max_left _ (univ.sup μ))).symm.trans
      ((hc.eq_of_sup_le (le_max_right _ _)).trans h₁)⟩

end TauCeti.AffineGrassmannian
