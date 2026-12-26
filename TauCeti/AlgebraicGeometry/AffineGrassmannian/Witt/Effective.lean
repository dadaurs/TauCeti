/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Basic
import Mathlib.CategoryTheory.Subfunctor.Image
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Incidence
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Reduction
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Local
import TauCeti.Data.Fintype.Card.Reindex
import TauCeti.RingTheory.Grassmannian.Basic
import TauCeti.RingTheory.WittVector.Defs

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
* `TauCeti.AffineGrassmannian.perfectSchubertι p μ`: the inclusion of the Schubert bound `Gr_{≤μ}`.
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
  refine (le_iff_forall_perfectField A.natCast_eq_zero).mpr fun K _ _ _ φ ↦ ?_
  obtain ⟨μ, -, h⟩ := mem_wittTypeSubfunctor.mp hΛ φ
  rw [awayNatCastBaseChange_standard]
  exact h.le_standard

/-- The unions `Gr_S` of Schubert bounds are contained in the functor of effective lattices. -/
theorem wittTypeSubfunctor_le_effective (S : Set (Fin n → ℕ)) :
    wittTypeSubfunctor.{u} p n S ≤ effectiveWittLatticeSubfunctor p n :=
  fun _ _ h ↦ le_standard_of_mem_wittTypeSubfunctor h

/-- **Every effective lattice lies in a finite union of Schubert bounds.** -/
theorem exists_finite_mem_wittTypeSubfunctor {Λ : WittLattice n A} (hΛ : Λ ≤ standard _ _ _) :
    ∃ S : Set (Fin n → ℕ), S.Finite ∧ Λ ∈ (wittTypeSubfunctor p n S).obj A := by
  obtain ⟨T, hT, hTΛ⟩ := exists_finite_forall_mem_of_hasQuotientTypeLE Λ
  refine ⟨T, hT, mem_wittTypeSubfunctor.mpr fun K _ _ _ φ ↦ ?_⟩
  obtain ⟨μ, ⟨e⟩⟩ := exists_linearEquiv_relQuotient_standard (Submonoid.powers (p : 𝕎 K))
    (Λ.awayNatCastBaseChange (WittVector.map φ))
  have hle := awayNatCastBaseChange_mono (WittVector.map φ) hΛ
  rw [awayNatCastBaseChange_standard] at hle
  have h := (hasQuotientTypeLE_iff_sum_min_le hle e).mpr ⟨rfl, fun _ ↦ le_rfl⟩
  exact ⟨μ, hTΛ φ μ h, h⟩

/-- The inclusion of the union `Gr_S` of the Schubert bounds `Gr_{≤μ}`, `μ ∈ S`, in the functor of
effective lattices. -/
noncomputable abbrev wittTypeι (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Set (Fin n → ℕ)) :
    (wittTypeSubfunctor.{u} p n S).toFunctor ⟶ (effectiveWittLatticeSubfunctor p n).toFunctor :=
  Subfunctor.homOfLe (wittTypeSubfunctor_le_effective S)

/-- The inclusion of the Schubert bound `Gr_{≤μ}` in the functor of effective lattices, those
contained in the standard lattice. -/
noncomputable def perfectSchubertι (p : ℕ) [Fact p.Prime] {n : ℕ} (μ : Fin n → ℕ) :
    perfectSchubertFunctor.{u} p n μ ⟶ (effectiveWittLatticeSubfunctor p n).toFunctor :=
  (perfectSchubertIso p μ).hom ≫ wittTypeι p n {μ}

/-- `TauCeti.AffineGrassmannian.perfectSchubertι` does not change the lattice. -/
@[simp]
theorem coe_perfectSchubertι_app (μ : Fin n → ℕ) {A : PerfAlg.{u} p}
    (Λ : (perfectSchubertFunctor p n μ).obj A) :
    dsimp% ((perfectSchubertι p μ).app A Λ).val = Λ.val :=
  coe_perfectSchubertIso_hom_app μ Λ

/-- The inclusion of `Gr_{≤μ}` in the effective lattices is that of the union `Gr_S` for
`S = {μ}`. -/
@[reassoc (attr := simp)]
theorem perfectSchubertIso_hom_comp_wittTypeι (μ : Fin n → ℕ) :
    (perfectSchubertIso.{u} p μ).hom ≫ wittTypeι p n {μ} = perfectSchubertι p μ :=
  (rfl)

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
    dsimp% ((demazureResolutionToEffective μ).app A c).val = c.val (univ.sup μ) :=
  congr(($(demazureResolutionToEffective_ι μ)).app A c).trans
    (demazureResolutionStep_app_apply μ _ c)

/-- If a chain and a point `Λ` of `Gr_S` have the same image in the effective lattices, then `Λ` is
the last lattice of the chain. -/
theorem demazureResolutionEnd_eq_of_map_eq {μ : Fin n → ℕ} {S : Set (Fin n → ℕ)}
    {c : (demazureResolution p n μ).obj A} {Λ : (wittTypeSubfunctor p n S).toFunctor.obj A}
    (h : (effectiveWittLatticeSubfunctor p n).toFunctor.map (𝟙 A)
      ((demazureResolutionToEffective μ).app A c) = (wittTypeι p n S).app A Λ) :
    (demazureResolutionEnd μ).app A c = Λ.val := by
  rw [← demazureResolutionToEffective_ι]
  exact congr((effectiveWittLatticeSubfunctor p n).ι.app A
    $((Functor.map_id_apply (effectiveWittLatticeSubfunctor p n).toFunctor _ _).symm.trans h))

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

/-- If `A` is not the zero ring, a modification `Λ'` of rank `r` of a lattice `Λ` of rank `n` has
`r ≤ n`: the quotient `Λ ⧸ Λ'`, of rank `r` over `A`, is a quotient of the reduction of `Λ`, which
has rank `n`. -/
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
    have := (algebraMap (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj))).codomain_trivial
    have : Subsingleton (WittLattice n A) := toSubmodule_injective.subsingleton
    exact ⟨0, ⟨fun _ ↦ standard _ _ _, rfl, fun i ↦ by simp⟩, Subsingleton.elim _ _⟩
  · obtain ⟨c, h₀, hc, h₁⟩ :=
      (demazureChainEquiv WittVector.p_mem_nonZeroDivisors_of_isReduced μ hΛ).symm F
    -- The number of nonzero parts of `μ` is the rank of the first modification in the chain `c`, so
    -- it is at most `n`, and the type can be re-indexed by `Fin n`.
    obtain ⟨ν, hν⟩ := exists_card_filter_lt_eq_card_filter_lt (κ' := Fin n) (μ := μ)
      ((IsModification.rank_le (hc 0)).trans_eq (Fintype.card_fin n).symm)
    have hc' : IsDemazureChain (p : 𝕎 A.obj) ν c := fun i ↦ (hν i).symm ▸ hc i
    exact ⟨ν, ⟨c, h₀, hc'⟩, (hc'.eq_of_sup_le (le_max_left _ (univ.sup μ))).symm.trans
      ((hc.eq_of_sup_le (le_max_right _ _)).trans h₁)⟩

end TauCeti.AffineGrassmannian
