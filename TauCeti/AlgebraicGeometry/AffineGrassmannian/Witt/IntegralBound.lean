/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Effective
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.RelativePosition

import TauCeti.RingTheory.WittVector.FractionRing

/-!
# Integral bounds on Witt vector lattices

Let `p` be a prime. The points of the Witt vector affine Grassmannian of `GL_n` over a perfect ring
`A` with `p = 0` are the finite projective `W(A)`-lattices `Λ` in `W(A)[1/p]ⁿ`. This file defines
two bounds on `Λ` with integral exponents, which need not be natural numbers.

* For integers `a` and `b`, the *window* of the lattices with `p ^ b W(A)ⁿ ⊆ Λ ⊆ p ^ a W(A)ⁿ`
  (`TauCeti.AffineGrassmannian.windowWittLatticeSubfunctor`). The windows for `a = -N` and `b = N`
  are the pole bounds of `TauCeti.AffineGrassmannian.boundedWittLatticeSubfunctor`, and their union
  is the whole functor.
* For `μ : Fin n → ℤ`, the bound `Gr_{≤μ}` on the relative position of `W(A)ⁿ` and `Λ`
  (`TauCeti.AffineGrassmannian.relativePositionLEWittLatticeSubfunctor`). For `μ : Fin n → ℕ` it is
  the Schubert bound `TauCeti.AffineGrassmannian.schubertWittLatticeSubfunctor`.

If `Λ ⊆ p ^ a W(A)ⁿ`, then `p ^ (-a) Λ` is contained in `W(A)ⁿ`
(`TauCeti.AffineGrassmannian.zpowSMulToEffective`). Under multiplication by `p ^ (-a)` both bounds
become bounds on the type of the quotient of `W(A)ⁿ`: the window becomes the union of the Schubert
bounds `Gr_{≤μ}` with `0 ≤ μ i ≤ b - a`, and `Gr_{≤μ}` becomes `Gr_{≤μ - a}`, if `a ≤ μ i` for
all `i`. For the window, this is checked at perfect fields, where `Λ` has a relative position `ν`
and the two inclusions say that `a ≤ ν i ≤ b`.

## Main definitions

* `TauCeti.AffineGrassmannian.zpowSMul m Λ`: the lattice `p ^ m Λ`.
* `TauCeti.AffineGrassmannian.windowWittLatticeSubfunctor p n a b`: the lattices between
  `p ^ b W(A)ⁿ` and `p ^ a W(A)ⁿ`.
* `TauCeti.AffineGrassmannian.relativePositionLEWittLatticeSubfunctor p μ`: the lattices in
  relative position at most `μ` with respect to `W(A)ⁿ`.
* `TauCeti.AffineGrassmannian.zpowSMulToEffective a F hF`: multiplication by `p ^ (-a)` as a map to
  the effective lattices.

## Main results

* `TauCeti.AffineGrassmannian.iSup_windowWittLatticeSubfunctor`: every lattice lies in a window.
* `TauCeti.AffineGrassmannian.exists_ideal_map_mem_windowWittLatticeSubfunctor_iff`: windows are
  closed.
* `TauCeti.AffineGrassmannian.zpowSMul_neg_mem_wittTypeSubfunctor_iff_mem_window`,
  `TauCeti.AffineGrassmannian.zpowSMul_neg_mem_wittTypeSubfunctor_singleton_iff`: the comparison
  with Schubert bounds.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 1.1, §§7–8.
-/

public section

open CategoryTheory Matrix

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A B : PerfAlg.{u} p}

local notation "𝕎" => WittVector p

/-! ### Multiples of a lattice by powers of `p` -/

/-- The lattice `p ^ m Λ`, for a lattice `Λ` in `W(A)[1/p]ⁿ` and an integer `m`. -/
noncomputable def zpowSMul (m : ℤ) (Λ : WittLattice n A) : WittLattice n A :=
  GeneralLinearGroup.scalar (Fin n)
    ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 A.obj))
      (p : 𝕎 A.obj)).unit ^ m) • Λ

/-- Unfolds `TauCeti.AffineGrassmannian.zpowSMul`: multiplication by `p ^ m` is the action of a
scalar matrix. -/
theorem zpowSMul_def (m : ℤ) (Λ : WittLattice n A) :
    zpowSMul m Λ = GeneralLinearGroup.scalar (Fin n)
      ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 A.obj))
        (p : 𝕎 A.obj)).unit ^ m) • Λ :=
  (rfl)

/-- The lattice `p ^ 0 Λ` is `Λ`. -/
@[simp]
theorem zpowSMul_zero (Λ : WittLattice n A) : zpowSMul 0 Λ = Λ := by
  rw [zpowSMul_def, _root_.zpow_zero, map_one, one_smul]

/-- Multiplication by `p ^ k` and then by `p ^ m` is multiplication by `p ^ (m + k)`. -/
@[simp]
theorem zpowSMul_zpowSMul (m k : ℤ) (Λ : WittLattice n A) :
    zpowSMul m (zpowSMul k Λ) = zpowSMul (m + k) Λ := by
  rw [zpowSMul_def, zpowSMul_def, zpowSMul_def, smul_smul, ← map_mul, _root_.zpow_add]

/-- Multiplication by `p ^ m` preserves inclusions of lattices. -/
@[simp]
theorem zpowSMul_le_zpowSMul_iff {m : ℤ} {Λ Λ' : WittLattice n A} :
    zpowSMul m Λ ≤ zpowSMul m Λ' ↔ Λ ≤ Λ' := by
  rw [zpowSMul_def, zpowSMul_def, ProjectiveLattice.smul_le_smul_iff]

/-- Multiplication by `p ^ m` is injective on lattices. -/
@[simp]
theorem zpowSMul_inj {m : ℤ} {Λ Λ' : WittLattice n A} :
    zpowSMul m Λ = zpowSMul m Λ' ↔ Λ = Λ' := by
  simp only [le_antisymm_iff, zpowSMul_le_zpowSMul_iff]

/-- A lattice `Λ` is contained in `p ^ m Λ'` exactly when `p ^ (-m) Λ` is contained in `Λ'`. -/
theorem zpowSMul_neg_le_iff {m : ℤ} {Λ Λ' : WittLattice n A} :
    zpowSMul (-m) Λ ≤ Λ' ↔ Λ ≤ zpowSMul m Λ' := by
  rw [← zpowSMul_le_zpowSMul_iff (m := m), zpowSMul_zpowSMul, add_neg_cancel, zpowSMul_zero]

/-- The lattice `p ^ m W(A)ⁿ` is the diagonal lattice of the constant family `m`. -/
theorem zpowSMul_standard (m : ℤ) :
    zpowSMul m (standard _ _ _ : WittLattice n A) = ProjectiveLattice.diagonal (fun _ ↦ m)
      (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A.obj)) := by
  rw [zpowSMul_def, diagonal_const]

/-- Base change commutes with multiplication by powers of `p`. -/
@[simp]
theorem awayNatCastBaseChange_zpowSMul (f : A ⟶ B) (m : ℤ) (Λ : WittLattice n A) :
    (zpowSMul m Λ).awayNatCastBaseChange (WittVector.map f.hom.hom) =
      (zpowSMul m (Λ.awayNatCastBaseChange (WittVector.map f.hom.hom) : WittLattice n B)) :=
  awayNatCastBaseChange_scalar_smul _ _ _ _ Λ

/-! ### Windows -/

/-- **The windows of the Witt vector affine Grassmannian.** For integers `a` and `b`, the points
over a perfect ring `A` with `p = 0` are the finite projective `W(A)`-lattices `Λ` in `W(A)[1/p]ⁿ`
with `p ^ b W(A)ⁿ ⊆ Λ ⊆ p ^ a W(A)ⁿ`. If `b < a` and `n ≠ 0`, there are none unless `A = 0`. -/
noncomputable def windowWittLatticeSubfunctor (p : ℕ) [Fact p.Prime] (n : ℕ) (a b : ℤ) :
    Subfunctor (perfectWittLatticeFunctor.{u} p n) where
  obj A := {Λ : WittLattice n A |
    zpowSMul b (standard _ _ _) ≤ Λ ∧ Λ ≤ zpowSMul a (standard _ _ _)}
  map {A B} f Λ hΛ := by
    have h₁ := awayNatCastBaseChange_mono (WittVector.map f.hom.hom) hΛ.1
    have h₂ := awayNatCastBaseChange_mono (WittVector.map f.hom.hom) hΛ.2
    rw [awayNatCastBaseChange_zpowSMul, awayNatCastBaseChange_standard] at h₁ h₂
    exact ⟨h₁, h₂⟩

variable {a b : ℤ} {Λ : WittLattice n A}

/-- A lattice `Λ` lies in the window exactly when `p ^ b W(A)ⁿ ⊆ Λ ⊆ p ^ a W(A)ⁿ`. -/
@[simp]
theorem mem_windowWittLatticeSubfunctor :
    Λ ∈ (windowWittLatticeSubfunctor p n a b).obj A ↔
      zpowSMul b (standard _ _ _) ≤ Λ ∧ Λ ≤ zpowSMul a (standard _ _ _) :=
  Iff.rfl

/-- The windows increase when `a` decreases and `b` increases. -/
@[gcongr]
theorem windowWittLatticeSubfunctor_mono {a' b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b') :
    windowWittLatticeSubfunctor.{u} p n a b ≤ windowWittLatticeSubfunctor p n a' b' := by
  have h (A : PerfAlg.{u} p) {i j : ℤ} (hij : i ≤ j) :
      zpowSMul j (standard _ _ _ : WittLattice n A) ≤ zpowSMul i (standard _ _ _) := by
    rw [zpowSMul_standard, zpowSMul_standard]
    exact diagonal_antitone _ fun _ ↦ hij
  exact fun A _ hΛ ↦ ⟨(h A hb).trans hΛ.1, hΛ.2.trans (h A ha)⟩

/-- The window of the lattices between `p ^ N W(A)ⁿ` and `p ^ (-N) W(A)ⁿ` is the pole bound
`TauCeti.AffineGrassmannian.boundedWittLatticeSubfunctor`. -/
theorem mem_windowWittLatticeSubfunctor_neg_iff {N : ℕ} :
    Λ ∈ (windowWittLatticeSubfunctor p n (-N) N).obj A ↔
      Λ ∈ (boundedWittLatticeSubfunctor p n N).obj
        ((ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra).obj A) := by
  rw [mem_windowWittLatticeSubfunctor, zpowSMul_standard, zpowSMul_standard,
    ← isBoundedBy_pow_iff_diagonal]
  exact (mem_boundedWittLatticeSubfunctor (A :=
    (ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra).obj A)).symm

/-- **The windows exhaust the Witt vector affine Grassmannian**: every lattice lies between
`p ^ N W(A)ⁿ` and `p ^ (-N) W(A)ⁿ` for some `N`. -/
theorem iSup_windowWittLatticeSubfunctor :
    ⨆ N : ℕ, windowWittLatticeSubfunctor.{u} p n (-N) N = ⊤ := by
  refine top_le_iff.mp fun A Λ _ ↦ ?_
  have h : Λ ∈ (⨆ N, boundedWittLatticeSubfunctor.{u} p n N).obj
      ((ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra).obj A) := by
    rw [iSup_boundedWittLatticeSubfunctor]
    exact Set.mem_univ _
  rw [Subfunctor.iSup_obj, Set.mem_iUnion] at h ⊢
  exact h.imp fun N ↦ mem_windowWittLatticeSubfunctor_neg_iff.mpr

/-- **The windows are closed.** For a lattice `Λ` over a perfect ring `A` there is an ideal `I` of
`A` such that a map `f : A ⟶ B` of perfect rings carries `Λ` into the window exactly when `f` kills
`I`. -/
theorem exists_ideal_map_mem_windowWittLatticeSubfunctor_iff (a b : ℤ) (Λ : WittLattice n A) :
    ∃ I : Ideal A.obj, ∀ {B : PerfAlg.{u} p} (f : A ⟶ B),
      (perfectWittLatticeFunctor p n).map f Λ ∈ (windowWittLatticeSubfunctor p n a b).obj B ↔
        I ≤ RingHom.ker f.hom.hom := by
  refine ⟨wittIncidenceIdeal (zpowSMul b (standard _ _ _)) Λ ⊔
    wittIncidenceIdeal Λ (zpowSMul a (standard _ _ _)), fun {B} f ↦ ?_⟩
  rw [sup_le_iff, wittIncidenceIdeal_le_ker_iff B.natCast_eq_zero,
    wittIncidenceIdeal_le_ker_iff B.natCast_eq_zero, awayNatCastBaseChange_zpowSMul,
    awayNatCastBaseChange_zpowSMul, awayNatCastBaseChange_standard]
  exact Iff.rfl

/-- If `Λ'` is in relative position `ν` with respect to `Λ`, then `Λ'` lies between `ξ ^ b Λ` and
`ξ ^ a Λ` exactly when all entries of `ν` lie between `a` and `b`. -/
private theorem scalar_smul_le_and_le_scalar_smul_iff {R K ι : Type*} [CommRing R] [CommRing K]
    [Algebra R K] [FaithfulSMul R K] [Fintype ι] [DecidableEq ι] {ξ : R}
    {hξ : IsUnit (algebraMap R K ξ)} {ν : ι → ℤ} {Λ Λ' : ProjectiveLattice R K (ι → K)}
    (h : HasRelativePosition hξ ν Λ Λ') (hξ' : ¬ IsUnit ξ) :
    (GeneralLinearGroup.scalar ι (hξ.unit ^ b) • Λ ≤ Λ' ∧
      Λ' ≤ GeneralLinearGroup.scalar ι (hξ.unit ^ a) • Λ) ↔ ∀ i, a ≤ ν i ∧ ν i ≤ b := by
  obtain ⟨g, rfl, rfl⟩ := hasRelativePosition_iff.mp h
  rw [← mul_smul, ← mul_smul, GeneralLinearGroup.scalar_commute, GeneralLinearGroup.scalar_commute,
    mul_smul, mul_smul, ProjectiveLattice.smul_le_smul_iff, ProjectiveLattice.smul_le_smul_iff,
    ← diagonal_const, ← diagonal_const, diagonal_le_diagonal_iff hξ', diagonal_le_diagonal_iff hξ',
    and_comm]
  exact forall_and.symm

/-- **The windows as unions of Schubert bounds.** Multiplication by `p ^ (-a)` identifies the window
of the lattices between `p ^ b W(A)ⁿ` and `p ^ a W(A)ⁿ` with the union of the Schubert bounds
`Gr_{≤μ}` for the `μ : Fin n → ℕ` with all entries at most `b - a`. -/
theorem zpowSMul_neg_mem_wittTypeSubfunctor_iff_mem_window :
    zpowSMul (-a) Λ ∈ (wittTypeSubfunctor p n {μ | ∀ i, μ i + a ≤ b}).obj A ↔
      Λ ∈ (windowWittLatticeSubfunctor p n a b).obj A := by
  rw [mem_wittTypeSubfunctor, mem_windowWittLatticeSubfunctor,
    le_iff_forall_perfectField A.natCast_eq_zero, le_iff_forall_perfectField A.natCast_eq_zero]
  simp only [← forall_and, zpowSMul_def]
  refine forall₄_congr fun K _ _ _ ↦ forall_congr' fun φ ↦ ?_
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)
  have hp := WittVector.irreducible (p := p) (k := K)
  simp only [awayNatCastBaseChange_scalar_smul _ _ _ hu, awayNatCastBaseChange_standard]
  -- Both sides are conditions on the relative position `ν` of the standard lattice and `Λ` at `K`.
  obtain ⟨ν, hν⟩ := exists_hasRelativePosition hu (standard _ _ (Fin n))
    (Λ.awayNatCastBaseChange (WittVector.map φ)) hp
  have key (μ : Fin n → ℕ) : (GeneralLinearGroup.scalar (Fin n) (hu.unit ^ (-a)) •
      Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ ↔
        Majorizes ν fun i ↦ μ i + a := by
    rw [← hν.hasRelativePositionLE_iff_majorizes hp, ← hasRelativePositionLE_scalar_smul_iff (-a),
      ← hasRelativePositionLE_standard_natCast_iff (hξ := hu) hp]
    simp only [add_neg_cancel_right]
  simp only [key, scalar_smul_le_and_le_scalar_smul_iff hν hp.not_isUnit]
  refine ⟨fun ⟨μ, hμ, h⟩ i ↦ ⟨h.le_apply (fun j ↦ by simp) i, h.apply_le hμ i⟩, fun h ↦
    ⟨fun i ↦ (ν i - a).toNat, fun i ↦ by grind, ?_⟩⟩
  convert Majorizes.refl ν with i
  grind

/-! ### Bounded relative position -/

/-- **The bound `Gr_{≤μ}` for integral `μ`.** For `μ : Fin n → ℤ`, the points over a perfect ring
`A` with `p = 0` are the finite projective `W(A)`-lattices in `W(A)[1/p]ⁿ` which at every perfect
field over `A` are in relative position at most `μ` with respect to the standard lattice
`W(A)ⁿ`. -/
noncomputable def relativePositionLEWittLatticeSubfunctor (p : ℕ) [Fact p.Prime] {n : ℕ}
    (μ : Fin n → ℤ) : Subfunctor (perfectWittLatticeFunctor.{u} p n) where
  obj A := {Λ : WittLattice n A | HasWittRelativePositionLE μ (standard _ _ _) Λ}
  map {A B} f Λ hΛ := by
    have h := HasWittRelativePositionLE.awayNatCastBaseChange hΛ f.hom.hom
    rwa [awayNatCastBaseChange_standard] at h

/-- Membership in `Gr_{≤μ}` for integral `μ`. -/
@[simp]
theorem mem_relativePositionLEWittLatticeSubfunctor {μ : Fin n → ℤ} :
    Λ ∈ (relativePositionLEWittLatticeSubfunctor p μ).obj A ↔
      HasWittRelativePositionLE μ (standard _ _ _) Λ :=
  Iff.rfl

/-- For `μ : Fin n → ℕ`, the bound on the relative position is the bound on the type of the
quotient of the standard lattice. The right hand side is the Schubert bound
`TauCeti.AffineGrassmannian.schubertWittLatticeSubfunctor`, by
`TauCeti.AffineGrassmannian.mem_wittTypeSubfunctor_singleton_iff`. -/
theorem mem_relativePositionLEWittLatticeSubfunctor_natCast_iff {μ : Fin n → ℕ} :
    Λ ∈ (relativePositionLEWittLatticeSubfunctor p fun i ↦ (μ i : ℤ)).obj A ↔
      Λ ∈ (wittTypeSubfunctor p n {μ}).obj A := by
  rw [mem_relativePositionLEWittLatticeSubfunctor, hasWittRelativePositionLE_standard_natCast_iff,
    mem_wittTypeSubfunctor]
  simp only [Set.mem_singleton_iff, exists_eq_left]

/-- **Integral bounds as Schubert bounds.** If `ν i = μ i + a` with natural numbers `μ i`, then
multiplication by `p ^ (-a)` identifies `Gr_{≤ν}` with `Gr_{≤μ}`. -/
theorem zpowSMul_neg_mem_wittTypeSubfunctor_singleton_iff {μ : Fin n → ℕ} {ν : Fin n → ℤ}
    (h : ∀ i, ν i = μ i + a) :
    zpowSMul (-a) Λ ∈ (wittTypeSubfunctor p n {μ}).obj A ↔
      Λ ∈ (relativePositionLEWittLatticeSubfunctor p ν).obj A := by
  rw [← mem_relativePositionLEWittLatticeSubfunctor_natCast_iff,
    mem_relativePositionLEWittLatticeSubfunctor, mem_relativePositionLEWittLatticeSubfunctor,
    ← hasWittRelativePositionLE_scalar_smul_iff (μ := ν) (-a), ← zpowSMul_def]
  simp only [h, add_neg_cancel_right]

/-- If all entries of `ν` are at least `a`, then the lattices in `Gr_{≤ν}` are contained in
`p ^ a W(A)ⁿ`. -/
theorem le_zpowSMul_standard_of_mem_relativePositionLEWittLatticeSubfunctor {ν : Fin n → ℤ}
    (hν : ∀ i, a ≤ ν i) (hΛ : Λ ∈ (relativePositionLEWittLatticeSubfunctor p ν).obj A) :
    Λ ≤ zpowSMul a (standard _ _ _) :=
  zpowSMul_neg_le_iff.mp <| le_standard_of_mem_wittTypeSubfunctor <|
    (zpowSMul_neg_mem_wittTypeSubfunctor_singleton_iff (μ := fun i ↦ (ν i - a).toNat)
      fun i ↦ by have := hν i; lia).mpr hΛ

/-! ### Multiplication by a power of `p` as a map to the effective lattices -/

/-- **Multiplication by `p ^ (-a)`**, as a map from a subfunctor `F` of the Witt vector affine
Grassmannian whose points are lattices contained in `p ^ a W(A)ⁿ` to the functor of the lattices
contained in `W(A)ⁿ`. The quotient `W(A)ⁿ ⧸ p ^ (-a) Λ` is isomorphic to `p ^ a W(A)ⁿ ⧸ Λ`, so the
pullback of the determinant line `TauCeti.AffineGrassmannian.wittDetLine` along this map is the
determinant line of the quotients `p ^ a W(A)ⁿ ⧸ Λ`. -/
noncomputable def zpowSMulToEffective (a : ℤ) (F : Subfunctor (perfectWittLatticeFunctor.{u} p n))
    (hF : ∀ {A : PerfAlg.{u} p} {Λ : WittLattice n A}, Λ ∈ F.obj A →
      Λ ≤ zpowSMul a (standard _ _ _)) :
    F.toFunctor ⟶ (effectiveWittLatticeSubfunctor p n).toFunctor where
  app A := ↾fun Λ ↦ ⟨zpowSMul (-a) (Λ.val : WittLattice n A),
    mem_effectiveWittLatticeSubfunctor.mpr (zpowSMul_neg_le_iff.mpr (hF Λ.property))⟩
  naturality A B f := by
    ext Λ
    exact Subtype.ext (awayNatCastBaseChange_zpowSMul f (-a) Λ.val).symm

/-- The map `TauCeti.AffineGrassmannian.zpowSMulToEffective` sends `Λ` to `p ^ (-a) Λ`. -/
@[simp]
theorem coe_zpowSMulToEffective_app (F : Subfunctor (perfectWittLatticeFunctor.{u} p n)) (hF)
    (Λ : F.toFunctor.obj A) :
    dsimp% ((zpowSMulToEffective a F hF).app A Λ).val = zpowSMul (-a) (Λ.val : WittLattice n A) :=
  (rfl)

end TauCeti.AffineGrassmannian
