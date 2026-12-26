/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.PluckerSections

import TauCeti.Algebra.Order.BigOperators.Majorization.SumMin
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Effective
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.FieldPoints

/-!
# Lattices of exact type in unions of Schubert bounds

Let `A` be a perfect ring with `p = 0`. A lattice `Λ ⊆ W(A)ⁿ` has exact type `μ : Fin n → ℕ` if
`W(A)ⁿ ⧸ Λ ≃ ∏ j, W(A) ⧸ p ^ μ j` (`TauCeti.AffineGrassmannian.HasExactType`). This file relates
exact types to the unions `Gr_S` of the Schubert bounds `Gr_{≤ν}`, `ν ∈ S`.

Exact type is preserved by base change (`TauCeti.AffineGrassmannian.HasExactType.map`). So for
`A ≠ 0` a lattice of exact type `μ` lies in `Gr_S` exactly when `μ` is majorized by a member of `S`
(`TauCeti.AffineGrassmannian.HasExactType.mem_wittTypeSubfunctor_iff`).

Over a perfect field every lattice `Λ ⊆ W(K)ⁿ` has an exact type, unique up to order. Let `μ` be a
type such that each antitone type majorized by `μ` lies below a member of `S` or majorizes `μ`. For
antitone `μ` this says that `S` bounds all types strictly below `μ`. Then every point of
`Gr_{S ∪ {μ}}` over `K` lies in `Gr_S` or has exact type `μ`
(`TauCeti.AffineGrassmannian.mem_wittTypeSubfunctor_or_hasExactType`): adding `μ` to `S` adds at
most one Schubert cell. This is the case distinction in the proof of Bhatt and Scholze that Witt
vector Schubert varieties are projective, by induction on the type.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 8.1 and proof of Theorem 8.3.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Set (Fin n → ℕ)} {μ : Fin n → ℕ}
  {A B K : PerfAlg.{u} p}

local notation "𝕎" => WittVector p

/-- **Exact type is preserved by base change.** -/
theorem HasExactType.map {Λ : WittLattice n A} (h : HasExactType μ Λ) (f : A ⟶ B) :
    HasExactType μ ((perfectWittLatticeFunctor p n).map f Λ) := by
  obtain ⟨hle, ⟨e⟩⟩ := hasExactType_iff.mp h
  let := (WittVector.map (p := p) f.hom.hom).toAlgebra
  have hle' := awayNatCastBaseChange_mono (WittVector.map f.hom.hom) hle
  have g := relQuotientAwayNatCastBaseChangeEquiv (WittVector.map f.hom.hom) hle
  rw [awayNatCastBaseChange_standard] at hle' g
  have q (k : ℕ) : 𝕎 B.obj ⊗[𝕎 A.obj] (𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)} ^ k) ≃ₗ[𝕎 B.obj]
      𝕎 B.obj ⧸ Ideal.span {(p : 𝕎 B.obj)} ^ k :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot _ _).symm.toLinearEquiv ≪≫ₗ
      Submodule.quotEquivOfEq _ _ (by simp [Ideal.map_pow, Ideal.map_span])
  exact hasExactType_iff.mpr ⟨hle', ⟨g.symm ≪≫ₗ e.baseChange _ _ _ _ ≪≫ₗ
    TensorProduct.piRight _ _ _ _ ≪≫ₗ .piCongrRight fun j ↦ q (μ j)⟩⟩

/-- The case of a field in `TauCeti.AffineGrassmannian.HasExactType.mem_wittTypeSubfunctor_iff`. -/
private theorem HasExactType.mem_wittTypeSubfunctor_iff_of_isField (hK : IsField K.obj)
    {Λ : WittLattice n K} (h : HasExactType μ Λ) :
    Λ ∈ (wittTypeSubfunctor p n S).obj K ↔ ∃ ν ∈ S, Majorizes μ ν := by
  let := hK.toField
  have : CharP K.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr K.natCast_eq_zero
  obtain ⟨hle, ⟨f⟩⟩ := hasExactType_iff.mp h
  rw [← (WittVector.irreducible p).maximalIdeal_eq] at f
  refine (mem_wittTypeSubfunctor_iff_exists_hasQuotientTypeLE K.property).trans
    (exists_congr fun ν ↦ and_congr_right fun _ ↦ ?_)
  rw [hasQuotientTypeLE_iff_sum_min_le hle f, majorizes_iff_sum_eq_and_forall_sum_min_le, eq_comm]

/-- Over a nonzero ring, a lattice of exact type `μ` lies in `Gr_S` exactly when `μ` is majorized by
a member of `S`. -/
theorem HasExactType.mem_wittTypeSubfunctor_iff [Nontrivial A.obj] {Λ : WittLattice n A}
    (h : HasExactType μ Λ) :
    Λ ∈ (wittTypeSubfunctor p n S).obj A ↔ ∃ ν ∈ S, Majorizes μ ν := by
  have key {K : PerfAlg.{u} p} (hK : IsField K.obj) (f : A ⟶ K) :=
    (h.map f).mem_wittTypeSubfunctor_iff_of_isField (S := S) hK
  rw [mem_wittTypeSubfunctor_iff_forall_isField]
  refine ⟨fun h ↦ ?_, fun h _ hK f ↦ (key hK f).mpr h⟩
  obtain ⟨K, hK, ⟨f⟩⟩ := A.exists_isField_nonempty_hom
  exact (key hK f).mp (h K hK f)

/-- **Adding a type adds at most one cell.** Suppose that every antitone type majorized by `μ` is
majorized by a member of `S` or majorizes `μ`. Then a lattice in `Gr_{S ∪ {μ}}` over a perfect field
lies in `Gr_S` or has exact type `μ`. -/
theorem mem_wittTypeSubfunctor_or_hasExactType
    (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨ Majorizes μ ν)
    (hK : IsField K.obj) {Λ : WittLattice n K}
    (hΛ : Λ ∈ (wittTypeSubfunctor p n (insert μ S)).obj K) :
    Λ ∈ (wittTypeSubfunctor p n S).obj K ∨ HasExactType μ Λ := by
  let := hK.toField
  have : CharP K.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr K.natCast_eq_zero
  have hle := le_standard_of_mem_wittTypeSubfunctor hΛ
  -- Let `ν` be an exact type of `Λ`.
  obtain ⟨ν, ⟨f⟩⟩ := exists_linearEquiv_relQuotient_standard (Submonoid.powers (p : 𝕎 K.obj)) Λ
  rw [(WittVector.irreducible p).maximalIdeal_eq] at f
  have h : HasExactType ν Λ := hasExactType_iff.mpr ⟨hle, ⟨f⟩⟩
  rw [h.mem_wittTypeSubfunctor_iff_of_isField hK] at hΛ ⊢
  obtain ⟨ν', rfl | hν', hν⟩ := hΛ
  swap
  · exact .inl ⟨ν', hν', hν⟩
  -- Apply the hypothesis to the decreasing rearrangement of `ν`.
  refine (hμ (ν ∘ Tuple.sortDesc ν) (mem_lowerTypes.mpr ⟨Tuple.antitone_sortDesc ν, ν', rfl,
    (majorizes_comp_perm_left_iff _).mpr hν⟩)).imp (fun h' ↦ ?_) fun h' ↦ ?_
  · simpa only [majorizes_comp_perm_left_iff] using (mem_lowerTypes.mp h').2
  · -- The types `μ` and `ν` majorize each other, so they agree up to order.
    obtain ⟨σ, rfl⟩ := majorizes_both_iff_exists_perm.mp
      ⟨hν, (majorizes_comp_perm_right_iff _).mp h'⟩
    exact hasExactType_iff.mpr ⟨hle, ⟨f.trans (LinearEquiv.piCongrLeft _
      (fun j ↦ 𝕎 K.obj ⧸ Ideal.span {(p : 𝕎 K.obj)} ^ ν' j) σ)⟩⟩

end TauCeti.AffineGrassmannian
