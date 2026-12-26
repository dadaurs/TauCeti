/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Sections.Model

import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Projective.Step

/-!
# Projectivity of the Witt vector Schubert varieties

Let `p` be a prime and `μ : Fin n → ℕ`. The Witt vector Schubert variety `Gr_{≤μ}` is the functor on
perfect rings `A` with `p = 0` whose points are the finite projective `W(A)`-lattices `Λ` in
`W(A)[1/p]ⁿ` contained in `W(A)ⁿ` such that `W(A)ⁿ ⧸ Λ` has type at most `μ` at every perfect field
over `A`. This file proves Theorem 8.3 of Bhatt and Scholze: `Gr_{≤μ}` is represented by the
perfection of a projective scheme over `𝔽_p`, and the determinant line of `W(A)ⁿ ⧸ Λ` corresponds to
an ample line bundle on it
(`TauCeti.AffineGrassmannian.exists_isProjectiveOver_perfection_iso_schubert`).

More generally this holds for the union `Gr_S` of the `Gr_{≤μ}` with `μ` in a finite set `S`
(`TauCeti.AffineGrassmannian.hasAmpleModel_of_finite`). The proof adds one type at a time, starting
with the empty union, which has no points over fields. The type `μ` added is a maximal one, so that
all types below `μ` which are not equivalent to `μ` are present already, as
`TauCeti.AffineGrassmannian.HasAmpleModel.insert` requires.

## Main definitions

* `TauCeti.AffineGrassmannian.perfectSchubertIso p μ`: the identification of `Gr_{≤μ}` with the
  union `Gr_{{μ}}`.
* `TauCeti.AffineGrassmannian.perfectSchubertι p μ`: the inclusion of `Gr_{≤μ}` in the functor of
  effective lattices, on which the determinant line is defined.

## Main results

* `TauCeti.AffineGrassmannian.hasAmpleModel_of_finite`: the theorem for finite unions `Gr_S`.
* `TauCeti.AffineGrassmannian.exists_isProjectiveOver_perfection_iso_schubert`: **Theorem 8.3 of
  Bhatt and Scholze**, the projectivity of `Gr_{≤μ}`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 8.3 and its proof.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AffineGrassmannian

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S T : Set (Fin n → ℕ)}

/-! ### Finite unions of Schubert bounds -/

/-- An ample model of `Gr_S` is a model of every functor `F` isomorphic to `Gr_S`, with the pullback
of the determinant line to `F`. -/
private theorem HasAmpleModel.exists_iso (h : HasAmpleModel.{u} p n S) {F : PerfAlg.{u} p ⥤ Type u}
    (η : F ≅ (wittTypeSubfunctor p n S).toFunctor) :
    ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of (Fp.{u} p)))) (_ : X.IsProjectiveOver (Fp.{u} p))
      (hX : (p : Γ(X, ⊤)) = 0) (e : F ≅ perfectPoints p (X.perfection p hX))
      (L : InvertibleSheaf (X.perfection p hX)),
      (LineBundleClass.mk L).IsAmple ∧
        Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p _).obj L.obj) ≅
          (PointModule.pullback (η.hom ≫ wittTypeι p n S)).obj (wittDetLine p n)) := by
  obtain ⟨X, hO, hP, hX, e, L, hL, hdet⟩ := hasAmpleModel_iff.mp h
  exact ⟨X, hO, hP, hX, η ≪≫ e, L, hL, PointModule.nonempty_pullback_comp_iso η.hom hdet⟩

/-- Whether `Gr_S` has an ample model depends only on the functor `Gr_S`, not on the set `S` of
types. -/
private theorem HasAmpleModel.congr (hS : HasAmpleModel.{u} p n S)
    (h : wittTypeSubfunctor.{u} p n S = wittTypeSubfunctor p n T) : HasAmpleModel.{u} p n T :=
  hasAmpleModel_iff.mpr <| hS.exists_iso
    { hom := Subfunctor.homOfLe h.ge
      inv := Subfunctor.homOfLe h.le }

variable (p n) in
/-- The empty union `Gr_∅` has an ample model, as it has no points over fields. -/
private theorem hasAmpleModel_empty : HasAmpleModel.{u} p n ∅ := by
  have h (K : PerfAlg.{u} p) (hK : IsField K.obj)
      (Λ : (wittTypeSubfunctor.{u} p n ∅).toFunctor.obj K) : False := by
    let := hK.toField
    have : CharP K.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr K.natCast_eq_zero
    obtain ⟨μ, hμ, -⟩ :=
      (mem_wittTypeSubfunctor_iff_exists_hasQuotientTypeLE K.property).mp Λ.property
    exact hμ
  exact hasAmpleModel_of_separating (m := 1) (N := 0) one_pos (fun i ↦ i.elim0)
    fun K hK ↦ ⟨fun Λ ↦ (h K hK Λ).elim, fun Λ ↦ (h K hK Λ).elim⟩

/-- `TauCeti.AffineGrassmannian.hasAmpleModel_of_finite` for a set of types which contains all
antitone types majorized by one of its members. -/
private theorem hasAmpleModel_of_forall_majorizes_mem (T : Finset (Fin n → ℕ))
    (hT : ∀ ν, Antitone ν → ∀ ρ ∈ T, Majorizes ν ρ → ν ∈ T) : HasAmpleModel.{u} p n T := by
  classical
  induction T using Finset.strongInduction with | H T ih
  obtain rfl | hne := T.eq_empty_or_nonempty
  · simpa using hasAmpleModel_empty.{u} p n
  -- Take a maximal type `μ` and remove all types equivalent to it.
  obtain ⟨μ, hμT, hmax⟩ := T.exists_maximalFor (fun ν i ↦ maxSubsetSum i ν) hne
  have hmem {ν} : ν ∈ T.filter (¬ Majorizes μ ·) ↔ ν ∈ T ∧ ¬ Majorizes μ ν := Finset.mem_filter
  have hmod := ih (T.filter (¬ Majorizes μ ·))
    (Finset.filter_ssubset.mpr ⟨μ, hμT, not_not.mpr (.refl μ)⟩) fun ν hν ρ hρ h ↦
      hmem.mpr ⟨hT ν hν ρ (hmem.mp hρ).1 h, fun h' ↦ (hmem.mp hρ).2 (h'.trans h)⟩
  -- Adding `μ` to the remaining types gives the same union as `T`.
  refine (hmod.insert (μ := μ) fun ν hν ↦ ?_).congr (le_antisymm
    (wittTypeSubfunctor_mono (Set.insert_subset hμT fun ν hν ↦ (hmem.mp hν).1))
    (wittTypeSubfunctor_le_of_forall_exists_majorizes fun ν hν ↦ ?_))
  · obtain ⟨hanti, _, rfl, h⟩ := mem_lowerTypes.mp hν
    exact or_iff_not_imp_right.mpr fun h' ↦
      mem_lowerTypes.mpr ⟨hanti, ν, hmem.mpr ⟨hT ν hanti _ hμT h, h'⟩, .refl ν⟩
  · by_cases h : Majorizes μ ν
    · exact ⟨μ, .inl rfl, h.sum.symm, hmax hν h.sums⟩
    · exact ⟨ν, .inr (hmem.mpr ⟨hν, h⟩), .refl ν⟩

/-- **Finite unions of Witt vector Schubert varieties are perfections of projective schemes.** For a
finite set `S` of types, the union `Gr_S` of the `Gr_{≤μ}`, `μ ∈ S`, is represented by the
perfection of a projective `𝔽_p`-scheme, on which the determinant line is ample. The converse is
`TauCeti.AffineGrassmannian.HasAmpleModel.finite`. -/
theorem hasAmpleModel_of_finite (hS : S.Finite) : HasAmpleModel.{u} p n S := by
  have hfin := finite_lowerTypes hS
  have := hasAmpleModel_of_forall_majorizes_mem.{u} (p := p) hfin.toFinset fun ν hν ρ hρ h ↦ by
    rw [Set.Finite.mem_toFinset, ← lowerTypes_lowerTypes]
    exact mem_lowerTypes.mpr ⟨hν, ρ, hfin.mem_toFinset.mp hρ, h⟩
  rw [hfin.coe_toFinset] at this
  exact this.congr (wittTypeSubfunctor_lowerTypes S)

/-! ### The Schubert variety of one type -/

/-- The Schubert bound `Gr_{≤μ}` on perfect rings is the union `Gr_S` for `S = {μ}`. -/
noncomputable def perfectSchubertIso (p : ℕ) [Fact p.Prime] {n : ℕ} (μ : Fin n → ℕ) :
    perfectSchubertFunctor.{u} p n μ ≅ (wittTypeSubfunctor p n {μ}).toFunctor :=
  NatIso.ofComponents fun _ ↦
    (Equiv.subtypeEquivRight fun _ ↦ mem_wittTypeSubfunctor_singleton_iff.symm).toIso

/-- `TauCeti.AffineGrassmannian.perfectSchubertIso` does not change the lattice. -/
@[simp]
theorem coe_perfectSchubertIso_hom_app (μ : Fin n → ℕ) {A : PerfAlg.{u} p}
    (Λ : (perfectSchubertFunctor p n μ).obj A) :
    dsimp% ((perfectSchubertIso p μ).hom.app A Λ).val = Λ.val :=
  (rfl)

/-- The inverse of `TauCeti.AffineGrassmannian.perfectSchubertIso` does not change the lattice. -/
@[simp]
theorem coe_perfectSchubertIso_inv_app (μ : Fin n → ℕ) {A : PerfAlg.{u} p}
    (Λ : (wittTypeSubfunctor p n {μ}).toFunctor.obj A) :
    dsimp% ((perfectSchubertIso p μ).inv.app A Λ).val = Λ.val :=
  (rfl)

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
  (rfl)

/-- The inclusion of `Gr_{≤μ}` in the effective lattices is that of the union `Gr_S` for
`S = {μ}`. -/
@[reassoc (attr := simp)]
theorem perfectSchubertIso_hom_comp_wittTypeι (μ : Fin n → ℕ) :
    (perfectSchubertIso.{u} p μ).hom ≫ wittTypeι p n {μ} = perfectSchubertι p μ :=
  (rfl)

/-- **The Witt vector Schubert varieties are perfections of projective schemes** (Theorem 8.3 of
Bhatt and Scholze). For every family `μ : Fin n → ℕ`, the functor `Gr_{≤μ}` on perfect rings `A`
with `p = 0` is represented by the perfection of a projective `𝔽_p`-scheme `X`. The determinant line
of `W(A)ⁿ ⧸ Λ`, for `Λ ∈ Gr_{≤μ}(A)`, corresponds to an ample line bundle `L` on the perfection. -/
theorem exists_isProjectiveOver_perfection_iso_schubert (p : ℕ) [Fact p.Prime] {n : ℕ}
    (μ : Fin n → ℕ) :
    ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of (Fp.{u} p)))) (_ : X.IsProjectiveOver (Fp.{u} p))
      (hX : (p : Γ(X, ⊤)) = 0)
      (e : perfectSchubertFunctor.{u} p n μ ≅ perfectPoints p (X.perfection p hX))
      (L : InvertibleSheaf (X.perfection p hX)),
      (LineBundleClass.mk L).IsAmple ∧
        Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p _).obj L.obj) ≅
          (PointModule.pullback (perfectSchubertι p μ)).obj (wittDetLine p n)) :=
  (hasAmpleModel_of_finite (Set.finite_singleton μ)).exists_iso (perfectSchubertIso p μ)

end TauCeti.AffineGrassmannian
