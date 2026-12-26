/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Sections.Model

import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.ExactType
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.FieldPoints
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.ClosedSubscheme
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Extension
import TauCeti.RingTheory.Perfect.PointModule.Transport

/-!
# Extension of sections of powers of the determinant line

Let `Gr_S` be the union of the Schubert bounds `Gr_{≤ν}`, `ν ∈ S`, in the Witt vector affine
Grassmannian, and let `μ` be a further type such that `S` bounds the types strictly below `μ`. If
`Gr_S` is the perfection of a projective scheme on which the determinant line `D` is ample, then
every section of a positive power of `D` over `Gr_S` extends to `Gr_{S ∪ {μ}}`
(`TauCeti.AffineGrassmannian.exists_section_insert_eval_eq`).

If `μ` is below a member of `S`, then `Gr_{S ∪ {μ}} = Gr_S`. Otherwise the proof uses the Demazure
resolution of `Gr_{≤μ}`, which is the perfection `Y` of a projective scheme. The augmented base
locus of the pullback of `D` to `Y` lies over `Gr_S`. The preimage `B` of `Gr_S` in `Y` maps to
`Gr_S`, so the restriction of `D` to `B` is a pullback of an ample line bundle, hence semiample. By
Keel's theorem on semiample line bundles in characteristic `p`, in the form for the augmented base
locus, sections of the positive powers of `D` extend from `B` to `Y`. A section over `Y` and one
over `Gr_S` which agree on `B` are glued to a section over `Gr_{S ∪ {μ}}`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), proof of Theorem 8.3.
* S. Keel, *Basepoint freeness for nef and big line bundles in positive characteristic*, Ann. of
  Math. (2) 149 (1999), 253–286, Theorem 1.9.
* P. Cascini, J. McKernan and M. Mustaţă, *The augmented base locus in positive characteristic*,
  Proc. Edinb. Math. Soc. (2) 57 (2014), 79–87, Corollaries 3.4 and 3.6.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Finset

universe u

namespace TauCeti.AffineGrassmannian

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Set (Fin n → ℕ)} {μ : Fin n → ℕ}

/-- For `S` and `μ` as in `TauCeti.AffineGrassmannian.mem_wittTypeSubfunctor_or_hasExactType`, with
`μ` not below `S`, the last lattice of a point of the resolution over a perfect field lies in `Gr_S`
exactly when it does not have exact type `μ`. -/
private theorem demazureResolutionEnd_mem_iff_not_hasExactType
    (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨ Majorizes μ ν) (hμS : ∀ ν ∈ S, ¬ Majorizes μ ν)
    {K : PerfAlg.{u} p} (hK : IsField K.obj) (c : (demazureResolution p n μ).obj K) :
    (demazureResolutionEnd μ).app K c ∈ (wittTypeSubfunctor p n S).obj K ↔
      ¬ HasExactType μ (c.val (univ.sup μ)) := by
  have hc := wittTypeSubfunctor_mono (Set.singleton_subset_iff.mpr (Set.mem_insert μ S)) _
    (demazureResolutionEnd_mem c)
  rw [demazureResolutionStep_app_apply] at hc ⊢
  have := hK.nontrivial
  refine ⟨fun h hex ↦ ?_, (mem_wittTypeSubfunctor_or_hasExactType hμ hK hc).resolve_right⟩
  obtain ⟨ν, hν, hμν⟩ := hex.mem_wittTypeSubfunctor_iff.mp h
  exact hμS ν hν hμν

/-- The case of `TauCeti.AffineGrassmannian.exists_section_insert_eval_eq` in which `μ` is not
majorized by a member of `S`. -/
private theorem exists_section_insert_eval_eq_of_not_majorizes (hmod : HasAmpleModel.{u} p n S)
    (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨ Majorizes μ ν)
    (hμS : ∀ ν ∈ S, ¬ Majorizes μ ν) {m : ℕ} (hm : 0 < m)
    (t : (schubertDetPow.{u} p n S m).sections) :
    ∃ w : (schubertDetPow.{u} p n (insert μ S) m).sections,
      ∀ (A : PerfAlg.{u} p) (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A)
        (hΛ : Λ.val ∈ (wittTypeSubfunctor p n S).obj A),
        PointModule.eval w Λ = PointModule.eval t ⟨Λ.val, hΛ⟩ := by
  obtain ⟨X, _, _, hX, e, L, A, M, N, hL, hN, hLN, hA, hM⟩ :=
    exists_isProjectiveOver_iso_demazureResolution_and_pow_eq_mul.{u} p μ
  obtain ⟨X', _, _, hX', e', L', hL', h'⟩ := hasAmpleModel_iff.mp hmod
  -- The points of `X^perf` which map to `Gr_S` form the perfection of a closed subscheme `B`. It
  -- contains the augmented base locus of `L`.
  obtain ⟨B, hB, i, _, hBS, hBM⟩ := exists_isClosedImmersion_iff_of_forall_exists_section M
    (Q := fun K x ↦ (demazureResolutionEnd μ).app K (e.inv.app K x) ∈
      (wittTypeSubfunctor p n S).obj K) fun K hK x hx ↦ by
        have h {K : PerfAlg.{u} p} (hK : IsField K.obj) (c : (demazureResolution p n μ).obj K) :=
          demazureResolutionEnd_mem_iff_not_hasExactType hμ hμS hK c
        obtain ⟨v, hv, hv'⟩ := hM K hK x (not_not.mp ((h hK _).not.mp hx))
        exact ⟨v, hv, fun K' hK' x' h' ↦ hv' K' hK' x' ((h hK' _).mp h')⟩
  have hl : (LineBundleClass.mk L).augmentedBaseLocus ⊆
      X.fromPerfection p hX ⁻¹' Set.range i := by
    rw [← Set.compl_subset_compl]
    exact fun y hy ↦ LineBundleClass.notMem_augmentedBaseLocus_iff.mpr
      ⟨N, hN, M, by rwa [hLN, mul_inv_cancel_right], hBM y hy⟩
  let σ : perfectPoints p (B.perfection p hB) ⟶ (wittTypeSubfunctor.{u} p n S).toFunctor :=
    Subfunctor.lift (perfectPointsMap p (i.perfection p hB hX) ≫ e.inv ≫ demazureResolutionEnd μ)
      fun A ↦ by
        rintro _ ⟨y, rfl⟩
        refine mem_wittTypeSubfunctor_iff_forall_isField.mpr fun K hK f ↦ ?_
        exact NatTrans.naturality_apply (perfectPointsMap p (i.perfection p hB hX) ≫ e.inv ≫
          demazureResolutionEnd μ) f y ▸ (hBS K hK _).mpr ⟨Spec.map f.hom ≫ y, rfl⟩
  have hσ : σ ≫ wittTypeι p n S = perfectPointsMap p (i.perfection p hB hX) ≫ e.inv ≫
      demazureResolutionToEffective μ := by
    rw [← cancel_mono (Subfunctor.ι _), Category.assoc, Category.assoc, Category.assoc,
      demazureResolutionToEffective_ι, Subfunctor.homOfLe_ι]
    exact Subfunctor.lift_ι _ _
  obtain ⟨s, hs⟩ := exists_section_pullback_eval_eq (X ↘ Spec (.of (Fp.{u} p))) hB hl hL e'.hom
    hL'.isSemiample h' hσ hm t
  obtain ⟨w, -, hw⟩ := exists_section_insert_of_iso e s t fun K hK x Λ h ↦ by
    have h' := demazureResolutionEnd_eq_of_map_eq h
    obtain ⟨y, rfl⟩ := (hBS K hK x).mp (h' ▸ Λ.property)
    obtain rfl : σ.app K y = Λ := Subtype.ext h'
    exact hs K y h
  exact ⟨w, hw⟩

/-- **Extension of sections from `Gr_S` to `Gr_{S ∪ {μ}}`.** Suppose that `Gr_S` is the perfection
of a projective scheme with ample determinant line, and that every antitone type majorized by `μ` is
majorized by a member of `S` or majorizes `μ`. Then every section over `Gr_S` of a positive power of
the determinant line is the restriction of a section over `Gr_{S ∪ {μ}}`. -/
theorem exists_section_insert_eval_eq (hmod : HasAmpleModel.{u} p n S)
    (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨ Majorizes μ ν) {m : ℕ} (hm : 0 < m)
    (t : (schubertDetPow.{u} p n S m).sections) :
    ∃ w : (schubertDetPow.{u} p n (insert μ S) m).sections,
      ∀ (A : PerfAlg.{u} p) (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A)
        (hΛ : Λ.val ∈ (wittTypeSubfunctor p n S).obj A),
        PointModule.eval w Λ = PointModule.eval t ⟨Λ.val, hΛ⟩ := by
  by_cases hμS : ∃ ν ∈ S, Majorizes μ ν
  · -- In this case `Gr_{S ∪ {μ}} = Gr_S`.
    have hle : wittTypeSubfunctor.{u} p n (insert μ S) ≤ wittTypeSubfunctor p n S :=
      wittTypeSubfunctor_le_of_forall_exists_majorizes
        (Set.forall_mem_insert.mpr ⟨hμS, fun ν hν ↦ ⟨ν, hν, .refl ν⟩⟩)
    obtain ⟨w, hw⟩ := PointModule.exists_section_eval_eq_of_surjective
      (σ := Subfunctor.homOfLe hle) (ι := wittTypeι p n S) (g := 𝟙 _)
      (ψ := wittTypeι p n (insert μ S)) rfl (PointModule.surjective_pullbackSection _ _) t
    exact ⟨w, fun A Λ _ ↦ (PointModule.restrict_id (M := tensorPow (wittDetLine p n) m) _
      (Functor.map_id_apply _ _ _) _).symm.trans (hw A Λ _)⟩
  exact exists_section_insert_eval_eq_of_not_majorizes hmod hμ (by simpa using hμS) hm t

end TauCeti.AffineGrassmannian
