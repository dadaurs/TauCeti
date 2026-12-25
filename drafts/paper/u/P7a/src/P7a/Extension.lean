/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import P7a.Model

import P7a.ExactType
import P7a.FunctorOfPoints
import P7a.Transport

/-!
# Extension of sections of powers of the determinant line

Let `Gr_S` be the union of the Schubert bounds `Gr_{≤ν}`, `ν ∈ S`, in the Witt vector affine
Grassmannian, and let `μ` be a further type which is not below a member of `S`, such that `S` bounds
the types strictly below `μ`. If `Gr_S` is the perfection of a projective scheme on which the
determinant line `D` is ample, then every section of a positive power of `D` over `Gr_S` extends to
`Gr_{S ∪ {μ}}` (`TauCeti.AffineGrassmannian.exists_section_insert_eval_eq`).

The proof uses the Demazure resolution of `Gr_{≤μ}`, which is the perfection `Y` of a projective
scheme. The augmented base locus of the pullback of `D` to `Y` lies over `Gr_S`. The preimage `B` of
`Gr_S` in `Y` maps to `Gr_S`, so the restriction of `D` to `B` is a pullback of an ample line
bundle, hence semiample. By the positivity theorem for line bundles in characteristic `p`, sections
of the positive powers of `D` extend from `B` to `Y`. A section over `Y` and one over `Gr_S` which
agree on `B` are glued to a section over `Gr_{S ∪ {μ}}`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), proof of Theorem 8.3.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Finset

universe u

namespace TauCeti.AffineGrassmannian

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Set (Fin n → ℕ)} {μ : Fin n → ℕ}

/-- Membership in `Gr_S` can be checked at perfect fields. -/
private theorem mem_wittTypeSubfunctor_of_forall_isField {A : PerfAlg.{u} p} {Λ : WittLattice n A}
    (h : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (f : A ⟶ K),
      (perfectWittLatticeFunctor p n).map f Λ ∈ (wittTypeSubfunctor p n S).obj K) :
    Λ ∈ (wittTypeSubfunctor p n S).obj A := by
  refine mem_wittTypeSubfunctor.mpr fun K _ _ _ φ ↦ ?_
  have hK : isPerfectFpAlgebra p (.of K) :=
    isPerfectFpAlgebra_iff.mpr ⟨‹_›, CharP.cast_eq_zero K p⟩
  exact (mem_wittTypeSubfunctor_iff_exists_hasQuotientTypeLE hK).mp
    (h ⟨.of K, hK⟩ (Field.toIsField K) (ObjectProperty.homMk (CommRingCat.ofHom φ)))

/-- For `S` and `μ` as in `TauCeti.AffineGrassmannian.mem_or_hasExactType`, with `μ` not below `S`,
the last lattice of a point of the resolution over a perfect field lies in `Gr_S` exactly when it
does not have exact type `μ`. -/
private theorem demazureResolutionEnd_mem_iff_not_hasExactType
    (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨ Majorizes μ ν) (hμS : ∀ ν ∈ S, ¬ Majorizes μ ν)
    {K : PerfAlg.{u} p} (hK : IsField K.obj) (c : (demazureResolution p n μ).obj K) :
    (demazureResolutionEnd μ).app K c ∈ (wittTypeSubfunctor p n S).obj K ↔
      ¬ HasExactType μ (c.val (univ.sup μ)) := by
  have hc := wittTypeSubfunctor_mono (Set.singleton_subset_iff.mpr (Set.mem_insert μ S)) _
    (demazureResolutionEnd_mem c)
  rw [demazureResolutionStep_app_apply] at hc ⊢
  refine ⟨fun h hex ↦ ?_, (mem_or_hasExactType hμ hK hc).resolve_right⟩
  obtain ⟨ν, hν, hμν⟩ := (hex.mem_wittTypeSubfunctor_iff hK).mp h
  exact hμS ν hν hμν

/-- **Extension of sections from `Gr_S` to `Gr_{S ∪ {μ}}`.** Suppose that `Gr_S` is the perfection
of a projective scheme with ample determinant line, that every antitone type majorized by `μ` is
majorized by a member of `S` or majorizes `μ`, and that `μ` is not majorized by a member of `S`.
Then every section over `Gr_S` of a positive power of the determinant line is the restriction of a
section over `Gr_{S ∪ {μ}}`. -/
theorem exists_section_insert_eval_eq (hmod : HasAmpleModel.{u} p n S)
    (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨ Majorizes μ ν)
    (hμS : ∀ ν ∈ S, ¬ Majorizes μ ν) {m : ℕ} (hm : 0 < m)
    (t : (schubertDetPow.{u} p n S m).sections) :
    ∃ w : (schubertDetPow.{u} p n (insert μ S) m).sections,
      ∀ (A : PerfAlg.{u} p) (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A)
        (hΛ : Λ.val ∈ (wittTypeSubfunctor p n S).obj A),
        PointModule.eval w Λ = PointModule.eval t ⟨Λ.val, hΛ⟩ := by
  obtain ⟨X, _, _, hX, e, L, A, M, N, hL, hN, hLN, hA, hM⟩ :=
    exists_projective_model_wittDetLine.{u} p μ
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
        refine mem_wittTypeSubfunctor_of_forall_isField fun K hK f ↦ ?_
        exact NatTrans.naturality_apply (perfectPointsMap p (i.perfection p hB hX) ≫ e.inv ≫
          demazureResolutionEnd μ) f y ▸ (hBS K hK _).mpr ⟨Spec.map f.hom ≫ y, rfl⟩
  have hσ : σ ≫ wittTypeι p n S = perfectPointsMap p (i.perfection p hB hX) ≫ e.inv ≫
      demazureResolutionToEffective μ := by
    rw [← cancel_mono (Subfunctor.ι _), Category.assoc, Category.assoc, Category.assoc,
      demazureResolutionToEffective_ι, Subfunctor.homOfLe_ι]
    exact Subfunctor.lift_ι _ _
  obtain ⟨s, hs⟩ := exists_section_pullback_eval_eq (X ↘ Spec (.of (Fp.{u} p))) hB hl hL e' hL'
    ((PointModule.nonempty_iso_pullback_inv e' h').map (· ≪≫
      ((PointModule.pullbackComp e'.inv (wittTypeι p n S)).app _).symm)) hσ hm t
  obtain ⟨w, -, hw⟩ := exists_section_insert_of_iso e s t fun K hK x Λ h ↦ by
    have h' := demazureResolutionEnd_eq_of_map_eq h
    obtain ⟨y, rfl⟩ := (hBS K hK x).mp (h' ▸ Λ.property)
    obtain rfl : σ.app K y = Λ := Subtype.ext h'
    exact hs K y h
  exact ⟨w, hw⟩

end TauCeti.AffineGrassmannian
