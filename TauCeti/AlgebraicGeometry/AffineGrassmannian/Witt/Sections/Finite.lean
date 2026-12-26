/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Sections.Model
public import TauCeti.RingTheory.Perfect.PointModule.NoetherianCover

import Mathlib.Algebra.Field.ULift
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.ExactType
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Cover
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Sections.Separation
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.NoetherianCover
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.RingTheory.Perfect.PointModule.CommonPower
import TauCeti.RingTheory.Perfect.PointModule.Separation

/-!
# Finitely many sections of one power of the determinant line separate lattices

Let `S` be a set of types, let `μ` be a further type such that `S` bounds the types strictly below
`μ`, and suppose that the union `Gr_S` of Witt vector Schubert varieties is the perfection of a
projective scheme on which the determinant line is ample. The sections of the powers of the
determinant line over `Gr_{S ∪ {μ}}` generate them at all points over perfect fields and separate
these points, in degrees that depend on the points. This file proves that finitely many sections of
one power suffice (`TauCeti.AffineGrassmannian.exists_finite_family_separating`). So they define an
injection of `Gr_{S ∪ {μ}}` into a projective space.

The argument uses the noetherian property. It applies because the points of `Gr_S`, for any finite
`S`, over perfect fields are the last lattices of Demazure chains with type in `S`, and the Demazure
resolutions are perfections of projective schemes over `𝔽_p`. So the pairs of points of `Gr_S` have
a noetherian cover (`TauCeti.AffineGrassmannian.hasNoetherianCover_prod_wittTypeSubfunctor`), even
if it is not known that `Gr_S` is a scheme. Conversely `S` is finite if `Gr_S` has a noetherian
cover, in particular if `Gr_S` is the perfection of a projective scheme
(`TauCeti.AffineGrassmannian.HasAmpleModel.finite`).

## Main results

* `TauCeti.AffineGrassmannian.hasNoetherianCover_prod_wittTypeSubfunctor`: the pairs of points of
  `Gr_S` have a noetherian cover, for finite `S`.
* `TauCeti.AffineGrassmannian.HasAmpleModel.finite`: if `Gr_S` has an ample model, then `S` is
  finite.
* `TauCeti.AffineGrassmannian.exists_finite_family_separating`: finitely many sections of one power
  of the determinant line generate it and separate the points of `Gr_{S ∪ {μ}}`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 8.3 and its proof.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TensorProduct

universe u

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Set (Fin n → ℕ)}

/-- **The pairs of points of a finite union of Schubert bounds have a noetherian cover**, by the
products of the Demazure resolutions of its members. -/
theorem hasNoetherianCover_prod_wittTypeSubfunctor (hS : S.Finite) :
    HasNoetherianCover (FunctorToTypes.prod (wittTypeSubfunctor.{u} p n S).toFunctor
      (wittTypeSubfunctor p n S).toFunctor) := by
  have := hS.to_subtype
  obtain ⟨X, _, _, hX, η, hη⟩ := exists_isProjectiveOver_cover_wittTypeSubfunctor.{u} p S
  have (μ : S) : AlgebraicGeometry.IsNoetherian (X μ) :=
    isNoetherian_of_finiteType (X μ ↘ Spec (.of (Fp.{u} p)))
  refine .of_surjective (κ := S × S) (fun k ↦ hasNoetherianCover_prod_perfectPoints_perfection
    (X k.1 ↘ Spec (.of (Fp.{u} p))) (hX k.1) (hX k.2))
    (fun k ↦ FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ η k.1)
      (FunctorToTypes.prod.snd ≫ η k.2)) fun K hK Λ ↦ ?_
  obtain ⟨μ, x, hx⟩ := hη K hK Λ.1
  obtain ⟨ν, y, hy⟩ := hη K hK Λ.2
  exact ⟨(μ, ν), (x, y), Prod.ext hx hy⟩

/-- If `Gr_S` has a noetherian cover, then `S` is finite: the finitely many lattices of the cover
lie in a finite union of Schubert bounds, and only finitely many types are majorized by a given
type. -/
private theorem finite_of_hasNoetherianCover
    (h : HasNoetherianCover (wittTypeSubfunctor.{u} p n S).toFunctor) : S.Finite := by
  obtain ⟨N, A, x, -, hx⟩ := hasNoetherianCover_iff.mp h
  choose T hT hxT using fun k ↦
    exists_finite_mem_wittTypeSubfunctor (le_standard_of_mem_wittTypeSubfunctor (x k).property)
  refine ((Set.finite_iUnion hT).biUnion fun ν _ ↦ finite_setOf_majorizes ν).subset fun μ hμ ↦ ?_
  let K : PerfAlg.{u} p := ⟨.of (Fp.{u} p),
    isPerfectFpAlgebra_iff.mpr ⟨inferInstance, CharP.cast_eq_zero _ p⟩⟩
  have hK : IsField K.obj := Field.toIsField (Fp.{u} p)
  have := hK.nontrivial
  -- The lattice `diag (p ^ μ)` over `𝔽_p` is a point of `Gr_S`, so it comes from the cover.
  obtain ⟨D, hD⟩ : ∃ D : WittLattice n K, HasExactType μ D := by
    let R := WittVector p K.obj
    have hp : IsUnit (algebraMap R (Localization.Away (p : R)) p) :=
      IsLocalization.Away.algebraMap_isUnit _
    exact ⟨diagonal (fun i ↦ (μ i : ℤ)) hp, hasExactType_iff.mpr
      ⟨diagonal_natCast_le_standard μ hp, ⟨relQuotientDiagonalEquiv μ hp ≪≫ₗ
        .piCongrRight fun j ↦ Submodule.quotEquivOfEq _ _ (Ideal.span_singleton_pow _ _).symm⟩⟩⟩
  obtain ⟨k, f, hf⟩ := hx K hK ⟨D, hD.mem_wittTypeSubfunctor_iff.mpr ⟨μ, hμ, .refl μ⟩⟩
  have hf' : (perfectWittLatticeFunctor p n).map f (x k).val = D := congrArg Subtype.val hf
  have hD' : D ∈ (wittTypeSubfunctor p n (T k)).obj K :=
    hf' ▸ (wittTypeSubfunctor p n (T k)).map f (hxT k)
  obtain ⟨ν, hν, h⟩ := hD.mem_wittTypeSubfunctor_iff.mp hD'
  exact Set.mem_biUnion (Set.mem_iUnion_of_mem k hν) h

/-- **If `Gr_S` has an ample model, then `S` is finite**: a projective scheme is noetherian, and the
union of infinitely many Schubert bounds is not. -/
theorem HasAmpleModel.finite (hmod : HasAmpleModel.{u} p n S) : S.Finite := by
  obtain ⟨X, _, _, hX, e, -⟩ := hasAmpleModel_iff.mp hmod
  have : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of (Fp.{u} p)))
  have hY := (hasNoetherianCover_prod_perfectPoints_perfection (X ↘ Spec (.of (Fp.{u} p)))
    hX hX).of_prod_self
  exact finite_of_hasNoetherianCover <| .of_surjective (κ := Unit) (fun _ ↦ hY) (fun _ ↦ e.inv)
    fun K _ Λ ↦ ⟨(), e.hom.app K Λ, e.hom_inv_id_app_apply K Λ⟩

/-- **Finitely many sections of one power of the determinant line generate it and separate points.**
Suppose that `Gr_S` is the perfection of a projective scheme with ample determinant line, and that
every antitone type majorized by `μ` is majorized by a member of `S` or majorizes `μ`. There are
`m > 0` and finitely many sections `s i` of the `m`-th power of the determinant line over
`Gr_{S ∪ {μ}}` such that, over every perfect field, at each point some `s i` does not vanish, and
two points at which the values of the `s i` are proportional are equal. -/
theorem exists_finite_family_separating (hmod : HasAmpleModel.{u} p n S) {μ : Fin n → ℕ}
    (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨ Majorizes μ ν) :
    ∃ m > 0, ∃ (N : ℕ) (s : Fin N → (schubertDetPow.{u} p n (insert μ S) m).sections),
      ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj),
        (∀ Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K,
          ∃ i, PointModule.eval (s i) Λ ≠ 0) ∧
        ∀ Λ Λ' : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K,
          (∀ i j, (PointModule.eval (s i) Λ ⊗ₜ[K.obj] PointModule.eval (s j) Λ' :
            _ ⊗[K.obj] (schubertDetPow p n (insert μ S) m).value Λ') =
              PointModule.eval (s j) Λ ⊗ₜ[K.obj] PointModule.eval (s i) Λ') → Λ = Λ' := by
  have hV (m : ℕ) := (isVectorBundle_wittDetLine.{u} (p := p) (n := n)).tensorPow m |>.pullback
    (wittTypeι p n (insert μ S))
  have (m : ℕ) (A : PerfAlg.{u} p) (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A) :=
    (hV m).projective Λ
  refine PointModule.exists_finite_family_separating
    (hasNoetherianCover_prod_wittTypeSubfunctor (hmod.finite.insert μ))
    (fun m ↦ (hV m).isCartesian) (fun m k ↦ ⟨PointModule.pullbackTensorPowMulIso _ _ m k⟩)
    (fun K hK Λ ↦ ?_) fun K hK Λ Λ' h ↦ ?_
  · have := hK.nontrivial
    exact exists_section_ne_zero hmod hμ Λ
  · by_contra hne
    obtain ⟨m, hm, s, t, hst⟩ := exists_sections_separating hmod hμ hK hne
    exact hst (h m hm s t)

end TauCeti.AffineGrassmannian
