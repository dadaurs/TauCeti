/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Sections.Model

import Mathlib.Algebra.Field.ULift
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.FieldPoints
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Cover
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Sections.Finite
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.VDescent
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.ProjectiveSpace
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Representability

/-!
# Adding a type to a union of Schubert varieties with an ample model

For a set `S` of types let `Gr_S` be the union of the Witt vector Schubert varieties `Gr_{≤μ}` for
`μ ∈ S`. Theorem 8.3 of Bhatt and Scholze says that, for finite `S`, the functor `Gr_S` is the
perfection of a projective scheme over `𝔽_p` on which the determinant line is ample
(`TauCeti.AffineGrassmannian.HasAmpleModel`). This file has the step of an induction on the types:
if this holds for a set `S`, then it holds for `S ∪ {μ}`, for every type `μ` such that all types
below `μ`, except `μ` itself, are below a member of `S`
(`TauCeti.AffineGrassmannian.HasAmpleModel.insert`).

Under this hypothesis finitely many sections of a power of the determinant line over `Gr_{S ∪ {μ}}`
generate it and separate the points over perfect fields. For every set `T` of types, the existence
of such sections over `Gr_T` implies the theorem for `T`
(`TauCeti.AffineGrassmannian.hasAmpleModel_of_separating`). They define a map from `Gr_T` to the
functor of points of a projective space, which is injective because perfect fields detect the
equality of lattices over perfect rings. In particular `Gr_T` has finitely many points over `𝔽_p`,
so `T` is finite. Lattices descend along v-covers, and the Demazure resolutions cover `Gr_T`. So
`Gr_T` is the perfection of a closed subscheme of the projective space, by the criterion
`TauCeti.PointModule.IsVectorBundle.exists_isProjectiveOver_iso_perfectPoints`.

## Main results

* `TauCeti.AffineGrassmannian.hasAmpleModel_of_separating`: `Gr_T` has an ample model if finitely
  many sections of a power of the determinant line generate it and separate points.
* `TauCeti.AffineGrassmannian.HasAmpleModel.insert`: the induction step.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 8.3 and its proof.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TensorProduct

universe u

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S T : Set (Fin n → ℕ)}

omit [Fact p.Prime] in
/-- If finitely many sections of a line bundle on `F` separate the points over a finite field `K`,
then `F` has finitely many points over `K`: the values of the sections at a point are given by
finitely many elements of `K`. -/
private theorem finite_obj_of_separating {F : PerfAlg.{u} p ⥤ Type u} {M : PointModule F}
    (hM : M.IsVectorBundle 1) {K : PerfAlg.{u} p} (hK : IsField K.obj) [Finite K.obj] {N : ℕ}
    (s : Fin N → M.sections)
    (hs : ∀ x y : F.obj K, (∀ i j, (PointModule.eval (s i) x ⊗ₜ[K.obj] PointModule.eval (s j) y :
      M.value x ⊗[K.obj] M.value y) =
        PointModule.eval (s j) x ⊗ₜ[K.obj] PointModule.eval (s i) y) → x = y) :
    Finite (F.obj K) := by
  choose e _ he using hM.exists_generator hK
  choose c hc using fun (x : F.obj K) i ↦ he x (PointModule.eval (s i) x)
  refine .of_injective c fun x y h ↦ hs x y fun i j ↦ ?_
  rw [hc, hc, hc, hc, h, smul_tmul_smul, smul_tmul_smul, mul_comm]

/-- If `Gr_T` has finitely many points over some nonzero ring, then `T` is finite: the lattices
`diag (p ^ μ)` for `μ ∈ T` are distinct points. -/
private theorem finite_of_finite_obj {K : PerfAlg.{u} p} [Nontrivial K.obj]
    [Finite ((wittTypeSubfunctor p n T).toFunctor.obj K)] : T.Finite := by
  have hp : ¬ IsUnit (p : WittVector p K.obj) := fun h ↦ by
    simpa [K.natCast_eq_zero] using h.map (WittVector.constantCoeff (p := p) (R := K.obj))
  let D (μ : T) : (wittTypeSubfunctor p n T).toFunctor.obj K :=
    ⟨_, wittTypeSubfunctor_mono (Set.singleton_subset_iff.mpr μ.property) _
      (mem_wittTypeSubfunctor_singleton_iff.mpr
        (diagonal_mem_schubertWittLatticeSubfunctor μ.val _))⟩
  refine Set.finite_coe_iff.mp (.of_injective D fun μ ν h ↦ Subtype.ext (funext fun i ↦ ?_))
  have := (diagonal_inj (K := Localization.Away (p : WittVector p K.obj)) hp
    (IsLocalization.Away.algebraMap_isUnit _)).mp (congrArg Subtype.val h)
  exact Int.ofNat_inj.mp (congrFun this i)

/-- **Separating sections of a power of the determinant line give an ample model.** Let `T` be a
set of types, `m > 0`, and `s i` finitely many sections of the `m`-th power of the determinant line
over `Gr_T`. Suppose that, over every perfect field, at each point some `s i` does not vanish, and
two points at which the values of the `s i` are proportional are equal. Then `Gr_T` is the
perfection of a projective `𝔽_p`-scheme on which the determinant line is ample. For `T = ∅` the
empty family satisfies the hypothesis, as `Gr_∅` has no points over fields. -/
theorem hasAmpleModel_of_separating {m N : ℕ} (hm : 0 < m)
    (s : Fin N → (schubertDetPow.{u} p n T m).sections)
    (hs : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj),
      (∀ Λ : (wittTypeSubfunctor p n T).toFunctor.obj K, ∃ i, PointModule.eval (s i) Λ ≠ 0) ∧
      ∀ Λ Λ' : (wittTypeSubfunctor p n T).toFunctor.obj K,
        (∀ i j, (PointModule.eval (s i) Λ ⊗ₜ[K.obj] PointModule.eval (s j) Λ' :
          _ ⊗[K.obj] (schubertDetPow p n T m).value Λ') =
            PointModule.eval (s j) Λ ⊗ₜ[K.obj] PointModule.eval (s i) Λ') → Λ = Λ') :
    HasAmpleModel.{u} p n T := by
  have hD := (isVectorBundle_wittDetLine.{u} (p := p) (n := n)).pullback (wittTypeι p n T)
  have hDm := (isVectorBundle_wittDetLine.tensorPow_of_rank_one m).pullback (wittTypeι p n T)
  -- There are finitely many points over `𝔽_p`, so `T` is finite.
  let K₀ : PerfAlg.{u} p := ⟨.of (Fp.{u} p),
    isPerfectFpAlgebra_iff.mpr ⟨inferInstance, CharP.cast_eq_zero _ p⟩⟩
  have hK₀ : IsField K₀.obj := Field.toIsField (Fp.{u} p)
  have : Finite K₀.obj := inferInstanceAs (Finite (Fp.{u} p))
  have := finite_obj_of_separating hDm hK₀ s (hs K₀ hK₀).2
  have := hK₀.nontrivial
  have := (finite_of_finite_obj (T := T) (K := K₀)).to_subtype
  -- The sections define a map to projective space. It is injective, since it is at perfect fields.
  obtain ⟨Φ, hΦ, O, hO, ⟨θ⟩⟩ := hDm.exists_hom_perfectPoints_proj_isAmple
    (fun i : ULift.{u} (Fin N) ↦ s i.down) fun K hK Λ ↦
      ULift.up_surjective.exists.mpr ((hs K hK).1 Λ)
  have hinj (A) : Function.Injective (Φ.app A) := fun Λ Λ' h ↦
    Subtype.ext (eq_iff_forall_isField.mpr fun K hK f ↦ congrArg Subtype.val <|
      (hs K hK).2 ((wittTypeSubfunctor p n T).toFunctor.map f Λ)
        ((wittTypeSubfunctor p n T).toFunctor.map f Λ') fun i j ↦
          (hΦ K _ _).mp (by rw [Φ.naturality_apply, Φ.naturality_apply, h]) ⟨i⟩ ⟨j⟩)
  -- The resolutions cover `Gr_T`.
  obtain ⟨X, _, _, hX, η, hη⟩ := exists_isProjectiveOver_cover_wittTypeSubfunctor.{u} p T
  exact hasAmpleModel_iff.mpr <| hD.exists_isProjectiveOver_iso_perfectPoints hm hO
    (θ ≪≫ PointModule.pullbackTensorPowIso _ _ m) hinj
    (fun κ _ A B f hf Λ h ↦ (existsUnique_wittTypeSubfunctor_map_eq_of_isVCover f hf Λ h).exists)
    (fun ν ↦ (X ν).fromPerfection p (hX ν) ≫ X ν ↘ Spec (.of (Fp.{u} p))) hη

/-- **The induction step in the projectivity theorem.** Suppose that `Gr_S` is the perfection of a
projective `𝔽_p`-scheme with ample determinant line, and that every antitone type majorized by `μ`
is majorized by a member of `S` or majorizes `μ`. Then the same holds for `Gr_{S ∪ {μ}}`. -/
theorem HasAmpleModel.insert (hmod : HasAmpleModel.{u} p n S) {μ : Fin n → ℕ}
    (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨ Majorizes μ ν) :
    HasAmpleModel.{u} p n (insert μ S) := by
  obtain ⟨m, hm, N, s, hs⟩ := exists_finite_family_separating hmod hμ
  exact hasAmpleModel_of_separating hm s hs

end TauCeti.AffineGrassmannian
