/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import P8b.Stubs

import P8a.ProjectiveSpace
import P8b.Cover
import P8b.Representability

/-!
# Adding a type to a union of Schubert varieties with an ample model

For a set `S` of types let `Gr_S` be the union of the Witt vector Schubert varieties `Gr_{≤μ}` for
`μ ∈ S`. Theorem 8.3 of Bhatt and Scholze says that, for finite `S`, the functor `Gr_S` is the
perfection of a projective scheme over `𝔽_p` on which the determinant line is ample
(`TauCeti.AffineGrassmannian.HasAmpleModel`). This file has the step of an induction on the types:
if this holds for a finite set `S`, then it holds for `S ∪ {μ}`, for every type `μ` such that all
types below `μ`, except `μ` itself, are below a member of `S`
(`TauCeti.AffineGrassmannian.HasAmpleModel.insert`).

Under this hypothesis finitely many sections of a power of the determinant line over `Gr_{S ∪ {μ}}`
generate it and separate the points over perfect fields. They define a map from `Gr_{S ∪ {μ}}` to
the functor of points of a projective space, which is injective because perfect fields detect the
equality of lattices over perfect rings. Lattices descend along v-covers, and the Demazure
resolutions cover `Gr_{S ∪ {μ}}`. So `Gr_{S ∪ {μ}}` is the perfection of a closed subscheme of the
projective space, by the criterion
`TauCeti.PointModule.IsVectorBundle.exists_isProjectiveOver_iso_perfectPoints`.

## Main results

* `TauCeti.AffineGrassmannian.existsUnique_wittTypeSubfunctor_map_eq_of_isVCover`: descent of the
  points of `Gr_S` along finite v-covers.
* `TauCeti.AffineGrassmannian.HasAmpleModel.insert`: the induction step.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 8.3 and its proof.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AffineGrassmannian

attribute [local instance] MvPolynomial.gradedAlgebra

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Set (Fin n → ℕ)}

/-- **The union `Gr_S` of Schubert bounds satisfies descent for finite v-covers.** Let
`f k : A ⟶ B k` be a finite family of maps of perfect rings which is jointly a v-cover. A family of
points of `Gr_S` over the `B k` whose members agree over every perfect ring that receives two of
the `B k` over `A` comes from a unique point over `A`. -/
theorem existsUnique_wittTypeSubfunctor_map_eq_of_isVCover {κ : Type} [Finite κ]
    {A : PerfAlg.{u} p} {B : κ → PerfAlg.{u} p} (f : ∀ k, A ⟶ B k)
    (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover)
    (Λ : ∀ k, (wittTypeSubfunctor p n S).toFunctor.obj (B k))
    (h : ∀ k l (C : PerfAlg.{u} p) (g₁ : B k ⟶ C) (g₂ : B l ⟶ C), f k ≫ g₁ = f l ≫ g₂ →
      (wittTypeSubfunctor p n S).toFunctor.map g₁ (Λ k) =
        (wittTypeSubfunctor p n S).toFunctor.map g₂ (Λ l)) :
    ∃! Λ₀, ∀ k, (wittTypeSubfunctor p n S).toFunctor.map (f k) Λ₀ = Λ k := by
  obtain ⟨Λ₀, hΛ₀, huniq⟩ := existsUnique_perfectWittLatticeFunctor_map_eq_of_isVCover f hf
    (fun k ↦ (Λ k).val) fun k l C g₁ g₂ hg ↦ congrArg Subtype.val (h k l C g₁ g₂ hg)
  exact ⟨⟨Λ₀, mem_wittTypeSubfunctor_of_isVCover f hf fun k ↦ hΛ₀ k ▸ (Λ k).property⟩,
    fun k ↦ Subtype.ext (hΛ₀ k), fun Λ₁ hΛ₁ ↦
      Subtype.ext (huniq Λ₁.val fun k ↦ congrArg Subtype.val (hΛ₁ k))⟩

/-- Perfect fields detect the equality of points of `Gr_S`. -/
private theorem eq_of_forall_isField {A : PerfAlg.{u} p}
    {Λ Λ' : (wittTypeSubfunctor p n S).toFunctor.obj A}
    (h : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (φ : A ⟶ K),
      (wittTypeSubfunctor p n S).toFunctor.map φ Λ =
        (wittTypeSubfunctor p n S).toFunctor.map φ Λ') : Λ = Λ' := by
  have hK {K : Type u} [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K) :
      (show WittLattice n A from Λ.val).awayNatCastBaseChange (WittVector.map φ) =
        (show WittLattice n A from Λ'.val).awayNatCastBaseChange (WittVector.map φ) :=
    congrArg Subtype.val (h ⟨.of K, isPerfectFpAlgebra_iff.mpr ⟨‹_›, CharP.cast_eq_zero K p⟩⟩
      (Field.toIsField K) (ObjectProperty.homMk (CommRingCat.ofHom φ)))
  let A' := (ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra).obj A
  have : PerfectRing A'.obj p := A.perfectRing
  exact Subtype.ext (le_antisymm (α := WittLattice n A)
    ((le_iff_forall_perfectField (A := A')).mpr fun K _ _ _ φ ↦ (hK φ).le)
    ((le_iff_forall_perfectField (A := A')).mpr fun K _ _ _ φ ↦ (hK φ).ge))

/-- A map from `Gr_S` which is injective on the points over perfect fields is injective. -/
private theorem app_injective_of_forall_isField {G : PerfAlg.{u} p ⥤ Type u}
    {Φ : (wittTypeSubfunctor p n S).toFunctor ⟶ G}
    (h : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj), Function.Injective (Φ.app K))
    (A : PerfAlg.{u} p) : Function.Injective (Φ.app A) := fun Λ Λ' hΛ ↦
  eq_of_forall_isField fun K hK φ ↦ h K hK <| by
    rw [Φ.naturality_apply, Φ.naturality_apply, hΛ]

/-- **Adding a type to a union of Schubert varieties with an ample model.** Let `S` be a finite set
of types such that `Gr_S` is the perfection of a projective scheme over `𝔽_p` on which the
determinant line is ample. Let `μ` be a type which is not below a member of `S`, while every type
below `μ` is below a member of `S` or equivalent to `μ`. Then `Gr_{S ∪ {μ}}` is also the perfection
of a projective scheme on which the determinant line is ample. -/
theorem HasAmpleModel.insert (hS : S.Finite) (hmod : HasAmpleModel.{u} p n S) {μ : Fin n → ℕ}
    (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨ Majorizes μ ν)
    (hμS : ∀ ν ∈ S, ¬ Majorizes μ ν) : HasAmpleModel.{u} p n (insert μ S) := by
  obtain ⟨m, hm, N, s, hs⟩ := exists_finite_family_separating hS hmod hμ hμS
  let T := Insert.insert μ S
  have : Finite T := (hS.insert μ).to_subtype
  have hD := (isVectorBundle_wittDetLine.{u} (p := p) (n := n)).pullback (wittTypeι p n T)
  -- The sections define an injective map to projective space.
  have hDm := (isVectorBundle_wittDetLine.tensorPow_of_rank_one m).pullback (wittTypeι p n T)
  obtain ⟨Φ, hΦ, O, hO, ⟨θ⟩⟩ := hDm.exists_hom_perfectPoints_proj_isAmple
    (fun i : ULift.{u} (Fin N) ↦ s i.down) fun K hK Λ ↦
      ULift.up_surjective.exists.mpr ((hs K hK).1 Λ)
  have hinj := app_injective_of_forall_isField fun K hK Λ Λ' h ↦
    (hs K hK).2 Λ Λ' fun i j ↦ (hΦ K Λ Λ').mp h ⟨i⟩ ⟨j⟩
  -- The resolutions cover `Gr_T`.
  obtain ⟨X, _, _, hX, η, hη⟩ := exists_isProjectiveOver_cover_wittTypeSubfunctor.{u} p T
  exact hasAmpleModel_iff.mpr <| hD.exists_isProjectiveOver_iso_perfectPoints hm hO
    (θ ≪≫ PointModule.pullbackTensorPowIso _ _ m) hinj
    (fun κ _ A B f hf Λ h ↦ (existsUnique_wittTypeSubfunctor_map_eq_of_isVCover f hf Λ h).exists)
    (fun ν ↦ (X ν).fromPerfection p (hX ν) ≫ X ν ↘ Spec (.of (Fp.{u} p))) hη

end TauCeti.AffineGrassmannian
