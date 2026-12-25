/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import P7cStubs
public import TauCeti.RingTheory.Perfect.PointModule.NoetherianCover

import TauCeti.AlgebraicGeometry.Frobenius.Perfect.NoetherianCover
import TauCeti.RingTheory.Perfect.PointModule.Separation

/-!
# Finitely many sections of one power of the determinant line separate lattices

Let `S` be a finite set of types, let `μ` be a further type, and suppose that the union `Gr_S` of
Witt vector Schubert varieties is the perfection of a projective scheme on which the determinant
line is ample. The sections of the powers of the determinant line over `Gr_{S ∪ {μ}}` generate them
at all points over perfect fields and separate these points, in degrees that depend on the points.
This file proves that finitely many sections of one power suffice
(`TauCeti.AffineGrassmannian.exists_finite_family_separating`). So they define an injection of
`Gr_{S ∪ {μ}}` into a projective space.

The argument uses the noetherian property. It applies because the points of `Gr_S`, for any finite
`S`, over perfect fields are the last lattices of Demazure chains with type in `S`, and the Demazure
resolutions are perfections of projective schemes over `𝔽_p`. So the pairs of points of `Gr_S` have
a noetherian cover (`TauCeti.AffineGrassmannian.hasNoetherianCover_prod_wittTypeSubfunctor`), before
it is known that `Gr_S` is a scheme.

## Main declarations

* `TauCeti.AffineGrassmannian.hasNoetherianCover_prod_wittTypeSubfunctor`: the pairs of points of
  `Gr_S` have a noetherian cover.
* `TauCeti.AffineGrassmannian.exists_finite_family_separating`: finitely many sections of one power
  of the determinant line generate it and separate the points of `Gr_{S ∪ {μ}}`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 8.3 and its proof.
-/

public section

open AlgebraicGeometry CategoryTheory TensorProduct

universe u

namespace TauCeti.AffineGrassmannian

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Set (Fin n → ℕ)}

/-- **The pairs of points of a finite union of Schubert bounds have a noetherian cover**, by the
products of the Demazure resolutions of its members. -/
theorem hasNoetherianCover_prod_wittTypeSubfunctor (hS : S.Finite) :
    HasNoetherianCover (FunctorToTypes.prod (wittTypeSubfunctor.{u} p n S).toFunctor
      (wittTypeSubfunctor p n S).toFunctor) := by
  have := hS.to_subtype
  choose X _ _ hX e _ using exists_projective_model_demazureResolution.{u} (n := n) p
  let η (μ : S) : perfectPoints p ((X μ).perfection p (hX μ)) ⟶
      (wittTypeSubfunctor.{u} p n S).toFunctor :=
    (e μ).inv ≫ Subfunctor.lift (demazureResolutionEnd μ.val) (by
      rintro A _ ⟨c, rfl⟩
      exact wittTypeSubfunctor_mono (Set.singleton_subset_iff.mpr μ.property) A
        (demazureResolutionEnd_mem c))
  have hη {K : PerfAlg.{u} p} (hK : IsField K.obj)
      (Λ : (wittTypeSubfunctor.{u} p n S).toFunctor.obj K) :
      ∃ (μ : S) (x : (perfectPoints p ((X μ).perfection p (hX μ))).obj K), (η μ).app K x = Λ := by
    obtain ⟨μ, hμ, c, hc⟩ := (mem_wittTypeSubfunctor_iff_exists_demazureResolutionEnd_eq hK).mp
      Λ.property
    have hec : (e μ).inv.app K ((e μ).hom.app K c) = c := by simp
    exact ⟨⟨μ, hμ⟩, (e μ).hom.app K c, Subtype.ext
      ((congrArg ((demazureResolutionEnd μ).app K) hec).trans hc)⟩
  refine .of_surjective (κ := S × S) (fun k ↦ hasNoetherianCover_prod_perfectPoints_perfection
    (X k.1 ↘ Spec (.of (Fp.{u} p))) (X k.2 ↘ Spec (.of (Fp.{u} p))) (hX k.1) (hX k.2))
    (fun k ↦ FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ η k.1)
      (FunctorToTypes.prod.snd ≫ η k.2)) fun K hK Λ ↦ ?_
  obtain ⟨μ, x, hx⟩ := hη hK Λ.1
  obtain ⟨ν, y, hy⟩ := hη hK Λ.2
  exact ⟨(μ, ν), (x, y), Prod.ext hx hy⟩

/-- **Finitely many sections of one power of the determinant line generate it and separate points.**
Let `S` be a finite set of types such that `Gr_S` has an ample model, and `μ` a type which is not
below a member of `S`, while all smaller types are. There are `m > 0` and finitely many sections `s
i` of the `m`-th power of the determinant line over `Gr_{S ∪ {μ}}` such that, over every perfect
field, at each point some `s i` does not vanish, and two points at which the values of the `s i` are
proportional are equal. -/
theorem exists_finite_family_separating (hS : S.Finite) (hmod : HasAmpleModel.{u} p n S)
    {μ : Fin n → ℕ} (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨ Majorizes μ ν)
    (hμS : ∀ ν ∈ S, ¬ Majorizes μ ν) :
    ∃ m > 0, ∃ (N : ℕ) (s : Fin N → (schubertDetPow.{u} p n (insert μ S) m).sections),
      ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj),
        (∀ Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K,
          ∃ i, PointModule.eval (s i) Λ ≠ 0) ∧
        ∀ Λ Λ' : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K,
          (∀ i j, (PointModule.eval (s i) Λ ⊗ₜ[K.obj] PointModule.eval (s j) Λ' :
            _ ⊗[K.obj] (schubertDetPow p n (insert μ S) m).value Λ') =
              PointModule.eval (s j) Λ ⊗ₜ[K.obj] PointModule.eval (s i) Λ') → Λ = Λ' := by
  refine PointModule.exists_finite_family_separating
    (hasNoetherianCover_prod_wittTypeSubfunctor (hS.insert μ))
    (fun m ↦ (isVectorBundle_wittDetLine.tensorPow m).pullback (wittTypeι p n (insert μ S)))
    (fun m k ↦ ⟨(PointModule.pullbackTensorPowIso _ _ k).symm ≪≫
      (PointModule.pullback _).mapIso (tensorPowMulIso (wittDetLine p n) m k)⟩)
    (fun K hK Λ ↦ exists_section_ne_zero hS hmod hμ hμS hK Λ) fun K hK Λ Λ' h ↦ ?_
  by_contra hne
  obtain ⟨m, hm, s, t, -, hst⟩ := exists_sections_separating hS hmod hμ hμS hK Λ Λ' hne
  exact hst (h m hm s t)

end TauCeti.AffineGrassmannian
