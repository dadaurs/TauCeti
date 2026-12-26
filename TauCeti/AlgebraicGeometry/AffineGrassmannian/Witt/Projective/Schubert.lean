/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Algebra.Module.ProjectiveLattice.Demazure.DeterminantLine
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Perfect
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.RingTheory.WittVector.PerfAlg
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Projective.Basic
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Comparison
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Projective
import TauCeti.RingTheory.Perfect.PointModule.HomGluing
import TauCeti.RingTheory.Perfect.PointModule.Transport

/-!
# The ample line bundle on a Witt vector Schubert variety, on the Demazure resolution

Let `p` be a prime and `μ : Fin n → ℕ`. This file states the theorem of Bhatt and Scholze that the
Witt vector Schubert variety `Gr_{≤μ}` is the perfection of a projective scheme over `𝔽_p` in terms
of the functors `TauCeti.AffineGrassmannian.schubertWittLatticeSubfunctor` and
`TauCeti.AffineGrassmannian.wittDemazureResolution` alone, with an explicit description of the ample
line bundle `L`. The Demazure resolution `ψ : D_μ → Gr_{≤μ}` parametrizes the lattices `Λ ⊆ W(A)ⁿ`
with a Demazure filtration of `W(A)ⁿ ⧸ Λ`. The fibre of `ψ^* L` at such a point is the tensor
product of the determinants of the graded pieces of the filtration, compatibly with all maps of
perfect rings (`TauCeti.AffineGrassmannian.exists_isProjectiveOver_schubertWittLatticeSubfunctor`).

The proof combines two results.

* `TauCeti.AffineGrassmannian.exists_isProjectiveOver_perfection_iso_schubert`: the determinant line
  `TauCeti.AffineGrassmannian.wittDetLine` on `Gr_{≤μ}`, which is defined by descent for the
  v-topology, corresponds to an ample line bundle.
* `TauCeti.AffineGrassmannian.wittDetLineEquiv`: the value of the determinant line at `Λ` is the
  determinant line of every Demazure filtration of `W(A)ⁿ ⧸ Λ`.

## Comparison with the paper

* Definition 8.1 defines `Gr_{≤μ}` on perfect schemes. Here all functors are restricted to perfect
  rings `A` with `p = 0`, that is, to affine perfect schemes over `𝔽_p`. Correspondingly
  `TauCeti.perfectPoints p Y` is the functor `A ↦ Hom(Spec A, Y)`. The parts of `μ` may be in any
  order, as the condition on the type only involves the sums of the largest parts.
* Theorem 8.3 says that `Gr_{≤μ}` is representable by a perfect scheme with a natural ample line
  bundle `L`, and in particular is the perfection of a projective scheme. The projective scheme `X`
  is not unique, but its perfection is, since it represents `Gr_{≤μ}`.
* Theorem 8.8 gives an isomorphism of `ψ^* L` with `⨂ i, det (E i ⧸ E (i + 1))`, where
  `W(A)ⁿ = E 0 ⊇ E 1 ⊇ ⋯` is the universal chain. This is the isomorphism `φ` below. It determines
  `L` up to unique isomorphism, because `ψ^*` is fully faithful on line bundles (Proposition 6.1 and
  Remark 8.5). This is `TauCeti.AffineGrassmannian.existsUnique_iso_of_isDemazureDetLineEquiv`.
  That the bundles `L` for different `μ` are compatible is visible in the first of the two results
  above, where they are all restrictions of one line bundle.
* Proposition 8.6 says that `D_μ` is the perfection of a smooth projective scheme over `𝔽_p`. This
  is `TauCeti.AffineGrassmannian.exists_isProjectiveOver_wittDemazureResolution`.

## Main definitions

* `TauCeti.AffineGrassmannian.WittDemazureLattice μ A`: the points of `D_μ` over a perfect ring `A`.

## Main results

* `TauCeti.AffineGrassmannian.exists_isProjectiveOver_schubertWittLatticeSubfunctor`: the
  projectivity of `Gr_{≤μ}`, with the description of the ample line bundle.
* `TauCeti.AffineGrassmannian.exists_isProjectiveOver_wittDemazureResolution`: the Demazure
  resolution is the perfection of a smooth projective scheme.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Proposition 6.1, Definition 8.1, Theorem 8.3, Remark 8.5, Proposition 8.6 and
  Theorem 8.8.
-/

open AlgebraicGeometry CategoryTheory TensorProduct TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {μ : Fin n → ℕ} {A B : PerfAlg.{u} p}

local notation "𝕎" => WittVector p

public section

/-- The points of the Demazure resolution `D_μ` over a perfect ring `A` with `p = 0`: the lattices
`Λ ⊆ W(A)ⁿ` with a Demazure filtration of type `μ` of `W(A)ⁿ ⧸ Λ`. These are the values of
`TauCeti.AffineGrassmannian.wittDemazureResolution` at perfect rings, in a form in which instance
search sees that the coefficients are the Witt vectors of `A`. -/
abbrev WittDemazureLattice (μ : Fin n → ℕ) (A : PerfAlg.{u} p) : Type u :=
  DemazureSublattice (Ideal.span {(p : 𝕎 A.obj)}) μ
    (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n))

end

/-! ### The determinant line on the Demazure resolution -/

section DetLine

/-- The base change of a point of `D_μ` along a map of perfect rings. -/
private noncomputable abbrev baseChange (f : A ⟶ B) (x : WittDemazureLattice μ A) :
    WittDemazureLattice μ B :=
  x.awayNatCastBaseChange (WittVector.map f.hom.hom) (awayNatCastBaseChange_standard _)

/-- The lattice underlying a point of `D_μ`, as an effective lattice. -/
private noncomputable abbrev effective (x : WittDemazureLattice μ A) :
    (effectiveWittLatticeSubfunctor p n).toFunctor.obj A :=
  ⟨x.lattice, mem_effectiveWittLatticeSubfunctor.mpr x.lattice_le⟩

private theorem map_effective (f : A ⟶ B) (x : WittDemazureLattice μ A) :
    (effectiveWittLatticeSubfunctor p n).toFunctor.map f (effective x) =
      effective (baseChange f x) :=
  Subtype.ext <| (perfectWittLatticeFunctor_map_apply f x.lattice).trans
    (x.lattice_awayNatCastBaseChange _ _).symm

/-- The image in `Gr_{≤μ}` of a point of `D_μ`. -/
private noncomputable abbrev toSchubert (x : WittDemazureLattice μ A) :
    (perfectSchubertFunctor p n μ).obj A :=
  (wittDemazureResolutionToSchubert p n μ).app _ x

private theorem map_toSchubert (f : A ⟶ B) (x : WittDemazureLattice μ A) :
    (perfectSchubertFunctor p n μ).map f (toSchubert x) = toSchubert (baseChange f x) :=
  ((wittDemazureResolutionToSchubert p n μ).naturality_apply
    ((ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra).map f) x).symm

/-- The image of a point of `D_μ` in the effective lattices, by way of `Gr_{≤μ}`, is the underlying
lattice. The equality is stated for a transition map, along the identity of `A`. -/
private theorem map_id_perfectSchubertι_app (x : WittDemazureLattice μ A) :
    (effectiveWittLatticeSubfunctor p n).toFunctor.map (𝟙 A)
      ((perfectSchubertι p μ).app A (toSchubert x)) = effective x :=
  (Functor.map_id_apply _ _ _).trans <| Subtype.ext <| (coe_perfectSchubertι_app μ _).trans
    (coe_wittDemazureResolutionToSchubert_app_apply _)

/-- The base change isomorphism of the quotients `W(A)ⁿ ⧸ Λ` for points of `D_μ` is given by the
coordinatewise map. -/
private theorem isRelQuotientBaseChange_quotientAwayNatCastBaseChangeEquiv (f : A ⟶ B)
    (x : WittDemazureLattice μ A) :
    letI := (WittVector.map (p := p) f.hom.hom).toAlgebra
    IsRelQuotientBaseChange (WittVector.map f.hom.hom)
      (x.quotientAwayNatCastBaseChangeEquiv (x' := baseChange f x) (WittVector.map f.hom.hom)
        (awayNatCastBaseChange_standard _) rfl) :=
  letI := (WittVector.map (p := p) f.hom.hom).toAlgebra
  isRelQuotientBaseChange_iff.mpr fun v _ hw ↦
    (x.quotientAwayNatCastBaseChangeEquiv_tmul_mk _ _ rfl 1 v).trans
      (congrArg _ (Subtype.ext ((one_smul _ _).trans hw.symm)))

variable {G : PerfAlg.{u} p ⥤ Type u} {e : perfectSchubertFunctor p n μ ⟶ G} {M : PointModule G}
  (θ : (PointModule.pullback e).obj M ≅
    (PointModule.pullback (perfectSchubertι p μ)).obj (wittDetLine p n))

/-- If the pullback of `M` to `Gr_{≤μ}` is the determinant line, then the value of `M` at the image
of a point of `D_μ` is the value of the determinant line at the underlying lattice. -/
private noncomputable def valueEquiv (x : WittDemazureLattice μ A) :
    M.value (e.app A (toSchubert x)) ≃ₗ[A.obj] (wittDetLine p n).value (effective x) :=
  let e₁ : M.value (e.app A (toSchubert x)) ≃ₗ[A.obj]
      (wittDetLine p n).value ((perfectSchubertι p μ).app A (toSchubert x)) :=
    .ofBijective (PointModule.appAt θ.hom (toSchubert x)).hom
      (PointModule.bijective_appAt_hom θ (toSchubert x))
  e₁.trans ((wittDetLine p n).restrictIdEquiv (map_id_perfectSchubertι_app x))

private theorem valueEquiv_apply (x : WittDemazureLattice μ A)
    (s : M.value (e.app A (toSchubert x))) :
    valueEquiv θ x s = (wittDetLine p n).restrict (𝟙 A) (map_id_perfectSchubertι_app x)
      (PointModule.appAt θ.hom (toSchubert x) s) :=
  (wittDetLine p n).restrictIdEquiv_apply (map_id_perfectSchubertι_app x) _

private theorem valueEquiv_restrict (f : A ⟶ B) (x : WittDemazureLattice μ A) (h)
    (s : M.value (e.app A (toSchubert x))) :
    valueEquiv θ (baseChange f x) (M.restrict f h s) =
      (wittDetLine p n).restrict f (map_effective f x) (valueEquiv θ x s) := by
  have hx := map_toSchubert f x
  -- The isomorphism `θ` commutes with the transition maps, which are those of `M` and of the
  -- determinant line at the image points.
  have hθ := ((congrArg (PointModule.appAt θ.hom (toSchubert (baseChange f x)))
    (PointModule.restrict_pullback e M f hx s)).symm.trans
      (PointModule.appAt_restrict θ.hom f hx s)).trans
        (PointModule.restrict_pullback (perfectSchubertι p μ) (wittDetLine p n) f hx _)
  refine ((valueEquiv_apply θ (baseChange f x) _).trans (congrArg _ hθ)).trans
    (Eq.trans ?_ (congrArg _ (valueEquiv_apply θ x s).symm))
  exact (wittDetLine p n).restrict_restrict_eq_of_comp_eq
    ((Category.comp_id f).trans (Category.id_comp f).symm) _ _ _ _ _

/-- If the pullback of `M` to `Gr_{≤μ}` is the determinant line, then the value of `M` at the image
of a point `x` of `D_μ` is the determinant line of the filtration given by `x`. -/
private noncomputable def detLineEquiv (x : WittDemazureLattice μ A) :
    M.value (e.app A (toSchubert x)) ≃ₛₗ[A.toQuotientSpan] x.filtration.detLine :=
  (valueEquiv θ x).trans (wittDetLineEquiv (effective x) x.filtration)

/-- The identifications of `TauCeti.AffineGrassmannian.detLineEquiv` commute with base change. -/
private theorem detLineEquiv_restrict (f : A ⟶ B) (x : WittDemazureLattice μ A) (h)
    (s : M.value (e.app A (toSchubert x))) :
    letI := (Ideal.quotientMap (Ideal.span {(p : 𝕎 B.obj)}) (WittVector.map f.hom.hom)
      Ideal.span_natCast_le_comap).toAlgebra
    detLineEquiv θ (baseChange f x) (M.restrict f h s) =
      x.detLineAwayNatCastBaseChangeEquiv (WittVector.map f.hom.hom)
        (awayNatCastBaseChange_standard _) rfl (1 ⊗ₜ detLineEquiv θ x s) := by
  let : Algebra (𝕎 A.obj) (𝕎 B.obj) := (WittVector.map f.hom.hom).toAlgebra
  let := (Ideal.quotientMap (Ideal.span {(p : 𝕎 B.obj)}) (WittVector.map f.hom.hom)
    Ideal.span_natCast_le_comap).toAlgebra
  -- By definition of the algebra structures, the structure maps are `W(f)` and
  -- `quotientMap _ W(f) _`.
  have : IsScalarTower (𝕎 A.obj) (𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)})
      (𝕎 B.obj ⧸ Ideal.span {(p : 𝕎 B.obj)}) :=
    .of_algebraMap_eq' (Ideal.quotientMap_comp_mk Ideal.span_natCast_le_comap).symm
  refine (congrArg (wittDetLineEquiv (effective (baseChange f x)) (baseChange f x).filtration)
    (valueEquiv_restrict θ f x h s)).trans ?_
  refine (wittDetLineEquiv_restrict f (map_effective f x) rfl
    (isRelQuotientBaseChange_quotientAwayNatCastBaseChangeEquiv f x) x.filtration
    (baseChange f x).filtration
    (fun i _ ↦ x.map_quotientAwayNatCastBaseChangeEquiv_baseChange_N _ _ rfl i)
    (valueEquiv θ x s)).trans ?_
  exact (x.detLineAwayNatCastBaseChangeEquiv_apply _ _ rfl _).symm

end DetLine

/-! ### Projectivity -/

public section

/-- **The Witt vector Schubert varieties are perfections of projective schemes** (Theorems 8.3 and
8.8 of Bhatt and Scholze). For every `μ : Fin n → ℕ`, the bounded piece `Gr_{≤μ}` of the functor of
Witt vector lattices, on perfect rings with `p = 0`, is represented by the perfection of a
projective scheme `X` over `𝔽_p`, by an isomorphism `e`. There is an ample line bundle `L` on the
perfection of `X` whose pullback to the Demazure resolution is the determinant line: for a perfect
ring `A` with `p = 0` and a lattice `Λ ⊆ W(A)ⁿ` with a Demazure filtration of `W(A)ⁿ ⧸ Λ`, the
module `Γ(Spec A, e(Λ)^* L)` is isomorphic to the tensor product of the determinants of the graded
pieces, over `A ≃ W(A) ⧸ p`. These isomorphisms `φ` commute with base change along every map
`f : A ⟶ B` of perfect rings, where the hypothesis `h` always holds, by the naturality of
`TauCeti.AffineGrassmannian.wittDemazureResolutionToSchubert` and of `e`.

For the determinant line as a line bundle on `Gr_{≤μ}` itself see
`TauCeti.AffineGrassmannian.exists_isProjectiveOver_perfection_iso_schubert`. The pair `(L, φ)` is
unique up to unique isomorphism, by
`TauCeti.AffineGrassmannian.existsUnique_iso_of_isDemazureDetLineEquiv`. -/
theorem exists_isProjectiveOver_schubertWittLatticeSubfunctor (p : ℕ) [Fact p.Prime] {n : ℕ}
    (μ : Fin n → ℕ) :
    ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of (Fp.{u} p)))) (_ : X.IsProjectiveOver (Fp.{u} p))
      (hX : (p : Γ(X, ⊤)) = 0)
      (e : ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra ⋙
        (schubertWittLatticeSubfunctor p n μ).toFunctor ≅ perfectPoints p (X.perfection p hX))
      (L : InvertibleSheaf (X.perfection p hX)),
      (LineBundleClass.mk L).IsAmple ∧
      ∃ φ : ∀ (A : PerfAlg.{u} p) (x : WittDemazureLattice μ A),
          ((pointModuleFunctor p _).obj L.obj).value
              (e.hom.app A ((wittDemazureResolutionToSchubert p n μ).app _ x))
            ≃ₛₗ[A.toQuotientSpan] x.filtration.detLine,
        ∀ {A B : PerfAlg.{u} p} (f : A ⟶ B) (x : WittDemazureLattice μ A) h s,
          letI := (Ideal.quotientMap (Ideal.span {(p : WittVector p B.obj)})
            (WittVector.map f.hom.hom) Ideal.span_natCast_le_comap).toAlgebra
          φ B ((wittDemazureResolution p n μ).map
              ((ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra).map f) x)
              (((pointModuleFunctor p _).obj L.obj).restrict f h s) =
            x.detLineAwayNatCastBaseChangeEquiv (WittVector.map f.hom.hom)
              (awayNatCastBaseChange_standard _) rfl (1 ⊗ₜ φ A x s) := by
  obtain ⟨X, hO, hP, hX, e, L, hL, ⟨θ⟩⟩ := exists_isProjectiveOver_perfection_iso_schubert p μ
  exact ⟨X, hO, hP, hX, e, L, hL, fun _ ↦ detLineEquiv θ, detLineEquiv_restrict θ⟩

/-- **The Demazure resolution is the perfection of a smooth projective scheme** (Bhatt and Scholze,
Proposition 8.6). For every `μ : Fin n → ℕ`, the functor `D_μ` of the lattices `Λ ⊆ W(A)ⁿ` with a
Demazure filtration of type `μ` of `W(A)ⁿ ⧸ Λ`, on perfect rings `A` with `p = 0`, is represented by
the perfection of a smooth projective scheme over `𝔽_p`. -/
theorem exists_isProjectiveOver_wittDemazureResolution (p : ℕ) [Fact p.Prime] {n : ℕ}
    (μ : Fin n → ℕ) :
    ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of (Fp.{u} p)))) (_ : X.IsProjectiveOver (Fp.{u} p))
      (_ : Smooth (X ↘ Spec (.of (Fp.{u} p)))) (hX : (p : Γ(X, ⊤)) = 0),
      Nonempty (ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra ⋙
        wittDemazureResolution p n μ ≅ perfectPoints p (X.perfection p hX)) := by
  obtain ⟨X, hO, hP, hX, e, _, _, ⟨hs, -⟩, -⟩ := exists_isProjectiveOver_iso_demazureResolution p μ
  exact ⟨X, hO, hP, hs, hX, ⟨(demazureResolutionIso p n μ).symm ≪≫ e⟩⟩

end

end TauCeti.AffineGrassmannian
