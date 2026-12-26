/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.DeterminantLine.Chain
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Effective
public import TauCeti.RingTheory.WittVector.DeterminantLine.CanonicalEquiv
import TauCeti.AlgebraicGeometry.Descent.Perfection.PointModule
import TauCeti.RingTheory.Perfect.PointModule.HomGluing
import TauCeti.RingTheory.Perfect.PointModule.Sigma
import TauCeti.RingTheory.Perfect.PointModule.Transport

/-!
# The determinant line bundle on lattices contained in the standard lattice

Let `p` be a prime. For a perfect ring `A` with `p = 0` and a finite projective `W(A)`-lattice
`Λ ⊆ W(A)ⁿ`, the quotient `W(A)ⁿ ⧸ Λ` should have a determinant line `det (W(A)ⁿ ⧸ Λ)`, an
invertible `A`-module natural in `A`. If the quotient has a Demazure filtration, whose graded pieces
are finite projective over `W(A) ⧸ p ≃ A`, this is the tensor product of the determinants of the
graded pieces, and the canonical isomorphisms `TauCeti.WittVector.canonicalDetLineEquiv` compare the
lines given by two filtrations. In general there is a filtration only locally for the v-topology on
`A`.

This file constructs the determinant line as a line bundle on the functor of the lattices
`Λ ⊆ W(A)ⁿ` (`TauCeti.AffineGrassmannian.wittDetLine`), and shows that its value at `Λ` is the
determinant line of every Demazure filtration of `W(A)ⁿ ⧸ Λ`, compatibly with the canonical
isomorphisms and with base change. Its restrictions to the Schubert bounds are the line bundles
which Bhatt and Scholze prove to be ample.

A point of a Demazure resolution is a lattice `Λ` with a filtration of `W(A)ⁿ ⧸ Λ`, so the
determinant line of this filtration is a line bundle on the resolution
(`TauCeti.AffineGrassmannian.demazureDetPow`). The resolutions of all types `μ : Fin n → ℕ` together
cover the functor of lattices contained in `W(A)ⁿ` for the v-topology. The canonical isomorphisms
are a descent datum on the line on the disjoint union of the resolutions, and vector bundles satisfy
descent along such coverings (`TauCeti.IsVLocallySurjective.exists_pullback_iso`).

## Main definitions

* `TauCeti.AffineGrassmannian.wittDetLine p n`: the determinant line.
* `TauCeti.AffineGrassmannian.wittDetLineEquiv Λ F`: the identification of its value at `Λ` with the
  determinant line of a Demazure filtration `F` of `W(A)ⁿ ⧸ Λ`.

## Main results

* `TauCeti.AffineGrassmannian.isVectorBundle_wittDetLine`: the determinant line is a line bundle.
* `TauCeti.AffineGrassmannian.canonicalDetLineEquiv_wittDetLineEquiv`: the identifications for two
  filtrations differ by the canonical isomorphism.
* `TauCeti.AffineGrassmannian.wittDetLineEquiv_restrict`: the identifications commute with base
  change.
* `TauCeti.AffineGrassmannian.nonempty_pullback_wittDetLine_iso`: the pullback of the determinant
  line to a Demazure resolution is the product of the determinants of the graded pieces.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), 6.11 and 8.8.
-/

public section

open CategoryTheory Finset TensorProduct

universe u

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A B : PerfAlg.{u} p}

local notation "𝕎" => WittVector p

/-! ### The disjoint union of the Demazure resolutions -/

/-- The disjoint union of the Demazure resolutions of all types. -/
private noncomputable abbrev resolutions (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PerfAlg.{u} p ⥤ Type u :=
  PointModule.sigmaFunctor fun μ : Fin n → ℕ ↦ demazureResolution p n μ

/-- The last lattice of a chain, on the disjoint union of the Demazure resolutions. -/
private noncomputable def resolutionsToEffective (p : ℕ) [Fact p.Prime] (n : ℕ) :
    resolutions.{u} p n ⟶ (effectiveWittLatticeSubfunctor p n).toFunctor where
  app A := ↾fun y ↦ (demazureResolutionToEffective y.1).app A y.2
  naturality A B f := by
    ext y
    exact (demazureResolutionToEffective y.1).naturality_apply f y.2

/-- The determinant lines of the chains, on the disjoint union of the Demazure resolutions. -/
private noncomputable def resolutionsLine (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PointModule (resolutions.{u} p n) :=
  PointModule.sigma fun μ ↦ demazureDetPow p μ (fun _ ↦ 1) (univ.sup μ)

section Line

variable {Λ : WittLattice n A} {μ ν : Fin n → ℕ} (c : (demazureResolution p n μ).obj A)
  (c' : (demazureResolution p n ν).obj A)

/-- The value of the line at a chain `c` with last lattice `Λ` is the determinant line of the
filtration of `W(A)ⁿ ⧸ Λ` given by `c`. -/
private noncomputable def lineEquiv (h : c.val (univ.sup μ) = Λ) :
    (resolutionsLine p n).value (⟨μ, c⟩ : (resolutions p n).obj A) ≃ₛₗ[A.toQuotientSpan]
      (chainFiltration c h).detLine :=
  let e : (resolutionsLine p n).value (⟨μ, c⟩ : (resolutions p n).obj A) ≃ₗ[A.obj]
      (demazureDetPow p μ (fun _ ↦ 1) (univ.sup μ)).value c :=
    PointModule.sigmaValueEquiv (fun μ : Fin n → ℕ ↦ demazureDetPow p μ _ (univ.sup μ)) _
  e.trans (chainDetLineEquiv c h (univ.sup μ))

/-- The canonical isomorphism between the determinant lines of two filtrations of `W(A)ⁿ ⧸ Λ`. -/
private noncomputable abbrev canonical {κ κ' : Type*} [Fintype κ] [Fintype κ'] {μ : κ → ℕ}
    {ν : κ' → ℕ} (F : (Ideal.span {(p : 𝕎 A.obj)}).DemazureFiltration μ
      (RelQuotient (standard _ _ _) Λ))
    (G : (Ideal.span {(p : 𝕎 A.obj)}).DemazureFiltration ν (RelQuotient (standard _ _ _) Λ)) :
    F.detLine ≃ₗ[𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)}] G.detLine :=
  canonicalDetLineEquiv A.natCast_eq_zero rfl F G

/-- The comparison isomorphism of the values of the line at two chains `c` and `c'` with the same
last lattice, given by the canonical isomorphism of the determinant lines of their filtrations. -/
private noncomputable def comparison (h : c.val (univ.sup μ) = Λ) (h' : c'.val (univ.sup ν) = Λ) :
    (resolutionsLine p n).value (⟨μ, c⟩ : (resolutions p n).obj A) ≃ₗ[A.obj]
      (resolutionsLine p n).value (⟨ν, c'⟩ : (resolutions p n).obj A) :=
  ((lineEquiv c h).trans (canonical (chainFiltration c h) (chainFiltration c' h'))).trans
    (lineEquiv c' h').symm

private theorem lineEquiv_comparison (h : c.val (univ.sup μ) = Λ) (h' : c'.val (univ.sup ν) = Λ)
    (m : (resolutionsLine p n).value (⟨μ, c⟩ : (resolutions p n).obj A)) :
    lineEquiv c' h' (comparison c c' h h' m) =
      canonical (chainFiltration c h) (chainFiltration c' h') (lineEquiv c h m) :=
  (lineEquiv c' h').apply_symm_apply _

/-- The comparison isomorphisms do not depend on the name of the last lattice. -/
private theorem comparison_congr {Λ' : WittLattice n A} (h : c.val (univ.sup μ) = Λ)
    (h' : c'.val (univ.sup ν) = Λ) (e : Λ = Λ') :
    comparison c c' h h' = comparison c c' (h.trans e) (h'.trans e) := by
  subst e
  rfl

/-- The comparison isomorphism of a chain with itself is the identity. -/
private theorem comparison_self (h : c.val (univ.sup μ) = Λ)
    (m : (resolutionsLine p n).value (⟨μ, c⟩ : (resolutions p n).obj A)) :
    comparison c c h h m = m :=
  (lineEquiv c h).injective ((lineEquiv_comparison c c h h m).trans
    (canonicalDetLineEquiv_self _ _ _ _))

/-- The comparison isomorphisms satisfy the cocycle condition. -/
private theorem comparison_comparison {ξ : Fin n → ℕ} (c'' : (demazureResolution p n ξ).obj A)
    (h : c.val (univ.sup μ) = Λ) (h' : c'.val (univ.sup ν) = Λ) (h'' : c''.val (univ.sup ξ) = Λ)
    (m : (resolutionsLine p n).value (⟨μ, c⟩ : (resolutions p n).obj A)) :
    comparison c' c'' h' h'' (comparison c c' h h' m) = comparison c c'' h h'' m := by
  refine (lineEquiv c'' h'').injective ((lineEquiv_comparison c' c'' h' h'' _).trans ?_)
  refine (congrArg (canonical (chainFiltration c' h') (chainFiltration c'' h''))
    (lineEquiv_comparison c c' h h' m)).trans ?_
  exact (canonicalDetLineEquiv_canonicalDetLineEquiv _ _ _ _ _ _).trans
    (lineEquiv_comparison c c'' h h'' m).symm

end Line

section BaseChange

variable (f : A ⟶ B) {Λ : WittLattice n A} {Λ' : WittLattice n B} {μ : Fin n → ℕ}
  (c : (demazureResolution p n μ).obj A) (h : c.val (univ.sup μ) = Λ)
  (h' : ((demazureResolution p n μ).map f c).val (univ.sup μ) = Λ')
  [Algebra (WittVector p A.obj) (WittVector p B.obj)]
  {e : WittVector p B.obj ⊗[WittVector p A.obj] RelQuotient (standard _ _ _) Λ
    ≃ₗ[WittVector p B.obj] RelQuotient (standard _ _ _) Λ'}
  (he : IsRelQuotientBaseChange (WittVector.map f.hom.hom) e)
  (halg : algebraMap (WittVector p A.obj) (WittVector p B.obj) =
    WittVector.map f.hom.hom)
  [Algebra (WittVector p A.obj ⧸ Ideal.span {(p : WittVector p A.obj)})
    (WittVector p B.obj ⧸ Ideal.span {(p : WittVector p B.obj)})]
  [IsScalarTower (WittVector p A.obj)
    (WittVector p A.obj ⧸ Ideal.span {(p : WittVector p A.obj)})
    (WittVector p B.obj ⧸ Ideal.span {(p : WittVector p B.obj)})]

include halg in
/-- The transition maps of the line are the base changes of determinant lines. -/
private theorem lineEquiv_restrict
    (m : (resolutionsLine p n).value (⟨μ, c⟩ : (resolutions p n).obj A)) :
    lineEquiv ((demazureResolution p n μ).map f c) h' ((resolutionsLine p n).restrict f rfl m) =
      Ideal.Filtration.detLineBaseChangeEquiv e
        (fun i _ ↦ map_baseChange_chainFiltration_N f rfl h h' he i)
        (fun i _ ↦ (chainFiltration c h).lTensor_subtype_N_injective
          lTensor_subtype_span_p_injective_of_isReduced i) (1 ⊗ₜ lineEquiv c h m) :=
  (congrArg (chainDetLineEquiv _ h' _) (PointModule.sigmaValueEquiv_restrict _ f _ m)).trans
    (chainDetLineEquiv_restrict f rfl h h' he halg _ _)

end BaseChange

/-- The last lattice of a point of the disjoint union of the resolutions. -/
private theorem coe_resolutionsToEffective_app (y : (resolutions p n).obj A) :
    ((resolutionsToEffective p n).app A y).val = y.2.val (univ.sup y.1) :=
  coe_demazureResolutionToEffective_app y.1 y.2

/-- Points of the disjoint union of the resolutions with the same image have the same last
lattice. -/
private theorem apply_sup_eq {y y' : (resolutions p n).obj A}
    (h : (resolutionsToEffective p n).app A y = (resolutionsToEffective p n).app A y') :
    y.2.val (univ.sup y.1) = y'.2.val (univ.sup y'.1) :=
  (coe_resolutionsToEffective_app y).symm.trans
    ((congrArg Subtype.val h).trans (coe_resolutionsToEffective_app y'))

/-- The comparison isomorphisms commute with base change. -/
private theorem restrict_comparison (f : A ⟶ B) {μ ν : Fin n → ℕ}
    (c : (demazureResolution p n μ).obj A) (c' : (demazureResolution p n ν).obj A)
    (h : c.val (univ.sup μ) = c'.val (univ.sup ν))
    (h' : ((demazureResolution p n μ).map f c).val (univ.sup μ) =
      ((demazureResolution p n ν).map f c').val (univ.sup ν))
    (m : (resolutionsLine p n).value (⟨μ, c⟩ : (resolutions p n).obj A)) :
    (resolutionsLine p n).restrict f rfl (comparison c c' h rfl m) =
      comparison ((demazureResolution p n μ).map f c) ((demazureResolution p n ν).map f c') h' rfl
        ((resolutionsLine p n).restrict f rfl m) := by
  let : Algebra (𝕎 A.obj) (𝕎 B.obj) := (WittVector.map f.hom.hom).toAlgebra
  let := (Ideal.quotientMap (Ideal.span {(p : 𝕎 B.obj)}) (WittVector.map f.hom.hom)
    Ideal.span_natCast_le_comap).toAlgebra
  have : IsScalarTower (𝕎 A.obj) (𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)})
      (𝕎 B.obj ⧸ Ideal.span {(p : 𝕎 B.obj)}) :=
    .of_algebraMap_eq' (Ideal.quotientMap_comp_mk Ideal.span_natCast_le_comap).symm
  obtain ⟨ε, hε⟩ := exists_isRelQuotientBaseChange (Λ := c'.val (univ.sup ν))
    (Λ' := ((demazureResolution p n ν).map f c').val (univ.sup ν))
    (f := WittVector.map f.hom.hom) rfl
    (demazureResolution_apply_le_standard c' _)
    (awayNatCastBaseChange_standard _) rfl
  refine (lineEquiv ((demazureResolution p n ν).map f c') rfl).injective ?_
  refine (lineEquiv_restrict f c' rfl rfl hε rfl _).trans ?_
  refine Eq.trans ?_ (lineEquiv_comparison ((demazureResolution p n μ).map f c) _ h' rfl _).symm
  refine Eq.trans ?_ (congrArg _ (lineEquiv_restrict f c h h' hε rfl m)).symm
  refine Eq.trans ?_ (canonicalDetLineEquiv_detLineBaseChangeEquiv A.natCast_eq_zero rfl
    B.natCast_eq_zero rfl rfl _
    (fun i _ ↦ map_baseChange_chainFiltration_N f rfl (rfl : c'.val _ = _) rfl hε i) _).symm
  exact congrArg (fun z ↦ Ideal.Filtration.detLineBaseChangeEquiv ε
    (fun i _ ↦ map_baseChange_chainFiltration_N f rfl rfl rfl hε i)
    (fun i _ ↦ (chainFiltration c' rfl).lTensor_subtype_N_injective
      lTensor_subtype_span_p_injective_of_isReduced i) (1 ⊗ₜ z))
        (lineEquiv_comparison c c' h rfl m)

/-- The comparison isomorphisms are a descent datum on the line on the disjoint union of the
resolutions, relative to the map to the functor of effective lattices. -/
private noncomputable def descentDatum (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PointModule.DescentDatum (resolutionsToEffective.{u} p n) (resolutionsLine p n) where
  hom y y' h := ModuleCat.ofHom (comparison y.2 y'.2 (apply_sup_eq h) rfl).toLinearMap
  restrict_hom f y y' h h' m :=
    restrict_comparison f y.2 y'.2 (apply_sup_eq h) (apply_sup_eq h') m
  hom_self _ m := comparison_self _ _ m
  hom_hom y₁ y₂ y₃ h h' m :=
    (congrArg (comparison y₂.2 y₃.2 (apply_sup_eq h') rfl) (congr($(comparison_congr y₁.2 y₂.2
      (apply_sup_eq h) rfl (apply_sup_eq h')) m))).trans
        (comparison_comparison y₁.2 y₂.2 y₃.2 (apply_sup_eq (h.trans h')) (apply_sup_eq h') rfl m)

/-! ### The line on the functor of effective lattices -/

/-- The Demazure resolutions cover the effective lattices for the v-topology. -/
private theorem isVLocallySurjective_resolutionsToEffective :
    IsVLocallySurjective (resolutionsToEffective.{u} p n) :=
  isVLocallySurjective_iff.mpr fun _ Λ ↦
    have ⟨κ, hκ, μ, B, f, hf, h⟩ := exists_isVCover_and_demazureResolutionToEffective_eq Λ
    ⟨κ, hκ, B, f, hf, fun k ↦ (h k).elim fun c hc ↦ ⟨⟨μ k, c⟩, hc⟩⟩

/-- The line on the disjoint union of the resolutions, with its descent datum, comes from a line
bundle on the functor of effective lattices. -/
private theorem exists_pullback_iso_resolutionsLine (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∃ (N : PointModule (effectiveWittLatticeSubfunctor.{u} p n).toFunctor)
      (_ : N.IsVectorBundle 1)
      (θ : (PointModule.pullback (resolutionsToEffective p n)).obj N ≅ resolutionsLine p n),
      ∀ {A : PerfAlg.{u} p} (y y' : (resolutions p n).obj A)
        (h : (resolutionsToEffective p n).app A y = (resolutionsToEffective p n).app A y')
        (h' : (effectiveWittLatticeSubfunctor p n).toFunctor.map (𝟙 A)
          ((resolutionsToEffective p n).app A y) = (resolutionsToEffective p n).app A y')
        (m : N.value ((resolutionsToEffective p n).app A y)),
        PointModule.appAt θ.hom y' (N.restrict (𝟙 A) h' m) =
          comparison y.2 y'.2 (apply_sup_eq h) rfl (PointModule.appAt θ.hom y m) :=
  isVLocallySurjective_resolutionsToEffective.exists_pullback_iso
    (PointModule.isVectorBundle_sigma fun μ ↦ isVectorBundle_demazureDetPow μ _ _)
    (descentDatum p n)

/-- **The determinant line** `Λ ↦ det (W(A)ⁿ ⧸ Λ)` on the functor of finite projective
`W(A)`-lattices `Λ ⊆ W(A)ⁿ` for perfect rings `A` with `p = 0`. If `W(A)ⁿ ⧸ Λ` has a Demazure
filtration, then the value at `Λ` is the determinant line of the filtration, by
`TauCeti.AffineGrassmannian.wittDetLineEquiv`. In general the value is defined by v-descent. -/
noncomputable def wittDetLine (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PointModule (effectiveWittLatticeSubfunctor.{u} p n).toFunctor :=
  (exists_pullback_iso_resolutionsLine p n).choose

/-- The determinant line of lattices `Λ ⊆ W(A)ⁿ` is a line bundle. -/
theorem isVectorBundle_wittDetLine : (wittDetLine.{u} p n).IsVectorBundle 1 :=
  (exists_pullback_iso_resolutionsLine p n).choose_spec.choose

/-- The identification of the pullback of the determinant line to the disjoint union of the
resolutions with the line there. -/
private noncomputable def pullbackIso (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (PointModule.pullback (resolutionsToEffective.{u} p n)).obj (wittDetLine p n) ≅
      resolutionsLine p n :=
  (exists_pullback_iso_resolutionsLine p n).choose_spec.choose_spec.choose

variable {Λ : (effectiveWittLatticeSubfunctor p n).toFunctor.obj A}

/-- A point of the resolutions with last lattice `Λ` maps to `Λ`. -/
private theorem map_id_eq_app (y : (resolutions p n).obj A)
    (h : y.2.val (univ.sup y.1) = Λ.val) :
    (effectiveWittLatticeSubfunctor p n).toFunctor.map (𝟙 A) Λ =
      (resolutionsToEffective p n).app A y :=
  (Functor.map_id_apply _ _ _).trans
    (Subtype.ext ((coe_resolutionsToEffective_app y).trans h).symm)

/-- The determinant line at `Λ` is the determinant line of the filtration given by a chain `c` with
last lattice `Λ`. -/
private noncomputable def chainEquiv {μ : Fin n → ℕ} (c : (demazureResolution p n μ).obj A)
    (h : c.val (univ.sup μ) = Λ.val) :
    (wittDetLine p n).value Λ ≃ₛₗ[A.toQuotientSpan] (chainFiltration c h).detLine :=
  let y : (resolutions p n).obj A := ⟨μ, c⟩
  let e₁ := (wittDetLine p n).restrictIdEquiv (map_id_eq_app y h)
  let e₂ : (wittDetLine p n).value ((resolutionsToEffective p n).app A y) ≃ₗ[A.obj]
      (resolutionsLine p n).value y :=
    .ofBijective (PointModule.appAt (pullbackIso p n).hom y).hom
      (PointModule.bijective_appAt_hom (pullbackIso p n) y)
  (e₁.trans e₂).trans (lineEquiv c h)

/-- The construction of `TauCeti.AffineGrassmannian.chainEquiv`, on elements. -/
private theorem chainEquiv_apply {μ : Fin n → ℕ} (c : (demazureResolution p n μ).obj A)
    (h : c.val (univ.sup μ) = Λ.val) (x : (wittDetLine p n).value Λ) :
    chainEquiv c h x = lineEquiv c h (PointModule.appAt (pullbackIso p n).hom ⟨μ, c⟩
      ((wittDetLine p n).restrict (𝟙 A) (map_id_eq_app ⟨μ, c⟩ h) x)) :=
  congrArg (fun z ↦ lineEquiv c h (PointModule.appAt (pullbackIso p n).hom ⟨μ, c⟩ z))
    ((wittDetLine p n).restrictIdEquiv_apply (map_id_eq_app ⟨μ, c⟩ h) x)

/-- The identifications of the determinant line at `Λ` with the determinant lines of the filtrations
given by two chains differ by the canonical isomorphism. -/
private theorem canonical_chainEquiv {μ ν : Fin n → ℕ} (c : (demazureResolution p n μ).obj A)
    (c' : (demazureResolution p n ν).obj A) (h : c.val (univ.sup μ) = Λ.val)
    (h' : c'.val (univ.sup ν) = Λ.val) (x : (wittDetLine p n).value Λ) :
    canonical (chainFiltration c h) (chainFiltration c' h') (chainEquiv c h x) =
      chainEquiv c' h' x := by
  let y : (resolutions p n).obj A := ⟨μ, c⟩
  let y' : (resolutions p n).obj A := ⟨ν, c'⟩
  have hy : (resolutionsToEffective p n).app A y = (resolutionsToEffective p n).app A y' :=
    (map_id_eq_app y h).symm.trans (map_id_eq_app y' h')
  rw [chainEquiv_apply, chainEquiv_apply]
  refine (lineEquiv_comparison c c' h h' _).symm.trans (congrArg (lineEquiv c' h') ?_)
  refine (congr($(comparison_congr c c' h h' h'.symm) _)).trans ?_
  refine ((exists_pullback_iso_resolutionsLine p n).choose_spec.choose_spec.choose_spec y y'
    hy ((Functor.map_id_apply _ _ _).trans hy) _).symm.trans ?_
  exact congrArg (PointModule.appAt (pullbackIso p n).hom y')
    ((wittDetLine p n).restrict_restrict_of_comp_eq (Category.comp_id _) _ _ _ x)

section Filtration

variable {κ : Type*} [Fintype κ] {μ : κ → ℕ}

/-- **The determinant line at a lattice with a filtration.** The value of
`TauCeti.AffineGrassmannian.wittDetLine` at a lattice `Λ ⊆ W(A)ⁿ` is the determinant line of any
Demazure filtration `F` of `W(A)ⁿ ⧸ Λ`, by an isomorphism which is semilinear over `A ≃ W(A) ⧸ p`.
These isomorphisms are compatible with the canonical isomorphisms of determinant lines
(`TauCeti.AffineGrassmannian.canonicalDetLineEquiv_wittDetLineEquiv`) and with base change
(`TauCeti.AffineGrassmannian.wittDetLineEquiv_restrict`). -/
noncomputable def wittDetLineEquiv (Λ : (effectiveWittLatticeSubfunctor p n).toFunctor.obj A)
    (F : (Ideal.span {(p : 𝕎 A.obj)}).DemazureFiltration μ
      (RelQuotient (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) Λ.val)) :
    (wittDetLine p n).value Λ ≃ₛₗ[A.toQuotientSpan] F.detLine :=
  let h := exists_apply_sup_eq_of_demazureFiltration
    (mem_effectiveWittLatticeSubfunctor.mp Λ.property) F
  (chainEquiv h.choose_spec.choose h.choose_spec.choose_spec).trans
    (canonical (chainFiltration _ h.choose_spec.choose_spec) F)

variable (F : (Ideal.span {(p : WittVector p A.obj)}).DemazureFiltration μ
  (RelQuotient (standard (WittVector p A.obj) (Localization.Away (p : WittVector p A.obj)) (Fin n))
    Λ.val))

/-- The identification with the determinant line of a filtration can be computed with any chain. -/
private theorem wittDetLineEquiv_eq {ν : Fin n → ℕ} (c : (demazureResolution p n ν).obj A)
    (h : c.val (univ.sup ν) = Λ.val) (x : (wittDetLine p n).value Λ) :
    wittDetLineEquiv Λ F x = canonical (chainFiltration c h) F (chainEquiv c h x) := by
  have h₀ := exists_apply_sup_eq_of_demazureFiltration
    (mem_effectiveWittLatticeSubfunctor.mp Λ.property) F
  refine Eq.trans ?_ (congrArg (canonical (chainFiltration c h) F)
    (canonical_chainEquiv h₀.choose_spec.choose c h₀.choose_spec.choose_spec h x))
  exact (canonicalDetLineEquiv_canonicalDetLineEquiv _ _ _ _ _ _).symm

/-- The identifications of the determinant line at `Λ` with the determinant lines of two Demazure
filtrations of `W(A)ⁿ ⧸ Λ`, possibly of different types, differ by the canonical isomorphism. -/
@[simp]
theorem canonicalDetLineEquiv_wittDetLineEquiv {κ' : Type*} [Fintype κ'] {ν : κ' → ℕ}
    (G : (Ideal.span {(p : 𝕎 A.obj)}).DemazureFiltration ν
      (RelQuotient (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) Λ.val))
    (x : (wittDetLine p n).value Λ) :
    canonicalDetLineEquiv A.natCast_eq_zero rfl F G (wittDetLineEquiv Λ F x) =
      wittDetLineEquiv Λ G x := by
  obtain ⟨ν, c, h⟩ := exists_apply_sup_eq_of_demazureFiltration
    (mem_effectiveWittLatticeSubfunctor.mp Λ.property) F
  rw [wittDetLineEquiv_eq F c h, wittDetLineEquiv_eq G c h]
  exact canonicalDetLineEquiv_canonicalDetLineEquiv _ _ _ _ _ _

end Filtration

section BaseChange

variable (f : A ⟶ B) {Λ' : (effectiveWittLatticeSubfunctor p n).toFunctor.obj B}
  (hΛ : (effectiveWittLatticeSubfunctor p n).toFunctor.map f Λ = Λ')
  [Algebra (WittVector p A.obj) (WittVector p B.obj)]
  (halg : algebraMap (WittVector p A.obj) (WittVector p B.obj) = WittVector.map f.hom.hom)
  [Algebra (WittVector p A.obj ⧸ Ideal.span {(p : WittVector p A.obj)})
    (WittVector p B.obj ⧸ Ideal.span {(p : WittVector p B.obj)})]
  [IsScalarTower (WittVector p A.obj) (WittVector p A.obj ⧸ Ideal.span {(p : WittVector p A.obj)})
    (WittVector p B.obj ⧸ Ideal.span {(p : WittVector p B.obj)})]
  {e : WittVector p B.obj ⊗[WittVector p A.obj] RelQuotient (standard (WittVector p A.obj)
      (Localization.Away (p : WittVector p A.obj)) (Fin n)) Λ.val
    ≃ₗ[WittVector p B.obj] RelQuotient (standard (WittVector p B.obj)
      (Localization.Away (p : WittVector p B.obj)) (Fin n)) Λ'.val}
  (he : IsRelQuotientBaseChange (WittVector.map f.hom.hom) e)

include halg in
/-- The identification of the determinant line at `Λ` with the determinant line of the filtration
given by a chain commutes with base change. -/
private theorem chainEquiv_restrict {μ : Fin n → ℕ}
    (c : (demazureResolution p n μ).obj A) (h : c.val (univ.sup μ) = Λ.val)
    (h' : ((demazureResolution p n μ).map f c).val (univ.sup μ) = Λ'.val)
    (x : (wittDetLine p n).value Λ) :
    chainEquiv ((demazureResolution p n μ).map f c) h' ((wittDetLine p n).restrict f hΛ x) =
      Ideal.Filtration.detLineBaseChangeEquiv e
        (fun i _ ↦ map_baseChange_chainFiltration_N f rfl h h' he i)
        (fun i _ ↦ (chainFiltration c h).lTensor_subtype_N_injective
          lTensor_subtype_span_p_injective_of_isReduced i) (1 ⊗ₜ chainEquiv c h x) := by
  let y : (resolutions p n).obj A := ⟨μ, c⟩
  rw [chainEquiv_apply c h]
  refine (chainEquiv_apply _ h' _).trans
    (Eq.trans (congrArg (lineEquiv _ h') ?_) (lineEquiv_restrict f c h h' he halg _))
  refine (congrArg (PointModule.appAt (pullbackIso p n).hom ((resolutions p n).map f y))
    ((wittDetLine p n).restrict_restrict_eq_of_comp_eq
      ((Category.comp_id f).trans (Category.id_comp f).symm) _ _ (map_id_eq_app y h) (by
        rw [← (resolutionsToEffective p n).naturality_apply]) x)).trans ?_
  exact (congrArg _ (PointModule.restrict_pullback (resolutionsToEffective p n) (wittDetLine p n)
    f (x := y) rfl _)).symm.trans (PointModule.appAt_restrict (pullbackIso p n).hom f rfl _)

include halg he in
/-- **The determinant line commutes with base change.** The transition map of the determinant line
along `f : A ⟶ B`, from its value at `Λ` to its value at the base change `Λ'` of `Λ`, is the base
change along `W(A) ⧸ p → W(B) ⧸ p` of the determinant line of any Demazure filtration `F` of
`W(A)ⁿ ⧸ Λ`. Here `G` is the filtration of `W(B)ⁿ ⧸ Λ'` whose steps are the base changes of those of
`F`. -/
theorem wittDetLineEquiv_restrict {κ : Type*} [Fintype κ] {μ : κ → ℕ}
    (F : (Ideal.span {(p : 𝕎 A.obj)}).DemazureFiltration μ
      (RelQuotient (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) Λ.val))
    (G : (Ideal.span {(p : 𝕎 B.obj)}).DemazureFiltration μ
      (RelQuotient (standard (𝕎 B.obj) (Localization.Away (p : 𝕎 B.obj)) (Fin n)) Λ'.val))
    (hG : ∀ i ≤ univ.sup μ, ((F.N i).baseChange (𝕎 B.obj)).map e.toLinearMap = G.N i)
    (x : (wittDetLine p n).value Λ) :
    wittDetLineEquiv Λ' G ((wittDetLine p n).restrict f hΛ x) =
      Ideal.Filtration.detLineBaseChangeEquiv e hG
        (fun i _ ↦ F.lTensor_subtype_N_injective lTensor_subtype_span_p_injective_of_isReduced i)
        (1 ⊗ₜ wittDetLineEquiv Λ F x) := by
  obtain ⟨ν, c, h⟩ := exists_apply_sup_eq_of_demazureFiltration
    (mem_effectiveWittLatticeSubfunctor.mp Λ.property) F
  have h' : ((demazureResolution p n ν).map f c).val (univ.sup ν) = Λ'.val :=
    (congrArg ((perfectWittLatticeFunctor p n).map f) h).trans (congrArg Subtype.val hΛ)
  rw [wittDetLineEquiv_eq F c h]
  refine (wittDetLineEquiv_eq G _ h' _).trans
    ((congrArg _ (chainEquiv_restrict f hΛ halg he c h h' x)).trans ?_)
  exact canonicalDetLineEquiv_detLineBaseChangeEquiv A.natCast_eq_zero rfl B.natCast_eq_zero rfl
    halg (fun i _ ↦ map_baseChange_chainFiltration_N f rfl h h' he i) hG _

end BaseChange

/-- **The determinant line on a Demazure resolution.** The pullback of the determinant line along
the last lattice `c ↦ c h`, `h = sup μ`, of the chains `c` in the Demazure resolution of type `μ` is
the product `⨂ i < h, det (c i ⧸ c (i + 1))` of the determinants of the graded pieces. -/
theorem nonempty_pullback_wittDetLine_iso (μ : Fin n → ℕ) :
    Nonempty ((PointModule.pullback (demazureResolutionToEffective μ)).obj (wittDetLine.{u} p n) ≅
      demazureDetPow p μ (fun _ ↦ 1) (univ.sup μ)) :=
  ⟨(PointModule.pullback (PointModule.sigmaι _ μ)).mapIso (pullbackIso p n) ≪≫
    PointModule.pullbackSigmaιIso _ μ⟩

end TauCeti.AffineGrassmannian
