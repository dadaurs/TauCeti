/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Reduction
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Basic
import TauCeti.Algebra.Category.ModuleCat.Presheaf.Quotient
import TauCeti.RingTheory.Perfect.PointModule.Quotient
import TauCeti.RingTheory.Spectrum.Prime.Rank.BaseChange

/-!
# Graded pieces of the Demazure resolution

Let `p` be a prime and `μ : Fin n → ℕ`. The points of the Demazure resolution over a perfect ring
`A` with `p = 0` are the chains `W(A)ⁿ = c 0 ⊇ c 1 ⊇ ⋯` of lattices in `W(A)[1/p]ⁿ` in which `p`
kills `c i ⧸ c (i + 1)`, and this quotient is projective of rank `#{j | i < μ j}` over `A`
(`TauCeti.AffineGrassmannian.demazureResolution`). This file defines the graded piece
`c ↦ c i ⧸ c (i + 1)` as a vector bundle on the resolution, in the sense of
`TauCeti.PointModule`. It is the quotient of the pullback of the reduction `Λ ↦ Λ ⧸ p Λ`
(`TauCeti.AffineGrassmannian.latticeReduction`) along the `i`-th lattice `c ↦ c i`, by the submodule
that corresponds to the modification `c (i + 1)` of `c i`.

These are the bundles `Q_i` of Bhatt and Scholze. They use the determinants `det(Q_i)`
(`TauCeti.AffineGrassmannian.demazureGradedDet`) to find ample line bundles on the resolution, and
sections of them that do not vanish at a given point.

## Main definitions

* `TauCeti.AffineGrassmannian.demazureGraded p μ i`: the `i`-th graded piece `c i ⧸ c (i + 1)`.
* `TauCeti.AffineGrassmannian.demazureGradedMk p μ i`: the projection from the reduction of `c i`.
* `TauCeti.AffineGrassmannian.demazureGradedLatticeMk i c`: the projection from the lattice `c i`.
* `TauCeti.AffineGrassmannian.demazureGradedDet p μ i`: the determinant of the `i`-th graded piece.

## Main results

* `TauCeti.AffineGrassmannian.isVectorBundle_demazureGraded`: the `i`-th graded piece is a vector
  bundle of rank `#{j | i < μ j}`.
* `TauCeti.AffineGrassmannian.demazureGradedLatticeMk_surjective`,
  `TauCeti.AffineGrassmannian.demazureGradedLatticeMk_eq_zero_iff`: the projection from `c i` is
  surjective with kernel `c (i + 1)`.
* `TauCeti.AffineGrassmannian.restrict_demazureGradedLatticeMk`: the transition maps are the
  coordinatewise maps.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 8.4, Proposition 8.6 and Lemma 8.9.
-/

public section

open CategoryTheory Finset

namespace TauCeti.PointModule
universe u
variable {p : ℕ} {F : PerfAlg.{u} p ⥤ Type u} {M Q : PointModule F}
theorem IsCartesian.isVectorBundle_of_surjective' (hM : M.IsCartesian) (φ : M ⟶ Q)
    (hφ : ∀ ⦃A : PerfAlg.{u} p⦄ (x : F.obj A), Function.Surjective (appAt φ x)) {r : ℕ}
    (N : ∀ ⦃A : PerfAlg.{u} p⦄ (x : F.obj A), Module.Grassmannian A.obj (M.value x) r)
    (hN : ∀ ⦃A : PerfAlg.{u} p⦄ (x : F.obj A), LinearMap.ker (appAt φ x).hom = (N x).toSubmodule) :
    Q.IsVectorBundle r := by
  have e {A : PerfAlg.{u} p} (x : F.obj A) :
      (M.value x ⧸ (N x).toSubmodule) ≃ₗ[A.obj] Q.value x :=
    Submodule.quotEquivOfEq _ _ (hN x).symm ≪≫ₗ LinearMap.quotKerEquivOfSurjective _ (hφ x)
  have hfin {A : PerfAlg.{u} p} (x : F.obj A) : Module.Finite A.obj (Q.value x) := .equiv (e x)
  have hproj {A : PerfAlg.{u} p} (x : F.obj A) : Module.Projective A.obj (Q.value x) :=
    .of_equiv (e x)
  have hrank {A : PerfAlg.{u} p} (x : F.obj A) (q) :
      Module.rankAtStalk (R := A.obj) (Q.value x) q = r := by
    rw [← Module.rankAtStalk_eq_of_equiv (e x), (N x).rankAtStalk_eq]
  refine ⟨isCartesian_iff.mpr fun A B f x y h ↦ ?_, hfin, hproj, hrank⟩
  let := f.hom.hom.toAlgebra
  let := Module.compHom (M.value y) f.hom.hom
  let := Module.compHom (Q.value y) f.hom.hom
  have : IsScalarTower A.obj B.obj (M.value y) := .of_compHom _ _ _
  have : IsScalarTower A.obj B.obj (Q.value y) := .of_compHom _ _ _
  let l : M.value x →ₗ[A.obj] M.value y := (M.restrict f h).hom
  let l' : Q.value x →ₗ[A.obj] Q.value y := (Q.restrict f h).hom
  refine (Q.isIso_homEquiv_symm_restrict_iff f h rfl (l := l') fun _ ↦ rfl).mpr ?_
  have := hfin x; have := hfin y; have := hproj x; have := hproj y
  refine .of_span_range_eq_top_of_rankAtStalk_eq ?_ fun m _ ↦ (hrank y _).trans (hrank x _).symm
  have h₁ := (hM.isBaseChange f h rfl (l := l) fun _ ↦ rfl).span_range_eq_top
  have h₂ : LinearMap.range (appAt φ y).hom = ⊤ := LinearMap.range_eq_top.mpr (hφ y)
  rw [eq_top_iff, ← h₂, LinearMap.range_eq_map, ← h₁, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨appAt φ x a, (appAt_restrict φ f h a).symm⟩

end TauCeti.PointModule

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {μ : Fin n → ℕ} {A B : PerfAlg.{u} p}

local notation "𝕎" => WittVector p

/-- The `i + 1`-st lattice of a chain, as a modification of the `i`-th lattice. -/
private noncomputable def stepModification (i : ℕ) (c : (demazureResolution p n μ).obj A) :
    {Λ' : WittLattice n A // IsModification (p : 𝕎 A.obj) #{j | i < μ j}
      (show WittLattice n A from (demazureResolutionStep μ i).app A c) Λ'} :=
  ⟨c.val (i + 1), by
    rw [demazureResolutionStep_app_apply]
    exact c.property.2 i⟩

/-- The submodule `c (i + 1) ⧸ p (c i)` of `c i ⧸ p (c i)`, for a chain `c`. -/
private noncomputable def stepSubmodule (i : ℕ) (c : (demazureResolution p n μ).obj A) :
    Module.Grassmannian A.obj
      (((PointModule.pullback (demazureResolutionStep.{u} μ i)).obj (latticeReduction p n)).value c)
      #{j | i < μ j} :=
  modificationEquiv _ _ (stepModification i c)

/-- For the base change `c'` of a chain `c`, the submodule given by `c' (i + 1)` is spanned by the
image of the one given by `c (i + 1)`. -/
private theorem toSubmodule_stepSubmodule_eq_span (i : ℕ) (f : A ⟶ B)
    {c : (demazureResolution p n μ).obj A} {c' : (demazureResolution p n μ).obj B}
    (h : (demazureResolution p n μ).map f c = c') :
    (stepSubmodule i c').toSubmodule =
      Submodule.span B.obj (((PointModule.pullback (demazureResolutionStep.{u} μ i)).obj
        (latticeReduction p n)).restrict f h '' (stepSubmodule i c).toSubmodule) :=
  (toSubmodule_modificationEquiv_eq_span f (by rw [← h, NatTrans.naturality_apply]) _ _ (by
    subst h
    rfl)).trans (congrArg (Submodule.span B.obj) (Set.image_congr fun a _ ↦
      (PointModule.restrict_pullback _ _ f h a).symm))

/-- The submodules given by the lattices `c (i + 1)` are stable under the transition maps. -/
private theorem restrict_mem_stepSubmodule (i : ℕ) (f : A ⟶ B)
    {c : (demazureResolution p n μ).obj A} {c' : (demazureResolution p n μ).obj B}
    (h : (demazureResolution p n μ).map f c = c')
    (a : ((PointModule.pullback (demazureResolutionStep.{u} μ i)).obj
      (latticeReduction p n)).value c) (ha : a ∈ (stepSubmodule i c).toSubmodule) :
    ((PointModule.pullback (demazureResolutionStep.{u} μ i)).obj
      (latticeReduction p n)).restrict f h a ∈ (stepSubmodule i c').toSubmodule :=
  Submodule.span_le.mp (toSubmodule_stepSubmodule_eq_span i f h).ge ⟨a, ha, rfl⟩

/-- The submodule `c ↦ c (i + 1) ⧸ p (c i)` of `c ↦ c i ⧸ p (c i)` on the resolution. -/
private noncomputable def stepPresheafSubmodule (p : ℕ) [Fact p.Prime] {n : ℕ} (μ : Fin n → ℕ)
    (i : ℕ) : PresheafOfModules.Submodule
      ((PointModule.pullback (demazureResolutionStep.{u} μ i)).obj (latticeReduction p n)) :=
  PointModule.mkSubmodule (fun _ c ↦ (stepSubmodule i c).toSubmodule) fun _ _ f _ _ h ↦
    restrict_mem_stepSubmodule i f h

/-- **The graded pieces of the Demazure resolution**: the module `c ↦ c i ⧸ c (i + 1)`, whose points
are chains `c` of lattices. Its elements are the images of the elements of `c i` under
`TauCeti.AffineGrassmannian.demazureGradedLatticeMk`. -/
noncomputable def demazureGraded (p : ℕ) [Fact p.Prime] {n : ℕ} (μ : Fin n → ℕ) (i : ℕ) :
    PointModule (demazureResolution.{u} p n μ) :=
  PresheafOfModules.Submodule.quotient (stepPresheafSubmodule p μ i)

/-- The projection `c i ⧸ p (c i) → c i ⧸ c (i + 1)`, as a morphism from the pullback of the
reduction of lattices along the `i`-th lattice `c ↦ c i`. -/
noncomputable def demazureGradedMk (p : ℕ) [Fact p.Prime] {n : ℕ} (μ : Fin n → ℕ) (i : ℕ) :
    (PointModule.pullback (demazureResolutionStep.{u} μ i)).obj (latticeReduction p n) ⟶
      demazureGraded p μ i :=
  (stepPresheafSubmodule p μ i).mkQ

/-- The projection `c i ⧸ p (c i) → c i ⧸ c (i + 1)` is surjective. -/
theorem appAt_demazureGradedMk_surjective (i : ℕ) (c : (demazureResolution p n μ).obj A) :
    Function.Surjective (PointModule.appAt (demazureGradedMk p μ i) c) :=
  (stepPresheafSubmodule p μ i).mkQ_app_surjective _

/-- The kernel of the projection `c i ⧸ p (c i) → c i ⧸ c (i + 1)` is given by `c (i + 1)`. -/
private theorem ker_appAt_demazureGradedMk (i : ℕ) (c : (demazureResolution p n μ).obj A) :
    LinearMap.ker (PointModule.appAt (demazureGradedMk p μ i) c).hom =
      (stepSubmodule i c).toSubmodule :=
  Submodule.ext fun _ ↦ (stepPresheafSubmodule p μ i).mkQ_app_eq_zero_iff.trans
    (SetLike.ext_iff.mp (PointModule.mkSubmodule_obj (fun _ c ↦ (stepSubmodule i c).toSubmodule)
      (fun _ _ f _ _ h ↦ restrict_mem_stepSubmodule i f h) c) _)

/-- The `i`-th lattice `c i` of a chain `c` is contained in the value at `c` of
`TauCeti.AffineGrassmannian.demazureResolutionStep μ i`, which is equal to it. -/
private theorem toSubmodule_le_step (i : ℕ) (c : (demazureResolution p n μ).obj A) :
    (c.val i).toSubmodule ≤
      (show WittLattice n A from (demazureResolutionStep μ i).app A c).toSubmodule := by
  rw [demazureResolutionStep_app_apply]

/-- The projection `c i → c i ⧸ c (i + 1)` from the `i`-th lattice of a chain `c`, semilinear over
the zeroth Witt coordinate `W(A) → A`. -/
noncomputable def demazureGradedLatticeMk (i : ℕ) (c : (demazureResolution p n μ).obj A) :
    (c.val i).toSubmodule →ₛₗ[(WittVector.constantCoeff : 𝕎 A.obj →+* A.obj)]
      (demazureGraded p μ i).value c :=
  (PointModule.appAt (demazureGradedMk p μ i) c).hom ∘ₛₗ
    latticeReductionMk (show WittLattice n A from (demazureResolutionStep μ i).app A c) ∘ₛₗ
      Submodule.inclusion (toSubmodule_le_step i c)

/-- The projection of the lattice `c i` onto its reduction, followed by the projection of the
reduction onto the graded piece, is the projection of `c i` onto the graded piece. -/
theorem appAt_demazureGradedMk_latticeReductionMk (i : ℕ) (c : (demazureResolution p n μ).obj A)
    (x : (c.val i).toSubmodule)
    (hx : (x : Fin n → Localization.Away (p : 𝕎 A.obj)) ∈
      (show WittLattice n A from (demazureResolutionStep μ i).app A c)) :
    PointModule.appAt (demazureGradedMk p μ i) c (latticeReductionMk _ ⟨x, hx⟩) =
      demazureGradedLatticeMk i c x :=
  (rfl)

/-- The projection `c i → c i ⧸ c (i + 1)` is surjective. -/
theorem demazureGradedLatticeMk_surjective (i : ℕ) (c : (demazureResolution p n μ).obj A) :
    Function.Surjective (demazureGradedLatticeMk i c) := by
  intro y
  obtain ⟨z, rfl⟩ := appAt_demazureGradedMk_surjective i c y
  obtain ⟨x, rfl⟩ := latticeReductionMk_surjective _ z
  exact ⟨⟨x, demazureResolutionStep_app_apply μ i c ▸ x.property⟩, rfl⟩

/-- The kernel of the projection `c i → c i ⧸ c (i + 1)` is `c (i + 1)`. -/
@[simp]
theorem demazureGradedLatticeMk_eq_zero_iff (i : ℕ) (c : (demazureResolution p n μ).obj A)
    (x : (c.val i).toSubmodule) :
    demazureGradedLatticeMk i c x = 0 ↔ (x : Fin n → _) ∈ c.val (i + 1) :=
  (SetLike.ext_iff.mp (ker_appAt_demazureGradedMk i c) _).trans
    (latticeReductionMk_mem_modificationEquiv_iff (stepModification i c) _)

/-- **The transition maps of the graded pieces are the coordinatewise maps.** Let `c'` be the base
change of a chain `c` along `f : A ⟶ B`. The transition map `c i ⧸ c (i + 1) → c' i ⧸ c' (i + 1)`
carries the class of `x` to the class of its image under `W(A)[1/p]ⁿ → W(B)[1/p]ⁿ`. -/
@[simp]
theorem restrict_demazureGradedLatticeMk (i : ℕ) (f : A ⟶ B)
    {c : (demazureResolution p n μ).obj A} {c' : (demazureResolution p n μ).obj B}
    (h : (demazureResolution p n μ).map f c = c') (x : (c.val i).toSubmodule) :
    (demazureGraded p μ i).restrict f h (demazureGradedLatticeMk i c x) =
      demazureGradedLatticeMk i c'
        ⟨(Localization.awayNatCastMap p (WittVector.map f.hom.hom)).compLeft (Fin n) x, by
          subst h
          exact compLeft_mem_awayNatCastBaseChange _ x.property⟩ := by
  have hx := toSubmodule_le_step i c x.property
  have h₁ := (PointModule.restrict_pullback (demazureResolutionStep μ i) (latticeReduction p n) f h
    (latticeReductionMk _ ⟨x, hx⟩)).trans (restrict_latticeReductionMk f _ _)
  have h₂ := PointModule.appAt_restrict (demazureGradedMk p μ i) f h (latticeReductionMk _ ⟨x, hx⟩)
  rw [← appAt_demazureGradedMk_latticeReductionMk i c x hx]
  exact h₂.symm.trans (congrArg (PointModule.appAt (demazureGradedMk p μ i) c') h₁)

/-- **The graded pieces are vector bundles.** The `i`-th graded piece `c ↦ c i ⧸ c (i + 1)` of the
Demazure resolution is a vector bundle of rank `#{j | i < μ j}`. -/
theorem isVectorBundle_demazureGraded (μ : Fin n → ℕ) (i : ℕ) :
    (demazureGraded.{u} p μ i).IsVectorBundle #{j | i < μ j} := by
  exact (isVectorBundle_latticeReduction.isCartesian.pullback _).isVectorBundle_of_surjective'
    (demazureGradedMk p μ i) (fun _ ↦ appAt_demazureGradedMk_surjective i)
    (fun _ c ↦ stepSubmodule i c) fun _ ↦ ker_appAt_demazureGradedMk i

/-- The determinant of the `i`-th graded piece `c i ⧸ c (i + 1)` of the Demazure resolution, its
exterior power of degree `#{j | i < μ j}`, the rank. -/
noncomputable abbrev demazureGradedDet (p : ℕ) [Fact p.Prime] {n : ℕ} (μ : Fin n → ℕ) (i : ℕ) :
    PointModule (demazureResolution.{u} p n μ) :=
  (PresheafOfModulesOfCommRing.exteriorPower #{j | i < μ j}).obj (demazureGraded p μ i)

end TauCeti.AffineGrassmannian
