/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.BaseChange
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Graded
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import TauCeti.RingTheory.Filtration.Demazure.DeterminantLine
public import TauCeti.RingTheory.WittVector.Tensor.Product
public import D3x.WittPerfAlg
import D3x.Determinant
import D3x.OfKerEq
import TauCeti.LinearAlgebra.ExteriorAlgebra.BaseChange.IotaMulti
import TauCeti.LinearAlgebra.ExteriorPower.Semilinear
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.LinearAlgebra.TensorProduct.Subquotient
import TauCeti.RingTheory.Perfect.PointModule.Pow

/-!
# The determinant line of a Demazure chain

Let `p` be a prime and `μ : Fin n → ℕ`. A point `c` of the Demazure resolution of type `μ` over a
perfect ring `A` with `p = 0` is a chain of lattices `W(A)ⁿ = c 0 ⊇ c 1 ⊇ ⋯`. With `Λ` the last
lattice of `c`, the images of the `c i` form a Demazure filtration of the `W(A)`-module `W(A)ⁿ ⧸ Λ`
(`TauCeti.AffineGrassmannian.chainFiltration`). Its determinant line is
`⨂ i, det (c i ⧸ c (i + 1))`, a module over `W(A) ⧸ p ≃ A`.

This file defines the module `c ↦ ⨂ i, det (c i ⧸ c (i + 1))` on the resolution, a line bundle
in the sense of `TauCeti.PointModule`, more generally with exponents `a i` on the factors
(`TauCeti.AffineGrassmannian.demazureDetPow`). It shows that the value of this module at `c`, for
the exponents `1`, is the determinant line of the filtration given by `c`
(`TauCeti.AffineGrassmannian.chainDetLineEquiv`), and that this isomorphism carries the transition
maps of the module to the base change maps of determinant lines
(`TauCeti.AffineGrassmannian.chainDetLineEquiv_restrict`). In this way the comparison isomorphisms
between determinant lines of different filtrations of `W(A)ⁿ ⧸ Λ` can be used to descend the line
bundle from the resolutions to the functor of lattices `Λ`.

## Main definitions

* `TauCeti.AffineGrassmannian.chainFiltration`: the filtration of `W(A)ⁿ ⧸ Λ` given by a chain.
* `TauCeti.AffineGrassmannian.demazureDetPow p μ a h`: the line bundle
  `⨂ i < h, det (c i ⧸ c (i + 1)) ^ a i`.
* `TauCeti.AffineGrassmannian.chainDetLineEquiv`: for `a = 1`, its value at a chain is the
  determinant line of the filtration.

## Main results

* `TauCeti.AffineGrassmannian.isVectorBundle_demazureDetPow`: `demazureDetPow` is a line bundle.
* `TauCeti.AffineGrassmannian.chainDetLineEquiv_restrict`: compatibility with base change.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), 6.11, Definition 8.4 and 8.8.
-/

public section

open CategoryTheory Finset MonoidalCategory TensorProduct

universe u

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {μ : Fin n → ℕ} {A B : PerfAlg.{u} p}

local notation "𝕎" => WittVector p

/-! ### The filtration given by a chain -/

section Filtration

variable (c : (demazureResolution p n μ).obj A) {Λ : WittLattice n A}
  (h : c.val (univ.sup μ) = Λ)

/-- The Demazure filtration of `W(A)ⁿ ⧸ Λ` given by a point `c` of the Demazure resolution with last
lattice `Λ`. -/
noncomputable def chainFiltration : (Ideal.span {(p : 𝕎 A.obj)}).DemazureFiltration μ
    (RelQuotient (standard _ _ _) Λ) :=
  demazureChainEquiv (IsLocalization.Away.algebraMap_isUnit _) μ
    (h ▸ (c.property.2.antitone (Nat.zero_le _)).trans c.property.1.le)
    ⟨c.val, c.property.1, c.property.2, h⟩

/-- The class of `x ∈ W(A)ⁿ` lies in the `i`-th step exactly when `x` lies in the `i`-th lattice. -/
@[simp]
theorem mk_mem_chainFiltration_N_iff (i : ℕ)
    (x : (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)).toSubmodule) :
    (Submodule.Quotient.mk x : RelQuotient (standard _ _ _) Λ) ∈ (chainFiltration c h).N i ↔
      (x : Fin n → _) ∈ c.val i :=
  mk_mem_demazureChainEquiv_N_iff _ _ _ i x

/-- The lattices of a point of the Demazure resolution are contained in the standard lattice. -/
private theorem toSubmodule_le_standard (i : ℕ) : (c.val i).toSubmodule ≤
    (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)).toSubmodule :=
  toSubmodule_le_toSubmodule.mpr ((c.property.2.antitone (Nat.zero_le i)).trans c.property.1.le)

/-- The projection from the lattice `c i` to the `i`-th step of the filtration. -/
private noncomputable def toStep (i : ℕ) :
    (c.val i).toSubmodule →ₗ[𝕎 A.obj] (chainFiltration c h).N i :=
  ((Submodule.mkQ _) ∘ₗ Submodule.inclusion (toSubmodule_le_standard c i)).codRestrict _ fun x ↦
    (mk_mem_chainFiltration_N_iff c h i _).mpr x.property

/-- The projection from the lattice `c i` to the `i`-th reduced subquotient of the filtration. -/
private noncomputable def toReducedSubquotient (i : ℕ) : (c.val i).toSubmodule
    →ₛₗ[algebraMap (𝕎 A.obj) (𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)})]
      (chainFiltration c h).toFiltration.ReducedSubquotient i (i + 1) :=
  TensorProduct.mkSemilinear (𝕎 A.obj) (𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)}) ∘ₛₗ
    (Submodule.mkQ _ ∘ₗ toStep c h i)

private theorem toReducedSubquotient_apply (i : ℕ) (x : (c.val i).toSubmodule) :
    toReducedSubquotient c h i x = 1 ⊗ₜ Submodule.Quotient.mk (toStep c h i x) :=
  TensorProduct.mkSemilinear_apply ..

private theorem toReducedSubquotient_surjective (i : ℕ) :
    Function.Surjective (toReducedSubquotient c h i) := by
  intro y
  obtain ⟨⟨y, hy⟩, rfl⟩ : ∃ z : (chainFiltration c h).N i, y = 1 ⊗ₜ Submodule.Quotient.mk z := by
    obtain ⟨y, rfl⟩ := TensorProduct.exists_one_tmul_eq _ y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨y, rfl⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨⟨x, (mk_mem_chainFiltration_N_iff c h i x).mp hy⟩, toReducedSubquotient_apply ..⟩

private theorem toReducedSubquotient_eq_zero_iff (i : ℕ) (x : (c.val i).toSubmodule) :
    toReducedSubquotient c h i x = 0 ↔ (x : Fin n → _) ∈ c.val (i + 1) := by
  have hinj := (Submodule.mk_one_subquotient_bijective
    ((chainFiltration c h).smul_le i)).injective
  rw [toReducedSubquotient_apply, ← mk_mem_chainFiltration_N_iff c h (i + 1)
    ⟨x, toSubmodule_le_standard c i x.property⟩]
  exact (map_eq_zero_iff _ hinj).trans (Submodule.Quotient.mk_eq_zero _)

/-- The `i`-th graded piece of the Demazure resolution at `c` is that of the filtration. -/
private theorem exists_gradedEquiv (i : ℕ) :
    ∃ e : (demazureGraded p μ i).value c ≃ₛₗ[A.toQuotientSpan]
        (chainFiltration c h).toFiltration.ReducedSubquotient i (i + 1),
      ∀ x, e (demazureGradedLatticeMk i c x) = 1 ⊗ₜ Submodule.Quotient.mk (toStep c h i x) := by
  have : RingHomSurjective (WittVector.constantCoeff : 𝕎 A.obj →+* A.obj) :=
    ⟨WittVector.constantCoeff_surjective p⟩
  obtain ⟨e, he⟩ := LinearMap.exists_linearEquiv_of_ker_eq (σ := A.toQuotientSpan)
    (demazureGradedLatticeMk_surjective i c) (toReducedSubquotient_surjective c h i)
    (Submodule.ext fun x ↦ (demazureGradedLatticeMk_eq_zero_iff i c x).trans
      (toReducedSubquotient_eq_zero_iff c h i x).symm)
  exact ⟨e, fun x ↦ (he x).trans (toReducedSubquotient_apply c h i x)⟩

/-- The `i`-th graded piece of the Demazure resolution at `c` is that of the filtration. -/
private noncomputable def gradedEquiv (i : ℕ) :
    (demazureGraded p μ i).value c ≃ₛₗ[A.toQuotientSpan]
      (chainFiltration c h).toFiltration.ReducedSubquotient i (i + 1) :=
  (exists_gradedEquiv c h i).choose

private theorem gradedEquiv_demazureGradedLatticeMk (i : ℕ) (x : (c.val i).toSubmodule) :
    gradedEquiv c h i (demazureGradedLatticeMk i c x) =
      1 ⊗ₜ Submodule.Quotient.mk (toStep c h i x) :=
  (exists_gradedEquiv c h i).choose_spec x

/-- The determinant of the `i`-th graded piece of the Demazure resolution at `c` is that of the
filtration. -/
private noncomputable def gradedDetEquiv (i : ℕ) :
    (demazureGradedDet p μ i).value c ≃ₛₗ[A.toQuotientSpan]
      (chainFiltration c h).toFiltration.detSubquotient ((chainFiltration c h).smul_le i) :=
  let e := gradedEquiv c h i
  let e' : ⋀[A.obj]^#{j | i < μ j} ((demazureGraded p μ i).value c) ≃ₛₗ[A.toQuotientSpan]
      ⋀[𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)}]^#{j | i < μ j}
        ((chainFiltration c h).toFiltration.ReducedSubquotient i (i + 1)) :=
    .ofLinearMap (exteriorPower.semilinearMap _ e.toLinearMap)
      (exteriorPower.semilinearMap _ e.symm.toLinearMap)
      (by rw [← exteriorPower.semilinearMap_comp]; simp)
      (by rw [← exteriorPower.semilinearMap_comp]; simp)
  e'.trans (LinearEquiv.ofEq _ _ (projectiveDeterminant_constantRank
    ((chainFiltration c h).rankAtStalk_gr i)).symm)

private theorem coe_gradedDetEquiv_mk (i : ℕ)
    (x : Fin #{j | i < μ j} → (demazureGraded p μ i).value c) :
    (gradedDetEquiv c h i (ModuleCat.exteriorPower.mk x)).val =
      ExteriorAlgebra.ιMulti _ _ fun k ↦ gradedEquiv c h i (x k) :=
  congrArg Subtype.val (exteriorPower.semilinearMap_ιMulti _ (gradedEquiv c h i).toLinearMap x)

end Filtration

/-! ### The determinant line of a chain -/

/-- The module `c ↦ ⨂ i < h, det (c i ⧸ c (i + 1)) ^ a i` on the Demazure resolution, for natural
numbers `a i`. For `a i = 1` and `h = sup μ` it is the pullback of the determinant line of
`W(A)ⁿ ⧸ c h`. -/
noncomputable def demazureDetPow (p : ℕ) [Fact p.Prime] {n : ℕ} (μ : Fin n → ℕ) (a : ℕ → ℕ) :
    ℕ → PointModule (demazureResolution.{u} p n μ)
  | 0 => 𝟙_ (PointModule (demazureResolution.{u} p n μ))
  | h + 1 => demazureDetPow p μ a h ⊗ tensorPow (demazureGradedDet p μ h) (a h)

/-- For `h = 0`, the product of determinants is the unit. -/
theorem demazureDetPow_zero (μ : Fin n → ℕ) (a : ℕ → ℕ) :
    demazureDetPow.{u} p μ a 0 = 𝟙_ (PointModule (demazureResolution.{u} p n μ)) :=
  (rfl)

/-- The recursion for `TauCeti.AffineGrassmannian.demazureDetPow`. -/
theorem demazureDetPow_succ (μ : Fin n → ℕ) (a : ℕ → ℕ) (h : ℕ) :
    demazureDetPow.{u} p μ a (h + 1) =
      demazureDetPow p μ a h ⊗ tensorPow (demazureGradedDet p μ h) (a h) :=
  (rfl)

/-- The product of powers of the determinants of the graded pieces is a line bundle. -/
theorem isVectorBundle_demazureDetPow (μ : Fin n → ℕ) (a : ℕ → ℕ) (h : ℕ) :
    (demazureDetPow.{u} p μ a h).IsVectorBundle 1 := by
  induction h with
  | zero => exact PointModule.isVectorBundle_unit
  | succ h ih =>
    exact ih.tensorObj
      ((isVectorBundle_demazureGraded μ h).exteriorPower_rank.tensorPow_of_rank_one (a h))

/-- A semilinear isomorphism out of a tensor product, given on the two factors. -/
private noncomputable def tensorEquiv {R R' M N P Q T : Type*} [CommRing R] [CommRing R']
    {σ : R →+* R'} {σ' : R' →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R' P] [AddCommMonoid Q]
    [Module R' Q] [AddCommMonoid T] [Module R' T] (e : M ≃ₛₗ[σ] P) (e' : N ≃ₛₗ[σ] Q)
    (f : P ⊗[R'] Q ≃ₗ[R'] T) : M ⊗[R] N ≃ₛₗ[σ] T :=
  (TensorProduct.congr e e').trans f

private theorem tensorEquiv_tmul {R R' M N P Q T : Type*} [CommRing R] [CommRing R']
    {σ : R →+* R'} {σ' : R' →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R' P] [AddCommMonoid Q]
    [Module R' Q] [AddCommMonoid T] [Module R' T] (e : M ≃ₛₗ[σ] P) (e' : N ≃ₛₗ[σ] Q)
    (f : P ⊗[R'] Q ≃ₗ[R'] T) (x : M) (y : N) :
    tensorEquiv e e' f (x ⊗ₜ y) = f (e x ⊗ₜ e' y) := by
  simp [tensorEquiv]

/-- `A → W(A) ⧸ p` as a semilinear isomorphism. -/
private noncomputable def toQuotientSpanEquiv (A : PerfAlg.{u} p) :
    A.obj ≃ₛₗ[A.toQuotientSpan] 𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)} :=
  .ofBijective { toFun := A.toQuotientSpan, map_add' := map_add _, map_smul' := map_mul _ }
    A.bijective_toQuotientSpan

section Line

variable (c : (demazureResolution p n μ).obj A) {Λ : WittLattice n A}
  (h : c.val (univ.sup μ) = Λ)

/-- The determinant of the `i`-th graded piece, as a first tensor power. -/
private noncomputable def gradedDetPowEquiv (i : ℕ) :
    (tensorPow (demazureGradedDet p μ i) 1).value c ≃ₛₗ[A.toQuotientSpan]
      (chainFiltration c h).toFiltration.detSubquotient ((chainFiltration c h).smul_le i) :=
  let e : (tensorPow (demazureGradedDet p μ i) 1).value c ≃ₗ[A.obj]
      (demazureGradedDet p μ i).value c := TensorProduct.rid A.obj _
  e.trans (gradedDetEquiv c h i)

private theorem gradedDetPowEquiv_pow (i : ℕ) (y : (demazureGradedDet p μ i).value c) :
    gradedDetPowEquiv c h i (PointModule.pow y 1) = gradedDetEquiv c h i y := by
  refine congrArg (gradedDetEquiv c h i) ?_
  rw [PointModule.pow_succ, PointModule.pow_zero]
  exact one_smul A.obj y

private theorem exists_pow_one_eq (i : ℕ) (z : (tensorPow (demazureGradedDet p μ i) 1).value c) :
    ∃ y : (demazureGradedDet p μ i).value c, z = PointModule.pow y 1 := by
  obtain ⟨y, rfl⟩ := (TensorProduct.rid A.obj ((demazureGradedDet p μ i).value c)).symm.surjective z
  refine ⟨y, ?_⟩
  rw [PointModule.pow_succ, PointModule.pow_zero]
  rfl

/-- The step from `m` to `m + 1` graded pieces in `TauCeti.AffineGrassmannian.chainDetLineEquiv`. -/
private noncomputable def succEquiv (m : ℕ)
    (e : (demazureDetPow p μ (fun _ ↦ 1) m).value c ≃ₛₗ[A.toQuotientSpan]
      (chainFiltration c h).toFiltration.detLine m) :
    (demazureDetPow p μ (fun _ ↦ 1) (m + 1)).value c ≃ₛₗ[A.toQuotientSpan]
      (chainFiltration c h).toFiltration.detLine (m + 1) :=
  let e' : (demazureDetPow p μ (fun _ ↦ 1) (m + 1)).value c ≃ₗ[A.obj]
    (demazureDetPow p μ (fun _ ↦ 1) m).value c ⊗[A.obj]
      (tensorPow (demazureGradedDet p μ m) 1).value c := .refl _ _
  e'.trans (tensorEquiv e (gradedDetPowEquiv c h m)
    ((chainFiltration c h).toFiltration.detLineSuccEquiv m))

/-- **The determinant line of a chain.** Let `c` be a point of the Demazure resolution of type `μ`
with last lattice `Λ`. The product of the determinants of the first `m` graded pieces
`c i ⧸ c (i + 1)` is the determinant line of the first `m` steps of the filtration of `W(A)ⁿ ⧸ Λ`
given by `c`, by an isomorphism which is semilinear over `A ≃ W(A) ⧸ p`. For `m = sup μ` the latter
is the determinant line of the filtration. -/
noncomputable def chainDetLineEquiv (m : ℕ) :
    (demazureDetPow p μ (fun _ ↦ 1) m).value c ≃ₛₗ[A.toQuotientSpan]
      (chainFiltration c h).toFiltration.detLine m :=
  Nat.rec (motive := fun m ↦ (demazureDetPow p μ (fun _ ↦ 1) m).value c
    ≃ₛₗ[A.toQuotientSpan] (chainFiltration c h).toFiltration.detLine m)
    ((toQuotientSpanEquiv A).trans (PiTensorProduct.isEmptyEquiv (Fin 0)).symm)
    (fun m e ↦ succEquiv c h m e) m

private theorem chainDetLineEquiv_zero_apply (a : A.obj) :
    chainDetLineEquiv c h 0 a = A.toQuotientSpan a • PiTensorProduct.tprod _ isEmptyElim :=
  PiTensorProduct.isEmptyEquiv_symm_apply (Fin 0) (A.toQuotientSpan a)

private theorem chainDetLineEquiv_succ_tmul (m : ℕ)
    (x : (demazureDetPow p μ (fun _ ↦ 1) m).value c) (y : (demazureGradedDet p μ m).value c) :
    chainDetLineEquiv c h (m + 1) (x ⊗ₜ[A.obj] PointModule.pow y 1 :
        (demazureDetPow p μ (fun _ ↦ 1) m).value c ⊗[A.obj]
          (tensorPow (demazureGradedDet p μ m) 1).value c) =
      (chainFiltration c h).toFiltration.detLineSuccEquiv m
        (chainDetLineEquiv c h m x ⊗ₜ gradedDetEquiv c h m y) :=
  (tensorEquiv_tmul _ _ _ x _).trans (by rw [gradedDetPowEquiv_pow]; rfl)

end Line

/-! ### Base change -/

/-- The base change of the determinant of a subquotient `N a ⧸ N b`, on wedges. -/
private theorem coe_detSubquotientBaseChangeEquiv_one_tmul {R R' : Type*} [CommRing R]
    [CommRing R'] {I : Ideal R} {J : Ideal R'} {M M' : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R' M'] {F : I.Filtration M} {G : J.Filtration M'}
    [F.HasFiniteProjectiveGradedPieces] [G.HasFiniteProjectiveGradedPieces] [Algebra R R']
    [Algebra (R ⧸ I) (R' ⧸ J)] [IsScalarTower R (R ⧸ I) (R' ⧸ J)] {e : R' ⊗[R] M ≃ₗ[R'] M'}
    {a b r : ℕ} (hinj : Function.Injective ((F.N a).subtype.lTensor R'))
    (ha : ((F.N a).baseChange R').map e.toLinearMap = G.N a)
    (hb : ((F.N b).baseChange R').map e.toLinearMap = G.N b) (hF : I • F.N a ≤ F.N b)
    (hG : J • G.N a ≤ G.N b) {v : Fin r → F.ReducedSubquotient a b} {x : F.detSubquotient hF}
    (hx : x.val = ExteriorAlgebra.ιMulti _ r v) :
    (Ideal.Filtration.detSubquotientBaseChangeEquiv e hinj ha hb hF hG (1 ⊗ₜ x)).val =
      ExteriorAlgebra.ιMulti _ r fun k ↦
        Ideal.Filtration.reducedSubquotientBaseChangeEquiv e hinj ha hb (1 ⊗ₜ v k) := by
  have := Ideal.Filtration.projective_reducedSubquotient hF
  have := Ideal.Filtration.projective_reducedSubquotient hG
  rw [Ideal.Filtration.detSubquotientBaseChangeEquiv_apply,
    LinearEquiv.coe_projectiveDeterminantCongr_apply, coe_projectiveDeterminantBaseChangeEquiv_tmul,
    hx, ExteriorAlgebra.baseChangeEquiv_tmul_ιMulti, one_smul, ExteriorAlgebra.map_apply_ιMulti]
  rfl

section BaseChange

variable (f : A ⟶ B) {c : (demazureResolution p n μ).obj A} {c' : (demazureResolution p n μ).obj B}
  (hc : (demazureResolution p n μ).map f c = c') {Λ : WittLattice n A} {Λ' : WittLattice n B}
  (h : c.val (univ.sup μ) = Λ) (h' : c'.val (univ.sup μ) = Λ')
  [Algebra (WittVector p A.obj) (WittVector p B.obj)]
  {e : WittVector p B.obj ⊗[WittVector p A.obj] RelQuotient (standard _ _ _) Λ
    ≃ₗ[WittVector p B.obj] RelQuotient (standard _ _ _) Λ'}
  (he : IsRelQuotientBaseChange (WittVector.map f.hom.hom) e)

include hc he in
/-- The steps of the filtration given by the base change of a chain are the base changes of those of
the filtration given by the chain. -/
theorem map_baseChange_chainFiltration_N (i : ℕ) :
    (((chainFiltration c h).N i).baseChange (𝕎 B.obj)).map e.toLinearMap =
      (chainFiltration c' h').N i :=
  map_baseChange_demazureChainEquiv_N _ _ _ _ he _ _ (fun i ↦ by subst hc; rfl) i

/-- The base change of the steps of the filtration of a chain is injective. -/
private theorem lTensor_subtype_N_injective (i : ℕ) :
    Function.Injective (((chainFiltration c h).N i).subtype.lTensor (𝕎 B.obj)) :=
  (chainFiltration c h).lTensor_subtype_N_injective
    WittVector.lTensor_subtype_span_p_injective_of_isReduced i

variable (halg : algebraMap (WittVector p A.obj) (WittVector p B.obj) = WittVector.map f.hom.hom)
  [Algebra (WittVector p A.obj ⧸ Ideal.span {(p : WittVector p A.obj)})
    (WittVector p B.obj ⧸ Ideal.span {(p : WittVector p B.obj)})]
  [IsScalarTower (WittVector p A.obj) (WittVector p A.obj ⧸ Ideal.span {(p : WittVector p A.obj)})
    (WittVector p B.obj ⧸ Ideal.span {(p : WittVector p B.obj)})]

include hc he in
private theorem gradedEquiv_restrict (i : ℕ) (y : (demazureGraded p μ i).value c) :
    gradedEquiv c' h' i ((demazureGraded p μ i).restrict f hc y) =
      Ideal.Filtration.reducedSubquotientBaseChangeEquiv e (lTensor_subtype_N_injective h i)
        (map_baseChange_chainFiltration_N f hc h h' he i)
        (map_baseChange_chainFiltration_N f hc h h' he (i + 1)) (1 ⊗ₜ gradedEquiv c h i y) := by
  obtain ⟨x, rfl⟩ := demazureGradedLatticeMk_surjective i c y
  rw [restrict_demazureGradedLatticeMk, gradedEquiv_demazureGradedLatticeMk,
    gradedEquiv_demazureGradedLatticeMk,
    Ideal.Filtration.reducedSubquotientBaseChangeEquiv_tmul]
  exact congrArg (fun z ↦ 1 ⊗ₜ Submodule.Quotient.mk z)
    (Subtype.ext (isRelQuotientBaseChange_iff.mp he _ _ rfl).symm)

include halg he in
private theorem gradedDetEquiv_restrict (i : ℕ) (y : (demazureGradedDet p μ i).value c) :
    gradedDetEquiv c' h' i ((demazureGradedDet p μ i).restrict f hc y) =
      Ideal.Filtration.detSubquotientBaseChangeEquiv e (lTensor_subtype_N_injective h i)
        (map_baseChange_chainFiltration_N f hc h h' he i)
        (map_baseChange_chainFiltration_N f hc h h' he (i + 1))
        ((chainFiltration c h).smul_le i) ((chainFiltration c' h').smul_le i)
        (1 ⊗ₜ gradedDetEquiv c h i y) := by
  let M : Type u := ⋀[A.obj]^#{j | i < μ j} ((demazureGraded p μ i).value c)
  let bc := Ideal.Filtration.detSubquotientBaseChangeEquiv e (lTensor_subtype_N_injective h i)
    (map_baseChange_chainFiltration_N f hc h h' he i)
    (map_baseChange_chainFiltration_N f hc h h' he (i + 1))
    ((chainFiltration c h).smul_le i) ((chainFiltration c' h').smul_le i)
  let σ := B.toQuotientSpan.comp f.hom.hom
  -- Both sides are semilinear in `y`, so it suffices to compare them on wedges.
  let F : M →ₛₗ[σ] (chainFiltration c' h').toFiltration.detSubquotient
      ((chainFiltration c' h').smul_le i) :=
    { toFun y := gradedDetEquiv c' h' i ((demazureGradedDet p μ i).restrict f hc y)
      map_add' y z := (congrArg _ (map_add ((demazureGradedDet p μ i).restrict f hc).hom y z)).trans
        (map_add (gradedDetEquiv c' h' i) _ _)
      map_smul' a y := (congrArg _ ((demazureGradedDet p μ i).restrict_smul f hc a y)).trans
        (map_smulₛₗ (gradedDetEquiv c' h' i) _ _) }
  let G : M →ₛₗ[σ] (chainFiltration c' h').toFiltration.detSubquotient
      ((chainFiltration c' h').smul_le i) :=
    { toFun y := bc (1 ⊗ₜ gradedDetEquiv c h i y)
      map_add' y z := by
        rw [← map_add, ← tmul_add]
        exact congrArg (fun z ↦ bc (1 ⊗ₜ z)) (map_add (gradedDetEquiv c h i) y z)
      map_smul' a y := by
        rw [RingHom.comp_apply, ← PerfAlg.algebraMap_toQuotientSpan f halg, ← map_smul, smul_tmul',
          smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one, smul_tmul]
        exact congrArg (fun z ↦ bc (1 ⊗ₜ z)) (map_smulₛₗ (gradedDetEquiv c h i) a y) }
  suffices F = G from LinearMap.congr_fun this y
  refine LinearMap.ext_on_range (exteriorPower.ιMulti_span A.obj _ _) fun v ↦ Subtype.ext ?_
  refine (congrArg (fun z ↦ (gradedDetEquiv c' h' i z).val)
    (PointModule.restrict_exteriorPower_mk _ f hc v)).trans
      ((coe_gradedDetEquiv_mk c' h' i _).trans (Eq.trans ?_
        (coe_detSubquotientBaseChangeEquiv_one_tmul _ _ _ _ _
          (coe_gradedDetEquiv_mk c h i v)).symm))
  exact congrArg _ (funext fun k ↦ gradedEquiv_restrict f hc h h' he i (v k))

include halg he in
/-- **The determinant line of a chain commutes with base change.** The transition map of the product
of the determinants of the graded pieces along `f : A ⟶ B` is the base change along
`W(A) ⧸ p → W(B) ⧸ p` of the determinant line of the filtration given by the chain. -/
theorem chainDetLineEquiv_restrict (m : ℕ) (x : (demazureDetPow p μ (fun _ ↦ 1) m).value c) :
    chainDetLineEquiv c' h' m ((demazureDetPow p μ (fun _ ↦ 1) m).restrict f hc x) =
      Ideal.Filtration.detLineBaseChangeEquiv e
        (fun i _ ↦ map_baseChange_chainFiltration_N f hc h h' he i)
        (fun i _ ↦ (chainFiltration c h).lTensor_subtype_N_injective
          WittVector.lTensor_subtype_span_p_injective_of_isReduced i)
        (1 ⊗ₜ chainDetLineEquiv c h m x) := by
  induction m with
  | zero =>
    -- The line of no steps is spanned by the empty tensor.
    have key (a : A.obj) : (B.toQuotientSpan (f.hom.hom a) • PiTensorProduct.tprod _ isEmptyElim :
        (chainFiltration c' h').toFiltration.detLine 0) =
        Ideal.Filtration.detLineBaseChangeEquiv (G := (chainFiltration c' h').toFiltration) e
          (fun i _ ↦ map_baseChange_chainFiltration_N f hc h h' he i)
          (fun i _ ↦ lTensor_subtype_N_injective h i)
          (1 ⊗ₜ (A.toQuotientSpan a • PiTensorProduct.tprod _ isEmptyElim)) := by
      rw [← PerfAlg.algebraMap_toQuotientSpan f halg, tmul_smul, ← algebraMap_smul
        (𝕎 B.obj ⧸ Ideal.span {(p : 𝕎 B.obj)}) (A.toQuotientSpan a) (1 ⊗ₜ _), map_smul,
        Ideal.Filtration.detLineBaseChangeEquiv_tmul_tprod, one_smul]
      exact congrArg _ (congrArg _ (Subsingleton.elim _ _))
    refine ((congrArg _ (PointModule.restrict_unit f hc x)).trans
      (chainDetLineEquiv_zero_apply c' h' _)).trans ((key x).trans (congrArg
        (fun z ↦ Ideal.Filtration.detLineBaseChangeEquiv e _ _ (1 ⊗ₜ z))
          (chainDetLineEquiv_zero_apply c h x)).symm)
  | succ m ih =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      refine (congrArg _ (map_add ((demazureDetPow p μ (fun _ ↦ 1) (m + 1)).restrict f hc).hom
        x y)).trans ((map_add (chainDetLineEquiv c' h' (m + 1)) _ _).trans ?_)
      refine (congrArg₂ (· + ·) hx hy).trans ?_
      rw [← map_add, ← tmul_add]
      exact congrArg (fun z ↦ Ideal.Filtration.detLineBaseChangeEquiv e _ _ (1 ⊗ₜ z))
        (map_add (chainDetLineEquiv c h (m + 1)) x y).symm
    | tmul x z =>
      obtain ⟨y, rfl⟩ := exists_pow_one_eq c m z
      have hr := (PointModule.restrict_tmul (demazureDetPow p μ (fun _ ↦ 1) m)
        (tensorPow (demazureGradedDet p μ m) 1) f hc x (PointModule.pow y 1)).trans
          (congrArg _ (PointModule.restrict_pow (demazureGradedDet p μ m) f hc y 1))
      refine (congrArg (chainDetLineEquiv c' h' (m + 1)) hr).trans ?_
      refine (chainDetLineEquiv_succ_tmul c' h' m _ _).trans ?_
      refine Eq.trans ?_ (congrArg (fun z ↦ Ideal.Filtration.detLineBaseChangeEquiv e _ _ (1 ⊗ₜ z))
          (chainDetLineEquiv_succ_tmul c h m x y)).symm
      refine Eq.trans ?_ (Ideal.Filtration.detLineSuccEquiv_baseChange e _ _ _ _)
      exact congrArg₂ (fun a b ↦ (chainFiltration c' h').toFiltration.detLineSuccEquiv m (a ⊗ₜ b))
        (ih x) (gradedDetEquiv_restrict f hc h h' he halg m y)

end BaseChange

end TauCeti.AffineGrassmannian
