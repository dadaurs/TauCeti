/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Filtration.BaseChange.Defs
public import TauCeti.RingTheory.Filtration.Demazure.DeterminantLine
public import TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Basic
import TauCeti.RingTheory.Filtration.DeterminantLine.Adic.BaseChange

/-!
# The determinant line of a filtration at an algebra with maximal extended ideal

Let `F` be an `I`-filtration of an `A`-module `M` with finite projective graded pieces over `A ⧸ I`,
with `F.N 0 = M` and `F.N h = 0`. Let `A'` be a commutative `A`-algebra such that `I A'` is a
maximal ideal and `Tor₁^A(A', A ⧸ I) = 0`. The base change to `A'` of the determinant line of `F` is
the determinant line of the filtration of `A' ⊗[A] M` by the base-changed steps, and this is the
determinant of the `I A'`-adic graded module of `A' ⊗[A] M`. So there is an isomorphism

`(A' ⧸ I A') ⊗[A ⧸ I] det F ≃ det (gr (A' ⊗[A] M))`

(`Ideal.Filtration.detLineBaseChangeAdicEquiv`) whose target does not depend on `F`. In this way the
determinant lines of any two filtrations of `M` can be compared at every such algebra `A'`. The main
example is `A = W(R)` for a perfect ring `R`, `I = (p)` and `A' = W(K)` for the maps from `R` to
perfect fields `K`.

The isomorphisms are compatible with refinement of filtrations and with change of `A` and `A'`. For
the second, let `B` be another `A`-algebra, and let `D` be an algebra over `A'` and `B`, flat over
`A'`. Then the isomorphism for `D` and the base change of `F` to `B` is obtained from the
isomorphism for `A'` and `F` by an injective semilinear map of the determinants of the adic graded
modules, which does not depend on `F` (`Ideal.Filtration.exists_adicDet_semilinearMap`).

## Main definitions

* `Ideal.Filtration.detLineBaseChangeAdicEquiv`,
  `Ideal.DemazureFiltration.detLineBaseChangeAdicEquiv`: the base change to `A'` of the determinant
  line as the determinant of the `I A'`-adic graded module.

## Main results

* `Ideal.Filtration.detLineBaseChangeAdicEquiv_detLineRefineOfEqZero`: compatibility with
  refinement.
* `Ideal.Filtration.exists_adicDet_semilinearMap`: compatibility with change of rings.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), 8.8.
-/

public section

open Function Module TauCeti TensorProduct

namespace Ideal

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  {A' : Type*} [CommRing A'] [Algebra A A'] [(I.map (algebraMap A A')).IsMaximal]
  (hI : Injective (I.subtype.lTensor A'))

namespace Filtration

section

variable {F : I.Filtration M} [F.HasFiniteProjectiveGradedPieces] {h : ℕ} (h₀ : F.N 0 = ⊤)
  (hh : F.N h = ⊥)

/-- **The determinant line at an algebra.** Let `F` be a filtration of `M`, from `M` to `0`, with
finite projective graded pieces over `A ⧸ I`, and `A'` an `A`-algebra for which `I A'` is maximal
and `A' ⊗[A] I → A' ⊗[A] A` is injective. The base change to `A'` of the determinant line of `F` is
the determinant of the `I A'`-adic graded module of `A' ⊗[A] M`. -/
noncomputable def detLineBaseChangeAdicEquiv :
    (A' ⧸ I.map (algebraMap A A')) ⊗[A ⧸ I] F.detLine h ≃ₗ[A' ⧸ I.map (algebraMap A A')]
      (I.map (algebraMap A A')).AdicDet (A' ⊗[A] M) :=
  haveI := hasFiniteProjectiveGradedPieces_baseChange hI h₀
  detLineBaseChangeEquiv (G := F.baseChange A') (.refl A' _) (fun _ _ ↦ by simp)
      (fun i _ ↦ HasFiniteProjectiveGradedPieces.lTensor_subtype_N_injective hI h₀ i) ≪≫ₗ
    (F.baseChange A').detLineAdicEquiv (by simp [h₀]) (by simp [hh])

/-- The element of the determinant of the `I A'`-adic graded module attached to `x` is semilinear in
`x`. -/
theorem detLineBaseChangeAdicEquiv_one_tmul_smul (c : A ⧸ I) (x : F.detLine h) :
    detLineBaseChangeAdicEquiv hI h₀ hh (1 ⊗ₜ (c • x)) =
      algebraMap (A ⧸ I) (A' ⧸ I.map (algebraMap A A')) c •
        detLineBaseChangeAdicEquiv hI h₀ hh (1 ⊗ₜ x) := by
  rw [tmul_smul, ← algebraMap_smul (A' ⧸ I.map (algebraMap A A')) c, map_smul]

/-- `Ideal.Filtration.detLineBaseChangeAdicEquiv` can be computed with any filtration `G` of a
module `M' ≃ A' ⊗[A] M` whose steps are the base changes of those of `F`. -/
theorem detLineAdicEquiv_detLineBaseChangeEquiv {M' : Type*} [AddCommGroup M'] [Module A' M']
    (e : A' ⊗[A] M ≃ₗ[A'] M') {G : (I.map (algebraMap A A')).Filtration M'}
    [G.HasFiniteProjectiveGradedPieces]
    (hG : ∀ i ≤ h, ((F.N i).baseChange A').map e.toLinearMap = G.N i)
    (x : (A' ⧸ I.map (algebraMap A A')) ⊗[A ⧸ I] F.detLine h) :
    G.detLineAdicEquiv (h := h) (by simp [← hG 0 h.zero_le, h₀]) (by simp [← hG h le_rfl, hh])
        (detLineBaseChangeEquiv e hG
          (fun i _ ↦ HasFiniteProjectiveGradedPieces.lTensor_subtype_N_injective hI h₀ i) x) =
      (I.map (algebraMap A A')).adicDetCongr e (detLineBaseChangeAdicEquiv hI h₀ hh x) := by
  have := hasFiniteProjectiveGradedPieces_baseChange hI h₀
  have hinj (i : ℕ) (_ : i < h) : Injective ((F.N i).subtype.lTensor A') :=
    HasFiniteProjectiveGradedPieces.lTensor_subtype_N_injective hI h₀ i
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r x =>
    rw [tmul_eq_smul_one_tmul]
    simp only [map_smul]
    rw [detLineBaseChangeAdicEquiv, LinearEquiv.trans_apply,
      ← detLineAdicEquiv_detLineCongr e (G := G) _ _ (by simpa using hG),
      detLineCongr_baseChange (.refl A' _) e (.refl A M) e (fun _ ↦ rfl) (F₁ := F) (by simp) _
        hinj _ hinj hG, detLineCongr_refl, LinearEquiv.refl_apply]

/-- **Invariance under refinement.** If the first `h` steps of `F` are the steps
`0 = s 0 ≤ s 1 ≤ ⋯ ≤ s h` of `G`, the identification of the determinant lines of `F` and `G` by
`Ideal.Filtration.detLineRefineOfEqZero` commutes with the isomorphisms with the determinant of the
`I A'`-adic graded module. -/
theorem detLineBaseChangeAdicEquiv_detLineRefineOfEqZero {G : I.Filtration M}
    [G.HasFiniteProjectiveGradedPieces] {s : ℕ → ℕ} (hs : ∀ i < h, s i ≤ s (i + 1))
    (hs₀ : s 0 = 0) (hF : ∀ i ≤ h, F.N i = G.N (s i)) (x : F.detLine h) :
    detLineBaseChangeAdicEquiv (F := G) (h := s h) hI (by rw [← hs₀, ← hF 0 h.zero_le, h₀])
        (by rw [← hF h le_rfl, hh]) (1 ⊗ₜ detLineRefineOfEqZero hs hF hs₀ x) =
      detLineBaseChangeAdicEquiv hI h₀ hh (1 ⊗ₜ x) := by
  have hG₀ : G.N 0 = ⊤ := by rw [← hs₀, ← hF 0 h.zero_le, h₀]
  have := hasFiniteProjectiveGradedPieces_baseChange hI h₀
  have := hasFiniteProjectiveGradedPieces_baseChange (F := G) hI hG₀
  have hF' (i : ℕ) (hi : i ≤ h) : (F.baseChange A').N i = (G.baseChange A').N (s i) := by
    simp [hF i hi]
  rw [detLineBaseChangeAdicEquiv, detLineBaseChangeAdicEquiv, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, ← detLineRefineOfEqZero_baseChange _ hs hF hF' hs₀]
  exact detLineAdicEquiv_detLineRefineOfEqZero _ _ hs hs₀ hF' _

end

/-! ### Change of rings -/

section Tower

variable {B : Type*} [CommRing B] [Algebra A B] {J : Ideal B} [Algebra (A ⧸ I) (B ⧸ J)]
  [IsScalarTower A (A ⧸ I) (B ⧸ J)] {M' : Type*} [AddCommGroup M'] [Module B M']
  {D : Type*} [CommRing D] [Algebra A D] [Algebra B D] [IsScalarTower A B D] [Algebra A' D]
  [IsScalarTower A A' D] [Module.Flat A' D] [(J.map (algebraMap B D)).IsMaximal]
  [Algebra (A' ⧸ I.map (algebraMap A A')) (D ⧸ J.map (algebraMap B D))]
  [IsScalarTower A' (A' ⧸ I.map (algebraMap A A')) (D ⧸ J.map (algebraMap B D))]

/-- The change of rings, for a given isomorphism `e' : D ⊗[A'] (A' ⊗[A] M) ≃ D ⊗[B] M'` that is
compatible with `e : B ⊗[A] M ≃ M'`. -/
private theorem detLineBaseChangeAdicEquiv_tmul_detLineBaseChangeEquiv
    (hJ : J.map (algebraMap B D) = (I.map (algebraMap A A')).map (algebraMap A' D))
    (e : B ⊗[A] M ≃ₗ[B] M') (hD : Injective (J.subtype.lTensor D))
    (e' : D ⊗[A'] (A' ⊗[A] M) ≃ₗ[D] D ⊗[B] M')
    (he : ∀ m : M, e' (1 ⊗ₜ (1 ⊗ₜ m)) = 1 ⊗ₜ e (1 ⊗ₜ m)) {F : I.Filtration M}
    [F.HasFiniteProjectiveGradedPieces] {h : ℕ} (h₀ : F.N 0 = ⊤) (hh : F.N h = ⊥)
    {G : J.Filtration M'} [G.HasFiniteProjectiveGradedPieces]
    (hinj : ∀ i < h, Injective ((F.N i).subtype.lTensor B))
    (hG : ∀ i ≤ h, ((F.N i).baseChange B).map e.toLinearMap = G.N i) (x : F.detLine h) :
    detLineBaseChangeAdicEquiv (F := G) (h := h) hD (by simp [← hG 0 h.zero_le, h₀])
        (by simp [← hG h le_rfl, hh]) (1 ⊗ₜ detLineBaseChangeEquiv e hG hinj (1 ⊗ₜ x)) =
      adicDetBaseChangeEquiv hJ e' (1 ⊗ₜ detLineBaseChangeAdicEquiv hI h₀ hh (1 ⊗ₜ x)) := by
  let : Algebra (A ⧸ I) (D ⧸ J.map (algebraMap B D)) := Algebra.compHom _
    ((algebraMap (B ⧸ J) (D ⧸ J.map (algebraMap B D))).comp (algebraMap (A ⧸ I) (B ⧸ J)))
  have : IsScalarTower (A ⧸ I) (B ⧸ J) (D ⧸ J.map (algebraMap B D)) := .of_algebraMap_eq' rfl
  have : IsScalarTower A (B ⧸ J) (D ⧸ J.map (algebraMap B D)) := .to₁₃₄ A B _ _
  have : IsScalarTower A (A ⧸ I) (D ⧸ J.map (algebraMap B D)) := .to₁₂₄ A _ (B ⧸ J) _
  have := hasFiniteProjectiveGradedPieces_baseChange hI h₀
  have := hasFiniteProjectiveGradedPieces_baseChange (F := G) hD
    (by simp [← hG 0 h.zero_le, h₀])
  -- Both sides are computed by the isomorphism `e''` of `D ⊗[A] M` with `D ⊗[B] M'`.
  let e'' : D ⊗[A] M ≃ₗ[D] D ⊗[B] M' :=
    (AlgebraTensorModule.cancelBaseChange A A' D D M).symm ≪≫ₗ e'
  have hG' (i : ℕ) (hi : i ≤ h) : (((F.baseChange A').N i).baseChange D).map e'.toLinearMap =
      (G.baseChange D).N i := by
    have h₁ := Submodule.map_baseChange_baseChange (LinearEquiv.refl A' (A' ⊗[A] M)).toLinearMap
      e'.toLinearMap e''.toLinearMap (by simp [e'']) (F.N i)
    have h₂ := Submodule.map_baseChange_baseChange e.toLinearMap
      (LinearEquiv.refl D (D ⊗[B] M')).toLinearMap e''.toLinearMap (by simp [e'', he]) (F.N i)
    rw [baseChange_N, baseChange_N, ← hG i hi]
    simpa using h₁.trans h₂.symm
  rw [detLineBaseChangeAdicEquiv, detLineBaseChangeAdicEquiv, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, ← detLineAdicEquiv_baseChange (F := F.baseChange A')
      (G := G.baseChange D) (h := h) hJ e' hG' (by simp [h₀]) (by simp [hh])]
  exact congrArg _ <| (detLineBaseChangeEquiv_trans (H := G.baseChange D) e (.refl D _) e''
    (by simp [e'', he]) _ _ _ _ 1 x).trans (detLineBaseChangeEquiv_trans (H := G.baseChange D)
      (.refl A' _) e' e'' (by simp [e'']) _ _ _ _ 1 x).symm

/-- **Change of rings.** Let `B` be an `A`-algebra, `J = I B` and `M' ≃ B ⊗[A] M`. Let `D` be an
algebra over `B` and over `A'`, flat over `A'`, such that `J D` is maximal. There is an injective
semilinear map from the determinant of the `I A'`-adic graded module of `A' ⊗[A] M` to that of the
`J D`-adic graded module of `D ⊗[B] M'` with the following property: for every filtration `F` of
`M`, from `M` to `0`, with base change `G` to `M'`, it carries the element attached at `A'` to an
element `x` of the determinant line of `F` to the element attached at `D` to the image of `x` in the
determinant line of `G`. -/
theorem exists_adicDet_semilinearMap (hJ : J = I.map (algebraMap A B)) (e : B ⊗[A] M ≃ₗ[B] M')
    (hD : Injective (J.subtype.lTensor D)) :
    ∃ Φ : (I.map (algebraMap A A')).AdicDet (A' ⊗[A] M) →ₛₗ[algebraMap
        (A' ⧸ I.map (algebraMap A A')) (D ⧸ J.map (algebraMap B D))]
        (J.map (algebraMap B D)).AdicDet (D ⊗[B] M'), Injective Φ ∧
      ∀ {F : I.Filtration M} [F.HasFiniteProjectiveGradedPieces] {h : ℕ} (h₀ : F.N 0 = ⊤)
        (hh : F.N h = ⊥) {G : J.Filtration M'} [G.HasFiniteProjectiveGradedPieces]
        (hinj : ∀ i < h, Injective ((F.N i).subtype.lTensor B))
        (hG : ∀ i ≤ h, ((F.N i).baseChange B).map e.toLinearMap = G.N i) (x : F.detLine h),
        detLineBaseChangeAdicEquiv (F := G) (h := h) hD (by simp [← hG 0 h.zero_le, h₀])
            (by simp [← hG h le_rfl, hh]) (1 ⊗ₜ detLineBaseChangeEquiv e hG hinj (1 ⊗ₜ x)) =
          Φ (detLineBaseChangeAdicEquiv hI h₀ hh (1 ⊗ₜ x)) := by
  have hJ' : J.map (algebraMap B D) = (I.map (algebraMap A A')).map (algebraMap A' D) := by
    rw [hJ, Ideal.map_map, Ideal.map_map, ← IsScalarTower.algebraMap_eq,
      ← IsScalarTower.algebraMap_eq]
  let e' : D ⊗[A'] (A' ⊗[A] M) ≃ₗ[D] D ⊗[B] M' :=
    AlgebraTensorModule.cancelBaseChange A A' D D M ≪≫ₗ
      (AlgebraTensorModule.cancelBaseChange A B D D M).symm ≪≫ₗ e.baseChange B D _ _
  refine ⟨
    { toFun x := adicDetBaseChangeEquiv hJ' e' (1 ⊗ₜ x)
      map_add' x y := by rw [tmul_add, map_add]
      map_smul' r x := by
        rw [tmul_smul, ← algebraMap_smul (D ⧸ J.map (algebraMap B D)) r, map_smul] },
    adicDetBaseChangeEquiv_one_tmul_injective hJ' e', ?_⟩
  exact fun h₀ hh _ _ hinj hG x ↦ detLineBaseChangeAdicEquiv_tmul_detLineBaseChangeEquiv hI
    hJ' e hD e' (by simp [e']) h₀ hh hinj hG x

end Tower

end Filtration

namespace DemazureFiltration

variable {ι : Type*} [Fintype ι] {μ : ι → ℕ} (F : I.DemazureFiltration μ M)

/-- The determinant line of a Demazure filtration of `M` at an `A`-algebra `A'` for which `I A'` is
maximal: its base change to `A'` is the determinant of the `I A'`-adic graded module of
`A' ⊗[A] M`. -/
noncomputable abbrev detLineBaseChangeAdicEquiv :
    (A' ⧸ I.map (algebraMap A A')) ⊗[A ⧸ I] F.detLine ≃ₗ[A' ⧸ I.map (algebraMap A A')]
      (I.map (algebraMap A A')).AdicDet (A' ⊗[A] M) :=
  Filtration.detLineBaseChangeAdicEquiv hI F.N_zero F.N_sup_eq_bot

/-- The determinant line at `A'` is given by the comparison
`Ideal.DemazureFiltration.detLineAdicEquiv` for the base change of the filtration to `A'`. -/
theorem detLineAdicEquiv_detLineBaseChangeEquiv
    (x : (A' ⧸ I.map (algebraMap A A')) ⊗[A ⧸ I] F.detLine) :
    (F.baseChange A' hI).detLineAdicEquiv (F.detLineBaseChangeEquiv A' hI x) =
      F.detLineBaseChangeAdicEquiv hI x := by
  rw [detLineBaseChangeEquiv_apply]
  exact (Filtration.detLineAdicEquiv_detLineBaseChangeEquiv hI F.N_zero F.N_sup_eq_bot
    (.refl A' _) (G := (F.baseChange A' hI).toFiltration) (by simp) x).trans (by simp)

end DemazureFiltration

end Ideal
