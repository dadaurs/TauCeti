/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.PluckerSections
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Sections.Gluing
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic

import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Projective
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.LineBundle
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RingTheory.Perfect.PointModule.Separation
import TauCeti.RingTheory.Perfect.PointModule.Transport

/-!
# Projective models of unions of Schubert bounds and of Demazure resolutions

By the theorem of Bhatt and Scholze, the Witt vector Schubert varieties are perfections of
projective schemes over `𝔽_p`, on which the determinant line is ample. The proof is by induction on
finite sets `S` of types, for the unions `Gr_S` (`TauCeti.AffineGrassmannian.wittTypeSubfunctor`)
of the Schubert bounds `Gr_{≤μ}`, `μ ∈ S`. This file states the conclusion for `Gr_S` as a property
`TauCeti.AffineGrassmannian.HasAmpleModel p n S`, and provides the two tools for the step from `S`
to `S ∪ {μ}`.

* The Demazure resolution of `Gr_{≤μ}` is represented by the perfection `Y` of a projective scheme.
  Let `L` be the line bundle on `Y` which corresponds to the determinant line. By
  `TauCeti.AffineGrassmannian.exists_isProjectiveOver_iso_demazureResolution_and_pow_eq_mul` some
  positive power of `L` is a product `A ⊗ M`, where `A` is ample and the sections of `M` which
  vanish outside the locus of exact type `μ` have no common zero on this locus. So the augmented
  base locus of `L` is contained in the complement of this locus. Here `L` is the product of the
  determinants of the graded pieces of the resolution, and some product of positive powers of these
  determinants is ample. The sections are products of Plücker coordinates of the graded pieces.
* A section over `Y` and a section over `Gr_S` of the same power of the determinant line, which
  agree where both are defined, come from `Gr_{S ∪ {μ}}`
  (`TauCeti.AffineGrassmannian.exists_section_insert_of_iso`).

## Main declarations

* `TauCeti.AffineGrassmannian.HasAmpleModel`: `Gr_S` is the perfection of a projective scheme with
  ample determinant line.
* `TauCeti.AffineGrassmannian.exists_isProjectiveOver_iso_demazureResolution_and_pow_eq_mul`: the
  model of the resolution.
* `TauCeti.AffineGrassmannian.exists_section_insert_of_iso`: gluing of sections.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 8.3, Proposition 8.6 and Lemma 8.9.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Finset

universe u

namespace TauCeti.AffineGrassmannian

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-! ### Ample models of unions of Schubert bounds -/

/-- **The conclusion of the projectivity theorem for `Gr_S`.** The union `Gr_S` of Schubert bounds
has an *ample model* if it is represented by the perfection of a projective `𝔽_p`-scheme, and the
restriction to `Gr_S` of the determinant line of the Witt vector affine Grassmannian corresponds to
an ample line bundle. -/
def HasAmpleModel (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Set (Fin n → ℕ)) : Prop :=
  ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of (Fp.{u} p)))) (_ : X.IsProjectiveOver (Fp.{u} p))
    (hX : (p : Γ(X, ⊤)) = 0)
    (e : (wittTypeSubfunctor.{u} p n S).toFunctor ≅ perfectPoints p (X.perfection p hX))
    (L : InvertibleSheaf (X.perfection p hX)),
    (LineBundleClass.mk L).IsAmple ∧
      Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p _).obj L.obj) ≅
        (PointModule.pullback (wittTypeι p n S)).obj (wittDetLine p n))

/-- Unfolds `TauCeti.AffineGrassmannian.HasAmpleModel`. -/
theorem hasAmpleModel_iff {S : Set (Fin n → ℕ)} :
    HasAmpleModel.{u} p n S ↔
      ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of (Fp.{u} p)))) (_ : X.IsProjectiveOver (Fp.{u} p))
        (hX : (p : Γ(X, ⊤)) = 0)
        (e : (wittTypeSubfunctor.{u} p n S).toFunctor ≅ perfectPoints p (X.perfection p hX))
        (L : InvertibleSheaf (X.perfection p hX)),
        (LineBundleClass.mk L).IsAmple ∧
          Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p _).obj L.obj) ≅
            (PointModule.pullback (wittTypeι p n S)).obj (wittDetLine p n)) :=
  Iff.rfl

/-! ### The determinant line on the resolution -/

variable {μ : Fin n → ℕ}

/-- Let line bundles `P i` on `Y` represent the determinants of the graded pieces of the Demazure
resolution, along a map `ψ` from the functor of points of `Y`. Then a line bundle of class
`∏ i < h, (P i) ^ a i` represents the corresponding product of powers of these determinants. -/
private theorem nonempty_iso_demazureDetPow {Y : Scheme.{u}}
    {ψ : perfectPoints p Y ⟶ demazureResolution p n μ} {P : ℕ → InvertibleSheaf Y}
    (hP : ∀ i, Nonempty ((pointModuleFunctor p Y).obj (P i).obj ≅
      (PointModule.pullback ψ).obj (demazureGradedDet p μ i))) (a : ℕ → ℕ) (h : ℕ)
    {L : InvertibleSheaf Y} (hL : LineBundleClass.mk L =
      ∏ i ∈ range h, LineBundleClass.mk (P i) ^ a i) :
    Nonempty ((pointModuleFunctor p Y).obj L.obj ≅
      (PointModule.pullback ψ).obj (demazureDetPow p μ a h)) := by
  have hP' (i : ℕ) : (P i).obj.IsQuasicoherent := (P i).isQuasicoherent_obj
  have hpow (i k : ℕ) := nonempty_pointModuleFunctor_tensorPow_iso (hP i) k
  induction h generalizing L with
  | zero =>
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp
      (hL.trans ((LineBundleClass.mk_objTensorPow (P 0) 0).trans (pow_zero _)).symm)
    rw [demazureDetPow_zero]
    exact (hpow 0 0).map fun e' ↦ (pointModuleFunctor p Y).mapIso e ≪≫ e'
  | succ h ih =>
    obtain ⟨L', hL'⟩ := LineBundleClass.mk_surjective
      (∏ i ∈ range h, LineBundleClass.mk (P i) ^ a i)
    have := L'.isQuasicoherent_obj
    have := ((P h).objTensorPow (a h)).isQuasicoherent_obj
    have h' : LineBundleClass.mk L = LineBundleClass.mk (L' ⊗ (P h).objTensorPow (a h)) := by
      rw [hL, prod_range_succ, LineBundleClass.mk_tensorObj, hL', LineBundleClass.mk_objTensorPow]
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp h'
    rw [demazureDetPow_succ]
    exact (nonempty_pointModuleFunctor_tensorObj_iso (ih hL') (hpow h (a h))).map fun e' ↦
      (pointModuleFunctor p Y).mapIso e ≪≫ e'

/-- Sections `v i` of the determinants of the graded pieces have a product of positive powers, a
section of `TauCeti.AffineGrassmannian.demazureDetPow` which vanishes at a point over a field
exactly when one of the `v i` does. -/
private theorem exists_section_demazureDetPow (v : ∀ i, (demazureGradedDet.{u} p μ i).sections)
    (a : ℕ → ℕ) (h : ℕ) (ha : ∀ i < h, 0 < a i) :
    ∃ s : (demazureDetPow.{u} p μ a h).sections, ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj)
      (c : (demazureResolution p n μ).obj K),
        PointModule.eval s c ≠ 0 ↔ ∀ i < h, PointModule.eval (v i) c ≠ 0 := by
  induction h with
  | zero =>
    rw [demazureDetPow_zero]
    refine ⟨PointModule.sectionPow (v 0) 0, fun K hK c ↦ iff_of_true ?_ (by simp)⟩
    have := hK.nontrivial
    exact ((PointModule.eval_sectionPow (v 0) 0 c).trans
      (PointModule.pow_zero _)).trans_ne (one_ne_zero (α := K.obj))
  | succ h ih =>
    obtain ⟨s, hs⟩ := ih fun i hi ↦ ha i (hi.trans h.lt_succ_self)
    rw [demazureDetPow_succ]
    refine ⟨PointModule.tensorSection s (PointModule.sectionPow (v h) (a h)), fun K hK c ↦ ?_⟩
    rw [Nat.forall_lt_succ_right, ← hs K hK c, PointModule.eval_tensorSection,
      PointModule.eval_sectionPow]
    refine ⟨fun h' ↦ ⟨fun h₀ ↦ h' ?_, fun h₀ ↦ h' ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
    · rw [h₀]
      exact TensorProduct.zero_tmul _ _
    · rw [h₀, PointModule.zero_pow (ha h h.lt_succ_self).ne']
      exact TensorProduct.tmul_zero _ _
    · let := hK.toField
      exact tmul_ne_zero h₁ (PointModule.pow_ne_zero hK h₂ _)

/-- **A projective model of the Demazure resolution with its determinant line.** The Demazure
resolution of `Gr_{≤μ}` is represented by the perfection `Y` of a projective `𝔽_p`-scheme. For the
line bundle `L` on `Y` which corresponds to the pullback of the determinant line, a power `L ^ N`,
`N > 0`, is the product of an ample line bundle `A` and a line bundle `M` with the following
property. For every point of `Y` over a perfect field whose lattice has exact type `μ`, there is a
section of `M` that does not vanish at this point, but vanishes at all points of `Y` over perfect
fields whose lattice does not have exact type `μ`. -/
theorem exists_isProjectiveOver_iso_demazureResolution_and_pow_eq_mul (p : ℕ) [Fact p.Prime]
    (μ : Fin n → ℕ) :
    ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of (Fp.{u} p)))) (_ : X.IsProjectiveOver (Fp.{u} p))
      (hX : (p : Γ(X, ⊤)) = 0) (e : demazureResolution p n μ ≅ perfectPoints p (X.perfection p hX))
      (L A M : InvertibleSheaf (X.perfection p hX)) (N : ℕ),
      Nonempty ((pointModuleFunctor p _).obj L.obj ≅
        (PointModule.pullback (e.inv ≫ demazureResolutionToEffective μ)).obj (wittDetLine p n)) ∧
      0 < N ∧ LineBundleClass.mk L ^ N = LineBundleClass.mk A * LineBundleClass.mk M ∧
      (LineBundleClass.mk A).IsAmple ∧
      ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (x : Spec K.obj ⟶ X.perfection p hX),
        HasExactType μ ((e.inv.app K x).val (univ.sup μ)) →
        ∃ v : ((pointModuleFunctor p _).obj M.obj).sections, PointModule.eval v x ≠ 0 ∧
          ∀ (K' : PerfAlg.{u} p) (_ : IsField K'.obj) (x' : Spec K'.obj ⟶ X.perfection p hX),
            ¬ HasExactType μ ((e.inv.app K' x').val (univ.sup μ)) → PointModule.eval v x' = 0 := by
  obtain ⟨X, _, _, hX, e, P, a, -, hP, hA⟩ := exists_isProjectiveOver_iso_demazureResolution.{u} p μ
  have hP' := fun i ↦ PointModule.nonempty_iso_pullback_inv e (hP i)
  -- With `N` larger than all `a i`, take `A = ∏ (P i) ^ a i` and `M = ∏ (P i) ^ (N - a i)`.
  let h := univ.sup μ
  let N := ∑ i ∈ range h, a i + 1
  have hN {i : ℕ} (hi : i < h) : a i < N :=
    Nat.lt_succ_of_le (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hi))
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective
    (∏ i ∈ range h, LineBundleClass.mk (P i) ^ (fun _ ↦ 1 : ℕ → ℕ) i)
  obtain ⟨A, hA'⟩ := LineBundleClass.mk_surjective (∏ i ∈ range h, LineBundleClass.mk (P i) ^ a i)
  obtain ⟨M, hM⟩ := LineBundleClass.mk_surjective
    (∏ i ∈ range h, LineBundleClass.mk (P i) ^ (fun i ↦ N - a i) i)
  obtain ⟨θ⟩ := nonempty_iso_demazureDetPow hP' (fun _ ↦ 1) h hL
  obtain ⟨φ⟩ := nonempty_iso_demazureDetPow hP' (fun i ↦ N - a i) h hM
  obtain ⟨θ'⟩ := nonempty_pullback_wittDetLine_iso.{u} (p := p) μ
  refine ⟨X, _, ‹_›, hX, e, L, A, M, N, ⟨θ ≪≫ (PointModule.pullback e.inv).mapIso θ'.symm⟩,
    Nat.succ_pos _, ?_, hA' ▸ hA, fun K hK x hx ↦ ?_⟩
  · rw [hL, hA', hM, ← prod_mul_distrib, ← prod_pow]
    refine prod_congr rfl fun i hi ↦ ?_
    rw [pow_one, ← pow_add, Nat.add_sub_cancel' (hN (mem_range.mp hi)).le]
  · obtain ⟨v, hv, hv'⟩ := exists_section_demazureGradedDet hK (e.inv.app K x) hx
    obtain ⟨s, hs⟩ := exists_section_demazureDetPow v (fun i ↦ N - a i) h
      fun i hi ↦ Nat.sub_pos_of_lt (hN hi)
    have hs' {K : PerfAlg.{u} p} (hK : IsField K.obj) (x : Spec K.obj ⟶ X.perfection p hX) :
        PointModule.eval (PointModule.mapSection φ.inv (PointModule.pullbackSection e.inv s)) x ≠
          0 ↔ ∀ i < h, PointModule.eval (v i) (e.inv.app K x) ≠ 0 := by
      rw [← hs K hK, PointModule.eval_mapSection, ← PointModule.eval_pullbackSection e.inv s x]
      exact map_ne_zero_iff _ (PointModule.bijective_appAt_hom φ.symm x).injective
    refine ⟨_, (hs' hK x).mpr fun i _ ↦ hv i, fun K' hK' x' hx' ↦ ?_⟩
    obtain ⟨i, hi, hi'⟩ := hv' K' hK' _ hx'
    exact not_not.mp fun h' ↦ (hs' hK' x').mp h' i hi hi'

/-! ### Gluing of sections in terms of a model -/

variable {S : Set (Fin n → ℕ)}

/-- If a chain and a point `Λ` of `Gr_S` have the same image in the effective lattices, then `Λ` is
the last lattice of the chain. -/
theorem demazureResolutionEnd_eq_of_map_eq {A : PerfAlg.{u} p}
    {c : (demazureResolution p n μ).obj A} {Λ : (wittTypeSubfunctor p n S).toFunctor.obj A}
    (h : (effectiveWittLatticeSubfunctor p n).toFunctor.map (𝟙 A)
      ((demazureResolutionToEffective μ).app A c) = (wittTypeι p n S).app A Λ) :
    (demazureResolutionEnd μ).app A c = Λ.val := by
  rw [← demazureResolutionToEffective_ι]
  exact congr((effectiveWittLatticeSubfunctor p n).ι.app A
    $((Functor.map_id_apply (effectiveWittLatticeSubfunctor p n).toFunctor _ _).symm.trans h))

/-- **Gluing of sections in terms of a model.** Let `F` be isomorphic to the Demazure resolution of
`Gr_{≤μ}`. A section `s` over `F` of a power of the determinant line and a section `t` over `Gr_S`
which agree at the points over perfect fields where both are defined come from a section over
`Gr_{S ∪ {μ}}`. -/
theorem exists_section_insert_of_iso {F : PerfAlg.{u} p ⥤ Type u} (e : demazureResolution p n μ ≅ F)
    {m : ℕ} (s : ((PointModule.pullback (e.inv ≫ demazureResolutionToEffective μ)).obj
      (tensorPow (wittDetLine p n) m)).sections) (t : (schubertDetPow.{u} p n S m).sections)
    (hst : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (x : F.obj K)
      (Λ : (wittTypeSubfunctor p n S).toFunctor.obj K)
      (h : (effectiveWittLatticeSubfunctor p n).toFunctor.map (𝟙 K)
        ((demazureResolutionToEffective μ).app K (e.inv.app K x)) = (wittTypeι p n S).app K Λ),
      (tensorPow (wittDetLine p n) m).restrict (𝟙 K) h (PointModule.eval s x) =
        PointModule.eval t Λ) :
    ∃ w : (schubertDetPow.{u} p n (insert μ S) m).sections,
      (∀ (A : PerfAlg.{u} p) (x : F.obj A)
        (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A)
        (h : (effectiveWittLatticeSubfunctor p n).toFunctor.map (𝟙 A)
          ((demazureResolutionToEffective μ).app A (e.inv.app A x)) = (wittTypeι p n _).app A Λ),
        PointModule.eval w Λ =
          (tensorPow (wittDetLine p n) m).restrict (𝟙 A) h (PointModule.eval s x)) ∧
      ∀ (A : PerfAlg.{u} p) (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A)
        (hΛ : Λ.val ∈ (wittTypeSubfunctor p n S).obj A),
        PointModule.eval w Λ = PointModule.eval t ⟨Λ.val, hΛ⟩ := by
  obtain ⟨s, rfl⟩ := PointModule.surjective_pullbackSection e.inv (resolutionDetPow p μ m) s
  have hs {A : PerfAlg.{u} p} (x : F.obj A) :=
    PointModule.eval_pullbackSection e.inv (M := resolutionDetPow p μ m) s x
  obtain ⟨w, ⟨hw, hw'⟩, -⟩ := existsUnique_section_insert s t fun K hK c Λ h ↦ by
    obtain ⟨x, rfl⟩ : ∃ x, e.inv.app K x = c := ⟨_, e.hom_inv_id_app_apply K c⟩
    exact (congrArg _ (hs _).symm).trans (hst K hK _ Λ h)
  exact ⟨w, fun A x Λ h ↦ (hw A _ Λ h).symm.trans (congrArg _ (hs x).symm), fun A Λ hΛ ↦
    (hw' A ⟨Λ.val, hΛ⟩ Λ (Functor.map_id_apply _ _ _)).symm.trans
      (PointModule.restrict_id (M := tensorPow (wittDetLine p n) m) _ _ _)⟩

end TauCeti.AffineGrassmannian
