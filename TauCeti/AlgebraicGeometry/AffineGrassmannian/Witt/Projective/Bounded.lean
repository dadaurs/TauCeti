/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.DeterminantLine.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.IntegralBound
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic

import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Projective.Basic
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.ClosedImmersion

/-!
# The Witt vector affine Grassmannian is ind-projective

Let `p` be a prime. The Witt vector affine Grassmannian of `GL_n` is the functor
`TauCeti.AffineGrassmannian.perfectWittLatticeFunctor` on perfect rings `A` with `p = 0` whose
points are the finite projective `W(A)`-lattices `Λ` in `W(A)[1/p]ⁿ`. This file proves Theorem 1.1
of Bhatt and Scholze. For integers `a` and `b`, the functor of the lattices with
`p ^ b W(A)ⁿ ⊆ Λ ⊆ p ^ a W(A)ⁿ` is represented by the perfection of a projective scheme over `𝔽_p`,
and the determinant line of `p ^ a W(A)ⁿ ⧸ Λ` corresponds to an ample line bundle on it. The
inclusions between these windows are given by closed immersions of the representing schemes, and the
windows exhaust the functor. So the Witt vector affine Grassmannian is an increasing union of
perfections of projective schemes along closed immersions.

Multiplication by `p ^ (-a)` identifies a window with the union of the Schubert varieties `Gr_{≤μ}`
for the finitely many `μ : Fin n → ℕ` with all entries at most `b - a`, and such unions are
perfections of projective schemes by `TauCeti.AffineGrassmannian.hasAmpleModel_of_finite`, a form of
Theorem 8.3 of Bhatt and Scholze. In the same way the bounds `Gr_{≤μ}` for `μ : Fin n → ℤ`, whose
entries may be negative, are reduced to those for `μ : Fin n → ℕ`. The transition maps are closed
immersions because the inclusion of a lattice in another one is a closed condition.

## Comparison with the paper

* Theorem 1.1 is about `GL_n` over `ℚ_p`, and its functors are defined on perfect rings, as here.
  The first sentence is
  `TauCeti.AffineGrassmannian.exists_isProjectiveOver_windowWittLatticeSubfunctor`, the second one
  `TauCeti.AffineGrassmannian.exists_isProjectiveOver_isClosedImmersion_iSup_window_eq_top`.
  The paper speaks of projective varieties, where this file has projective schemes; the perfection
  of a scheme only depends on its reduction. Functors on perfect schemes that are not affine are not
  considered; the functor of lattices on them is determined by its values on affine schemes.
* Corollary 9.6 is the same statement for the affine Grassmannian of a parahoric group scheme `G`
  over the ring of integers `𝒪_K` of a complete discretely valued field `K` of characteristic zero
  with perfect residue field, with the ramified Witt vectors `W(A) ⊗ 𝒪_K`. For general smooth `G`
  with reductive generic fibre it has quasi-projective schemes. Here only `G = GL_n` over
  `𝒪_K = ℤ_p` is treated.

## Main results

* `TauCeti.AffineGrassmannian.exists_isProjectiveOver_windowWittLatticeSubfunctor`: the windows are
  perfections of projective schemes, with the ample line bundle.
* `TauCeti.AffineGrassmannian.exists_isProjectiveOver_relativePositionLEWittLatticeSubfunctor`: the
  same for the bounds `Gr_{≤μ}` with `μ : Fin n → ℤ`.
* `TauCeti.AffineGrassmannian.exists_isClosedImmersion_windowWittLatticeSubfunctor`: inclusions of
  windows are given by closed immersions.
* `TauCeti.AffineGrassmannian.exists_isProjectiveOver_isClosedImmersion_iSup_window_eq_top`: the
  Witt vector affine Grassmannian is an increasing union of perfections of projective schemes along
  closed immersions.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 1.1, Theorem 8.3 and Corollary 9.6.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- If multiplication by `p ^ (-a)` identifies a subfunctor `F` of the Witt vector affine
Grassmannian with the union `Gr_S` of the Schubert varieties `Gr_{≤μ}` for `μ ∈ S`, then it is an
isomorphism of functors. -/
private theorem exists_isIso_comp_wittTypeι_eq {F : Subfunctor (perfectWittLatticeFunctor.{u} p n)}
    {a : ℤ} (hF) {S : Set (Fin n → ℕ)} (h : ∀ {A : PerfAlg.{u} p} {Λ : WittLattice n A},
      zpowSMul (-a) Λ ∈ (wittTypeSubfunctor p n S).obj A ↔ Λ ∈ F.obj A) :
    ∃ η : F.toFunctor ⟶ (wittTypeSubfunctor p n S).toFunctor, IsIso η ∧
      η ≫ wittTypeι p n S = zpowSMulToEffective a F hF := by
  let η : F.toFunctor ⟶ (wittTypeSubfunctor p n S).toFunctor :=
    Subfunctor.lift (zpowSMulToEffective a F hF ≫ Subfunctor.ι _) <| by
      rintro A _ ⟨Λ, rfl⟩
      exact (congrArg (· ∈ (wittTypeSubfunctor p n S).obj A)
        (coe_zpowSMulToEffective_app F hF Λ)).mpr (h.mpr Λ.property)
  have hη (A : PerfAlg.{u} p) (Λ : F.toFunctor.obj A) : (η.app A Λ).val =
      zpowSMul (-a) (Λ.val : WittLattice n A) :=
    coe_zpowSMulToEffective_app F hF Λ
  refine ⟨η, (NatTrans.isIso_iff_isIso_app _).mpr fun A ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun Λ Λ' hΛ ↦ Subtype.ext ?_, fun Λ ↦ ?_⟩, rfl⟩
  · exact zpowSMul_inj.mp ((hη A Λ).symm.trans ((congrArg Subtype.val hΛ).trans (hη A Λ')))
  · have hΛ : zpowSMul (-a) (zpowSMul a (Λ.val : WittLattice n A)) = Λ.val := by simp
    have hmem := (congrArg (· ∈ (wittTypeSubfunctor p n S).obj A) hΛ).mpr Λ.property
    exact ⟨⟨_, h.mp hmem⟩, Subtype.ext ((hη A _).trans hΛ)⟩

/-- Let `F` be a subfunctor of the Witt vector affine Grassmannian that multiplication by `p ^ (-a)`
identifies with the union `Gr_S` of the Schubert varieties `Gr_{≤μ}` for `μ` in a finite set `S`.
Then `F` is the perfection of a projective scheme, on which the determinant line of
`W(A)ⁿ ⧸ p ^ (-a) Λ` is ample. -/
private theorem exists_isProjectiveOver_of_zpowSMul_mem_iff
    {F : Subfunctor (perfectWittLatticeFunctor.{u} p n)} {a : ℤ} (hF) {S : Set (Fin n → ℕ)}
    (hS : S.Finite) (h : ∀ {A : PerfAlg.{u} p} {Λ : WittLattice n A},
      zpowSMul (-a) Λ ∈ (wittTypeSubfunctor p n S).obj A ↔ Λ ∈ F.obj A) :
    ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of (Fp.{u} p)))) (_ : X.IsProjectiveOver (Fp.{u} p))
      (hX : (p : Γ(X, ⊤)) = 0) (e : F.toFunctor ≅ perfectPoints p (X.perfection p hX))
      (L : InvertibleSheaf (X.perfection p hX)),
      (LineBundleClass.mk L).IsAmple ∧
        Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p _).obj L.obj) ≅
          (PointModule.pullback (zpowSMulToEffective a F hF)).obj (wittDetLine p n)) := by
  obtain ⟨η, _, hη⟩ := exists_isIso_comp_wittTypeι_eq hF h
  obtain ⟨X, hO, hP, hX, e, L, hL, hdet⟩ :=
    hasAmpleModel_iff.mp (hasAmpleModel_of_finite.{u} (p := p) hS)
  rw [← hη]
  exact ⟨X, hO, hP, hX, asIso η ≪≫ e, L, hL, PointModule.nonempty_pullback_comp_iso η hdet⟩

/-- **The windows of the Witt vector affine Grassmannian are perfections of projective schemes**
(Theorem 1.1 of Bhatt and Scholze). For integers `a` and `b`, the functor of the finite projective
`W(A)`-lattices `Λ` with `p ^ b W(A)ⁿ ⊆ Λ ⊆ p ^ a W(A)ⁿ`, on perfect rings `A` with `p = 0`, is
represented by the perfection of a projective `𝔽_p`-scheme `X`. The determinant line of
`W(A)ⁿ ⧸ p ^ (-a) Λ`, a quotient isomorphic to `p ^ a W(A)ⁿ ⧸ Λ`, corresponds to an ample line
bundle `L` on the perfection. For `b < a` and `n ≠ 0` the scheme `X` is empty. -/
theorem exists_isProjectiveOver_windowWittLatticeSubfunctor (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a b : ℤ) :
    ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of (Fp.{u} p)))) (_ : X.IsProjectiveOver (Fp.{u} p))
      (hX : (p : Γ(X, ⊤)) = 0)
      (e : (windowWittLatticeSubfunctor p n a b).toFunctor ≅ perfectPoints p (X.perfection p hX))
      (L : InvertibleSheaf (X.perfection p hX)),
      (LineBundleClass.mk L).IsAmple ∧
        Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p _).obj L.obj) ≅
          (PointModule.pullback (zpowSMulToEffective a (windowWittLatticeSubfunctor p n a b)
            fun h ↦ (mem_windowWittLatticeSubfunctor.mp h).2)).obj (wittDetLine p n)) :=
  exists_isProjectiveOver_of_zpowSMul_mem_iff _
    ((Set.Finite.pi' fun _ ↦ Set.finite_Iic (b - a).toNat).subset fun μ h i ↦ by
      have : μ i + a ≤ b := h i
      exact Set.mem_Iic.mpr (by lia))
    zpowSMul_neg_mem_wittTypeSubfunctor_iff_mem_window

/-- **Schubert varieties for integral types are perfections of projective schemes**, the form of
Theorem 8.3 of Bhatt and Scholze in which the entries of `μ : Fin n → ℤ` may be negative. The
functor `Gr_{≤μ}` of the lattices in relative position at most `μ` with respect to `W(A)ⁿ`, on
perfect rings `A` with `p = 0`, is represented by the perfection of a projective `𝔽_p`-scheme. If
`a ≤ μ i` for all `i`, then `Λ ⊆ p ^ a W(A)ⁿ` for all points `Λ`, and the determinant line of
`W(A)ⁿ ⧸ p ^ (-a) Λ` corresponds to an ample line bundle. -/
theorem exists_isProjectiveOver_relativePositionLEWittLatticeSubfunctor (p : ℕ) [Fact p.Prime]
    {n : ℕ} {μ : Fin n → ℤ} {a : ℤ} (ha : ∀ i, a ≤ μ i) :
    ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of (Fp.{u} p)))) (_ : X.IsProjectiveOver (Fp.{u} p))
      (hX : (p : Γ(X, ⊤)) = 0)
      (e : (relativePositionLEWittLatticeSubfunctor p μ).toFunctor ≅
        perfectPoints p (X.perfection p hX))
      (L : InvertibleSheaf (X.perfection p hX)),
      (LineBundleClass.mk L).IsAmple ∧
        Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p _).obj L.obj) ≅
          (PointModule.pullback (zpowSMulToEffective a (relativePositionLEWittLatticeSubfunctor p μ)
            (le_zpowSMul_standard_of_mem_relativePositionLEWittLatticeSubfunctor ha))).obj
              (wittDetLine p n)) :=
  exists_isProjectiveOver_of_zpowSMul_mem_iff _ (Set.finite_singleton fun i ↦ (μ i - a).toNat)
    (zpowSMul_neg_mem_wittTypeSubfunctor_singleton_iff fun i ↦ by have := ha i; lia)

/-- **Inclusions of windows are closed immersions.** If a window is contained in another one, then
the inclusion is given by a closed immersion of the perfect schemes which represent them. -/
theorem exists_isClosedImmersion_windowWittLatticeSubfunctor {a b a' b' : ℤ}
    (h : windowWittLatticeSubfunctor.{u} p n a b ≤ windowWittLatticeSubfunctor p n a' b')
    {Y Z : Scheme.{u}} [Y.IsPerfect p] [Z.IsPerfect p]
    (e : (windowWittLatticeSubfunctor p n a b).toFunctor ≅ perfectPoints p Y)
    (e' : (windowWittLatticeSubfunctor p n a' b').toFunctor ≅ perfectPoints p Z) :
    ∃ i : Y ⟶ Z, IsClosedImmersion i ∧
      Subfunctor.homOfLe h ≫ e'.hom = e.hom ≫ perfectPointsMap p i := by
  refine exists_isClosedImmersion_of_perfectPoints_iso e e' _
    (fun A Λ Λ' hΛ ↦ Subtype.ext (congrArg Subtype.val hΛ :)) fun A Λ ↦ ?_
  obtain ⟨I, hI⟩ := exists_ideal_map_mem_windowWittLatticeSubfunctor_iff a b Λ.val
  refine ⟨I, fun f ↦ Iff.trans ⟨?_, fun hf ↦ ⟨⟨_, hf⟩, rfl⟩⟩ (hI f)⟩
  rintro ⟨Λ', hΛ'⟩
  have hΛ' : Λ'.val = (perfectWittLatticeFunctor p n).map f Λ.val := (congrArg Subtype.val hΛ' :)
  exact hΛ' ▸ Λ'.property

/-- **The Witt vector affine Grassmannian is an increasing union of perfections of projective
schemes along closed immersions** (Theorem 1.1 of Bhatt and Scholze, and Corollary 9.6 for `GL_n`
over `ℤ_p`). There are projective `𝔽_p`-schemes `X N` for `N : ℕ` such that the perfection of `X N`
represents the functor of the lattices between `p ^ N W(A)ⁿ` and `p ^ (-N) W(A)ⁿ`, by an isomorphism
`e N`. The inclusions of these functors correspond to closed immersions `i`, and their union is the
functor of all finite projective `W(A)`-lattices in `W(A)[1/p]ⁿ`. -/
theorem exists_isProjectiveOver_isClosedImmersion_iSup_window_eq_top (p : ℕ) [Fact p.Prime]
    (n : ℕ) :
    ∃ (X : ℕ → Scheme.{u}) (_ : ∀ N, (X N).Over (Spec (.of (Fp.{u} p))))
      (_ : ∀ N, (X N).IsProjectiveOver (Fp.{u} p)) (hX : ∀ N, (p : Γ(X N, ⊤)) = 0)
      (e : ∀ N : ℕ, (windowWittLatticeSubfunctor p n (-N) N).toFunctor ≅
        perfectPoints p ((X N).perfection p (hX N)))
      (i : ∀ {N M : ℕ}, N ≤ M → ((X N).perfection p (hX N) ⟶ (X M).perfection p (hX M))),
      (∀ {N M : ℕ} (h : N ≤ M), IsClosedImmersion (i h) ∧
        Subfunctor.homOfLe (windowWittLatticeSubfunctor_mono (by lia) (by lia)) ≫ (e M).hom =
          (e N).hom ≫ perfectPointsMap p (i h)) ∧
      ⨆ N : ℕ, windowWittLatticeSubfunctor.{u} p n (-N) N = ⊤ := by
  choose X hO hP hX e _ _ _ using fun N : ℕ ↦
    exists_isProjectiveOver_windowWittLatticeSubfunctor.{u} p n (-N) N
  choose i hi using fun (N M : ℕ) (h : N ≤ M) ↦
    exists_isClosedImmersion_windowWittLatticeSubfunctor
      (windowWittLatticeSubfunctor_mono (by lia) (by lia)) (e N) (e M)
  exact ⟨X, hO, hP, hX, e, fun {N M} ↦ i N M, fun {N M} ↦ hi N M, iSup_windowWittLatticeSubfunctor⟩

end TauCeti.AffineGrassmannian
