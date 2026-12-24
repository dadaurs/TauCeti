/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Graded

import TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.ExactType
import TauCeti.LinearAlgebra.ExteriorPower.Spanning
import TauCeti.RingTheory.Perfect.PointModule.ExteriorPower
import TauCeti.RingTheory.WittVector.Units

/-!
# Plücker sections on the Demazure resolution

Let `p` be a prime and `μ : Fin n → ℕ`. The points of the Demazure resolution over a perfect ring
`A` with `p = 0` are chains `W(A)ⁿ = c 0 ⊇ c 1 ⊇ ⋯` of lattices, and the graded pieces
`c i ⧸ c (i + 1)` form a vector bundle on it (`TauCeti.AffineGrassmannian.demazureGraded`). Since
`p` kills the graded pieces, `p ^ i` carries `W(A)ⁿ` into `c i`, so the vectors `p ^ i e_j` define
`n` sections of the `i`-th graded piece. Their wedge products are sections of its determinant, the
Plücker coordinates of the map `p ^ i : W(A)ⁿ → c i ⧸ c (i + 1)`.

Over a local ring `A` the sections `p ^ i e_j` generate all graded pieces at a chain `c` exactly
when its last lattice `c h`, `h = sup μ`, has exact type `μ`, that is,
`W(A)ⁿ ⧸ c h ≃ ∏ j, W(A) ⧸ p ^ μ j`. So the determinants of the graded pieces have sections `v i`
that are all nonzero at a given chain of exact type over a field, while at each chain over a field
whose last lattice is not of exact type at least one `v i`, with `i` depending on the chain,
vanishes. Bhatt and Scholze use such sections to show that the pullback to the resolution of the
determinant line bundle of the affine Grassmannian is big, with exceptional locus outside the locus
of exact type.

A lattice of exact type `μ` is the last lattice of at most one chain. This is the injectivity in the
statement that the resolution is an isomorphism over the locus of exact type.

## Main definitions

* `TauCeti.AffineGrassmannian.HasExactType μ Λ`: the lattice `Λ` in `W(A)[1/p]ⁿ` has exact type `μ`.
* `TauCeti.AffineGrassmannian.demazureGradedSection p μ i j`: the section of the `i`-th graded piece
  given by the vector `p ^ i e_j`.

## Main results

* `TauCeti.AffineGrassmannian.hasExactType_iff_forall_span_eq_top`: the last lattice of a chain over
  a local ring has exact type `μ` exactly when the vectors `p ^ i e_j` generate all graded pieces.
* `TauCeti.AffineGrassmannian.exists_section_demazureGradedDet`: sections of the determinants of
  the graded pieces that detect exact type.
* `TauCeti.AffineGrassmannian.eq_of_hasExactType`: a chain whose last lattice has exact type is
  determined by it.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Remark 8.5, Lemma 8.9 (ii) and Lemma 8.11.
-/

public section

open CategoryTheory Finset

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {μ : Fin n → ℕ} {A K : PerfAlg.{u} p}

local notation "𝕎" => WittVector p

/-! ### Exact type -/

/-- A lattice `Λ` in `W(A)[1/p]ⁿ` has **exact type `μ`** if it is contained in `W(A)ⁿ` and the
quotient `W(A)ⁿ ⧸ Λ` is `∏ j, W(A) ⧸ p ^ μ j`. If `A` is a field, these are the `A`-points of the
Schubert bound `Gr_{≤μ}` that lie in `Gr_{≤ν}` for no type `ν` strictly below `μ`. -/
def HasExactType (μ : Fin n → ℕ) (Λ : WittLattice n A) : Prop :=
  Λ ≤ standard _ _ _ ∧ Nonempty (RelQuotient (standard _ _ _) Λ ≃ₗ[𝕎 A.obj]
    ∀ j, 𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)} ^ μ j)

/-- Unfolds `TauCeti.AffineGrassmannian.HasExactType`. -/
theorem hasExactType_iff {Λ : WittLattice n A} :
    HasExactType μ Λ ↔ Λ ≤ standard _ _ _ ∧ Nonempty (RelQuotient (standard _ _ _) Λ ≃ₗ[𝕎 A.obj]
      ∀ j, 𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)} ^ μ j) :=
  Iff.rfl

/-- A lattice of exact type `μ` is contained in the standard lattice. -/
theorem HasExactType.le_standard {Λ : WittLattice n A} (h : HasExactType μ Λ) :
    Λ ≤ standard _ _ _ :=
  h.1

/-- For the last lattice of a chain, the containment in the standard lattice is automatic. -/
private theorem hasExactType_iff_nonempty (c : (demazureResolution p n μ).obj A) :
    HasExactType μ (c.val (univ.sup μ)) ↔
      Nonempty (RelQuotient (c.val 0) (c.val (univ.sup μ)) ≃ₗ[𝕎 A.obj]
        ∀ j, 𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)} ^ μ j) := by
  rw [hasExactType_iff, and_iff_right ((c.property.2.apply_sup_le 0).trans_eq c.property.1),
    c.property.1]

/-- **A chain of exact type is determined by its last lattice.** Two points of the Demazure
resolution over a perfect ring with the same last lattice are equal if this lattice has exact type
`μ`. -/
theorem eq_of_hasExactType {c c' : (demazureResolution p n μ).obj A}
    (h : c.val (univ.sup μ) = c'.val (univ.sup μ)) (hc : HasExactType μ (c.val (univ.sup μ))) :
    c = c' :=
  Subtype.ext <| c.property.2.eq_of_nonempty_linearEquiv c'.property.2
    (c.property.1.trans c'.property.1.symm) h ((hasExactType_iff_nonempty c).mp hc)

/-! ### The sections given by the vectors `p ^ i e_j` -/

/-- For `x` in the standard lattice `W(A)ⁿ`, the vector `p ^ i x` lies in the `i`-th lattice of
every point of the Demazure resolution. -/
theorem pow_smul_mem_of_mem_standard (i : ℕ) (c : (demazureResolution p n μ).obj A)
    {x : Fin n → Localization.Away (p : 𝕎 A.obj)}
    (hx : x ∈ standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) :
    (p : 𝕎 A.obj) ^ i • x ∈ c.val i :=
  c.property.2.pow_smul_mem (c.property.1.ge hx) i

variable (p μ) in
/-- The section of the `i`-th graded piece `c ↦ c i ⧸ c (i + 1)` of the Demazure resolution given by
the vector `p ^ i e_j`, where `e_j` is the `j`-th standard basis vector. -/
noncomputable def demazureGradedSection (i : ℕ) (j : Fin n) :
    (demazureGraded.{u} p μ i).sections :=
  PointModule.mkSection
    (fun A c ↦ demazureGradedLatticeMk i c ⟨(p : 𝕎 A.obj) ^ i • Pi.single j 1,
      pow_smul_mem_of_mem_standard i c (single_one_mem_standard j)⟩)
    fun A B f c c' h ↦ by
      rw [restrict_demazureGradedLatticeMk]
      congr 2
      ext k
      by_cases hk : k = j <;> simp [hk]

/-- The value of `TauCeti.AffineGrassmannian.demazureGradedSection p μ i j` at a chain `c` is the
class of `p ^ i e_j`. -/
@[simp]
theorem eval_demazureGradedSection (i : ℕ) (j : Fin n) (c : (demazureResolution p n μ).obj A) :
    PointModule.eval (demazureGradedSection p μ i j) c =
      demazureGradedLatticeMk i c ⟨(p : 𝕎 A.obj) ^ i • Pi.single j 1,
        pow_smul_mem_of_mem_standard i c (single_one_mem_standard j)⟩ :=
  PointModule.eval_mkSection _ _ c

/-- The class of `p ^ i x` in the `i`-th graded piece, for `x = ∑ j, b j e_j` in `W(A)ⁿ`, is the
combination of the classes of the `p ^ i e_j` with the zeroth Witt coordinates of the `b j` as
coefficients. -/
private theorem demazureGradedLatticeMk_pow_smul (i : ℕ) (c : (demazureResolution p n μ).obj A)
    (b : Fin n → 𝕎 A.obj) :
    demazureGradedLatticeMk i c ⟨(p : 𝕎 A.obj) ^ i •
          (standardEquiv _ (Localization.Away (p : 𝕎 A.obj)) _ b : Fin n → _),
        pow_smul_mem_of_mem_standard i c (standardEquiv _ _ _ b).property⟩ =
      ∑ j, WittVector.constantCoeff (b j) •
        PointModule.eval (demazureGradedSection p μ i j) c := by
  simp only [eval_demazureGradedSection, ← map_smulₛₗ, ← map_sum]
  congr 1
  ext k
  simp [Finset.sum_apply, Pi.single_apply, Algebra.smul_def, mul_comm]

/-- **Exact type and generation of the graded pieces.** The last lattice of a point `c` of the
Demazure resolution over a local ring `A` has exact type `μ` if and only if, for every `i`, the
classes of the vectors `p ^ i e_j` generate the graded piece `c i ⧸ c (i + 1)`. -/
theorem hasExactType_iff_forall_span_eq_top [IsLocalRing A.obj]
    (c : (demazureResolution p n μ).obj A) :
    HasExactType μ (c.val (univ.sup μ)) ↔ ∀ i, Submodule.span A.obj
      (Set.range fun j ↦ PointModule.eval (demazureGradedSection p μ i j) c) = ⊤ := by
  have : CharP A.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr A.natCast_eq_zero
  -- A Witt vector is a unit exactly when its zeroth coordinate is, so `W(A)` is local.
  have : IsLocalHom (WittVector.constantCoeff : 𝕎 A.obj →+* A.obj) :=
    ⟨fun _ h ↦ WittVector.isUnit_iff_isUnit_coeff_zero.mpr h⟩
  have : IsLocalRing (𝕎 A.obj) := WittVector.constantCoeff.domain_isLocalRing
  rw [hasExactType_iff_nonempty, c.property.2.nonempty_linearEquiv_iff, c.property.1]
  refine forall_congr' fun i ↦ ?_
  -- Two elements of `c i` have the same class exactly when their difference lies in `c (i + 1)`.
  have hmk (x y : (c.val i).toSubmodule) :
      demazureGradedLatticeMk i c x = demazureGradedLatticeMk i c y ↔
        (x : Fin n → Localization.Away (p : 𝕎 A.obj)) - y ∈ c.val (i + 1) := by
    rw [← sub_eq_zero, ← map_sub, demazureGradedLatticeMk_eq_zero_iff, Submodule.coe_sub]
  simp only [Submodule.eq_top_iff', (demazureGradedLatticeMk_surjective i c).forall,
    Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun h x ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨y, hy, hxy⟩ := h x x.property
    obtain ⟨b, hb⟩ := (standardEquiv _ _ _).surjective ⟨y, hy⟩
    obtain rfl := congrArg Subtype.val hb
    exact ⟨fun j ↦ WittVector.constantCoeff (b j),
      (demazureGradedLatticeMk_pow_smul i c b).symm.trans ((hmk _ _).mpr hxy).symm⟩
  · obtain ⟨a, ha⟩ := h ⟨x, hx⟩
    choose b hb using fun j ↦ WittVector.constantCoeff_surjective p (a j)
    have hy := (standardEquiv _ (Localization.Away (p : 𝕎 A.obj)) _ b).property
    refine ⟨_, hy, (hmk ⟨x, hx⟩ ⟨_, pow_smul_mem_of_mem_standard i c hy⟩).mp ?_⟩
    rw [← ha, demazureGradedLatticeMk_pow_smul i c b]
    simp [hb]

/-! ### Plücker sections -/

/-- Some wedge product of `#{j | i < μ j}` of the sections `p ^ i e_j` is nonzero at a point `c`
over a field `K` exactly when these sections generate the `i`-th graded piece at `c`. -/
private theorem exists_eval_sectionWedge_ne_zero_iff (hK : IsField K.obj) (i : ℕ)
    (c : (demazureResolution p n μ).obj K) :
    (∃ J : Fin #{j | i < μ j} → Fin n,
      PointModule.eval (PointModule.sectionWedge (demazureGradedSection p μ i ∘ J)) c ≠ 0) ↔
        Submodule.span K.obj
          (Set.range fun j ↦ PointModule.eval (demazureGradedSection p μ i j) c) = ⊤ := by
  let := hK.toField
  have := (isVectorBundle_demazureGraded μ i).finite c
  have hr : Module.finrank K.obj ((demazureGraded p μ i).value c) = #{j | i < μ j} :=
    (congrFun Module.rankAtStalk_eq_finrank_of_free default).symm.trans
      ((isVectorBundle_demazureGraded μ i).rank c _)
  rw [← exteriorPower.exists_ιMulti_comp_ne_zero_iff hr]
  simp only [PointModule.eval_sectionWedge]
  -- `ModuleCat.exteriorPower.mk` is `exteriorPower.ιMulti` by definition.
  exact Iff.rfl

/-- **Plücker sections detect exact type.** Let `c` be a point of the Demazure resolution over a
field whose last lattice has exact type `μ`. There are sections `v i` of the determinants of the
graded pieces `c i ⧸ c (i + 1)` which do not vanish at `c`, such that at every point `c'` over a
field whose last lattice does not have exact type `μ`, one of the `v i` with `i < sup μ` vanishes.
-/
theorem exists_section_demazureGradedDet (hK : IsField K.obj)
    (c : (demazureResolution p n μ).obj K) (hc : HasExactType μ (c.val (univ.sup μ))) :
    ∃ v : ∀ i, (demazureGradedDet.{u} p μ i).sections,
      (∀ i, PointModule.eval (v i) c ≠ 0) ∧
      ∀ (K' : PerfAlg.{u} p) (_ : IsField K'.obj) (c' : (demazureResolution p n μ).obj K'),
        ¬ HasExactType μ (c'.val (univ.sup μ)) →
          ∃ i < univ.sup μ, PointModule.eval (v i) c' = 0 := by
  have hloc {K : PerfAlg.{u} p} (hK : IsField K.obj) : IsLocalRing K.obj :=
    let := hK.toField
    inferInstance
  have := hloc hK
  choose J hJ using fun i ↦ (exists_eval_sectionWedge_ne_zero_iff hK i c).mpr
    ((hasExactType_iff_forall_span_eq_top c).mp hc i)
  refine ⟨fun i ↦ PointModule.sectionWedge (demazureGradedSection p μ i ∘ J i), hJ,
    fun K' hK' c' hc' ↦ ?_⟩
  have := hloc hK'
  obtain ⟨i, hi⟩ := not_forall.mp ((hasExactType_iff_forall_span_eq_top c').not.mp hc')
  refine ⟨i, not_le.mp fun hle ↦ hi ?_, not_not.mp fun h ↦
    hi ((exists_eval_sectionWedge_ne_zero_iff hK' i c').mp ⟨_, h⟩)⟩
  -- The graded pieces from `sup μ` on are zero.
  refine Submodule.eq_top_iff'.mpr fun z ↦ ?_
  obtain ⟨x, rfl⟩ := demazureGradedLatticeMk_surjective i c' z
  have hx : (x : Fin n → _) ∈ c'.val (i + 1) := by
    rw [c'.property.2.eq_of_sup_le (hle.trans i.le_succ), ← c'.property.2.eq_of_sup_le hle]
    exact x.property
  rw [(demazureGradedLatticeMk_eq_zero_iff i c' x).mpr hx]
  exact zero_mem _

end TauCeti.AffineGrassmannian
