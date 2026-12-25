/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.PointModule.Pow

import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Separating points by powers of sections

Let `M` be a module on a functor of perfect rings, and `η^* M^{⊗m}` the pullbacks of its tensor
powers along a map `η`. If a section of `η^* M^{⊗m}` vanishes at one of two points over a field and
not at the other, and a section of `η^* M^{⊗m'}` does not vanish at the first point, then two
sections of one common power separate the two points
(`TauCeti.PointModule.exists_sections_separating_of_eval_eq_zero`).

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), proof of Theorem 8.3.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F G : PerfAlg.{u} p ⥤ Type u} (η : F ⟶ G) (M : PointModule G) {m : ℕ}

/-- For every section of `η^* M^{⊗m}` and `k > 0` there is a section of `η^* M^{⊗(m * k)}` with the
same zeros among the points over fields, namely the `k`-th power. -/
theorem exists_section_eval_ne_zero_iff_of_pow {k l : ℕ} (hk : k ≠ 0) (hl : l = m * k)
    (s : ((pullback η).obj (tensorPow M m)).sections) :
    ∃ t : ((pullback η).obj (tensorPow M l)).sections,
      ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (x : F.obj K), eval t x ≠ 0 ↔ eval s x ≠ 0 := by
  subst hl
  let e : tensorPow ((pullback η).obj (tensorPow M m)) k ≅
      (pullback η).obj (tensorPow M (m * k)) :=
    (pullbackTensorPowIso η (tensorPow M m) k).symm ≪≫
      (pullback η).mapIso (tensorPowMulIso M m k)
  refine ⟨mapSection e.hom (sectionPow s k), fun K hK x ↦ ?_⟩
  rw [eval_mapSection, eval_sectionPow]
  refine (map_ne_zero_iff _ (bijective_appAt_hom e x).injective).trans
    ⟨fun h h₀ ↦ h ?_, fun h ↦ PointModule.pow_ne_zero hK h k⟩
  rw [h₀, PointModule.zero_pow hk]

variable {η M}

/-- **Separation by a section which vanishes at one point.** Let `s` be a section of `η^* M^{⊗m}`
which vanishes at the point `y` over a field but not at `x`, and `t` a section of `η^* M^{⊗m'}`
which does not vanish at `y`. Then the values at `x` and `y` of two sections of `η^* M^{⊗(m * m')}`
are not proportional. -/
theorem exists_sections_separating_of_eval_eq_zero {m' : ℕ} (hm : m ≠ 0) (hm' : m' ≠ 0)
    {K : PerfAlg.{u} p} (hK : IsField K.obj) {x y : F.obj K}
    {s : ((pullback η).obj (tensorPow M m)).sections} (hx : eval s x ≠ 0) (hy : eval s y = 0)
    {t : ((pullback η).obj (tensorPow M m')).sections} (ht : eval t y ≠ 0) :
    ∃ s' t' : ((pullback η).obj (tensorPow M (m * m'))).sections,
      (eval s' x ⊗ₜ[K.obj] eval t' y : ((pullback η).obj (tensorPow M (m * m'))).value x ⊗[K.obj]
        ((pullback η).obj (tensorPow M (m * m'))).value y) ≠ eval t' x ⊗ₜ[K.obj] eval s' y := by
  let := hK.toField
  obtain ⟨s', hs'⟩ := exists_section_eval_ne_zero_iff_of_pow η M hm' rfl s
  obtain ⟨t', ht'⟩ := exists_section_eval_ne_zero_iff_of_pow η M hm (Nat.mul_comm m m') t
  refine ⟨s', t', fun h ↦ tmul_ne_zero ((hs' K hK x).mpr hx) ((ht' K hK y).mpr ht) (h.trans ?_)⟩
  rw [not_not.mp ((hs' K hK y).not.mpr (not_not.mpr hy)), TensorProduct.tmul_zero]

end TauCeti.PointModule
