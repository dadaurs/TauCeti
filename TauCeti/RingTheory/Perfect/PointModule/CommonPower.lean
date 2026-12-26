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

Let `M` be a module on a functor of perfect rings. Over a field, the power `s ^ m` of a section `s`
of `M`, `m > 0`, vanishes at the same points as `s`
(`TauCeti.PointModule.eval_mapSection_sectionPow_eq_zero_iff`). So sections of different powers of
a line bundle can be compared after they are raised to a common power.

This file applies this to modules `L m` with `(L m)^{⊗k} ≅ L (m * k)`, such as the pullbacks
`η^* M^{⊗m}` of the tensor powers of a module along a map of functors
(`TauCeti.PointModule.pullbackTensorPowMulIso`). If a section of `L m` vanishes at one of two points
over a field and not at the other, and a section of `L m'` does not vanish at the first point, then
two sections of `L (m * m')` separate the two points
(`TauCeti.PointModule.exists_sections_separating_of_eval_eq_zero`).

## Main declarations

* `TauCeti.PointModule.pullbackTensorPowMulIso`: tensor powers of `η^* M^{⊗m}`.
* `TauCeti.PointModule.eval_mapSection_sectionPow_ne_zero`,
  `TauCeti.PointModule.eval_mapSection_sectionPow_eq_zero_iff`: a section and its positive powers
  have the same zeros over fields.
* `TauCeti.PointModule.exists_sections_separating_of_eval_eq_zero`: two sections of one degree which
  separate two points.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), proof of Theorem 8.3.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F G : PerfAlg.{u} p ⥤ Type u}

/-- The `k`-th tensor power of the pullback of `M^{⊗m}` is the pullback of `M^{⊗(m * k)}`. -/
noncomputable abbrev pullbackTensorPowMulIso (η : F ⟶ G) (M : PointModule G) (m k : ℕ) :
    tensorPow ((pullback η).obj (tensorPow M m)) k ≅ (pullback η).obj (tensorPow M (m * k)) :=
  (pullbackTensorPowIso η (tensorPow M m) k).symm ≪≫ (pullback η).mapIso (tensorPowMulIso M m k)

variable {A : PerfAlg.{u} p} {x y : F.obj A}

/-- If a section does not vanish at a point over a field, then neither do its powers. The tensor
power `N` of `M` is given up to isomorphism. -/
theorem eval_mapSection_sectionPow_ne_zero {M N : PointModule F} {m : ℕ} (hA : IsField A.obj)
    (e : tensorPow M m ≅ N) {s : M.sections} (hs : eval s x ≠ 0) :
    eval (mapSection e.hom (sectionPow s m)) x ≠ 0 := by
  rw [eval_mapSection, eval_sectionPow]
  exact (map_ne_zero_iff _ (bijective_appAt_hom e x).injective).mpr
    (PointModule.pow_ne_zero hA hs m)

/-- At points over fields, the `m`-th power of a section, `m > 0`, vanishes exactly where the
section does. The tensor power `N` of `M` is given up to isomorphism. -/
theorem eval_mapSection_sectionPow_eq_zero_iff {M N : PointModule F} {m : ℕ} (hA : IsField A.obj)
    (hm : m ≠ 0) (e : tensorPow M m ≅ N) {s : M.sections} :
    eval (mapSection e.hom (sectionPow s m)) x = 0 ↔ eval s x = 0 := by
  refine ⟨not_imp_not.mp (eval_mapSection_sectionPow_ne_zero hA e), fun h ↦ ?_⟩
  rw [eval_mapSection, eval_sectionPow, h, PointModule.zero_pow hm, map_zero]

/-- **Separation by a section which vanishes at one point.** Let `L m` be modules on `F` with
`(L m)^{⊗k} ≅ L (m * k)`. Let `s` be a section of `L m` which vanishes at the point `y` over a field
but not at `x`, and `t` a section of `L m'` which does not vanish at `y`, for `m' > 0`. Then the
values at `x` and `y` of two sections of `L (m * m')` are not proportional. -/
theorem exists_sections_separating_of_eval_eq_zero {L : ℕ → PointModule F}
    (e : ∀ m k, Nonempty (tensorPow (L m) k ≅ L (m * k))) {m m' : ℕ} (hm' : m' ≠ 0)
    (hA : IsField A.obj) {s : (L m).sections} (hx : eval s x ≠ 0) (hy : eval s y = 0)
    {t : (L m').sections} (ht : eval t y ≠ 0) :
    ∃ s' t' : (L (m * m')).sections,
      (eval s' x ⊗ₜ[A.obj] eval t' y : (L (m * m')).value x ⊗[A.obj] (L (m * m')).value y) ≠
        eval t' x ⊗ₜ[A.obj] eval s' y := by
  let := hA.toField
  obtain ⟨φ⟩ := e m m'
  obtain ⟨ψ⟩ := (e m' m).map (· ≪≫ eqToIso (congrArg L (Nat.mul_comm m' m)))
  refine ⟨mapSection φ.hom (sectionPow s m'), mapSection ψ.hom (sectionPow t m), fun h ↦ ?_⟩
  refine tmul_ne_zero (eval_mapSection_sectionPow_ne_zero hA φ hx)
    (eval_mapSection_sectionPow_ne_zero hA ψ ht) (h.trans ?_)
  rw [(eval_mapSection_sectionPow_eq_zero_iff hA hm' φ).mpr hy, TensorProduct.tmul_zero]

end TauCeti.PointModule
