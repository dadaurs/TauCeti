/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.LineBundle.Twisted.Sections
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Scheme.SectionValue
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RingTheory.Perfect.PointModule.Pow

/-!
# Ample line bundles separate the points with values in a perfect ring

Let `L` be an ample line bundle on a scheme `Y`, and let `A` be a perfect ring in which `p = 0`.
This file shows that at every point `x : Spec A ⟶ Y`, for `A ≠ 0`, some section of a power
`L^{⊗m}`, `m > 0`, is nonzero, and that these sections separate the points with values in `A`: if
`x ≠ y`, there are sections `s` and `t` of some `L^{⊗m}` with `s(x) ⊗ t(y) ≠ t(x) ⊗ s(y)` in
`x^* L^{⊗m} ⊗ y^* L^{⊗m}`. If `A` is a field, this says that the points `[s(x) : t(x)]` and
`[s(y) : t(y)]` of the projective line are defined and different.

The points and the values of sections are those of the module of points
(`TauCeti.pointModuleFunctor`) of `L^{⊗m}`. In this form the results can be moved along an
isomorphism from the functor of points of `Y` to a functor described by linear algebra. The scheme
`Y` need not be perfect.

For the separation, `Y` is separated and maps to perfect fields detect the elements of `A`, so `x`
and `y` stay different after a map from `A` to some perfect field. This reduces the statement to
points with values in a field. In that case choose a section `s` of a power of `L` whose
nonvanishing locus `Y_s` is affine and contains the image of `x`. If `s` vanishes at `y`, then `s`
and any section `t` of the same power with `t(y) ≠ 0` separate `x` and `y`. Otherwise `x` and `y`
both land in the affine open `Y_s`, so some function `r` on `Y_s` has different values at `x` and
`y`. For large `n` the section `r • s ^ n` over `Y_s` extends to `Y`, and together with `s ^ n` it
separates `x` and `y`.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.exists_pointModule_eval_ne_zero`: at every
  point with values in a nonzero perfect ring, some section of a power of an ample line bundle is
  nonzero.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.exists_pointModule_eval_tmul_ne`: sections of
  powers of an ample line bundle separate the points with values in a perfect ring.

## References

* [The Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS) (ample invertible
  sheaves) and [Tag 01PW](https://stacks.math.columbia.edu/tag/01PW) (extension of sections from
  a nonvanishing locus).
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 8 and Theorem 8.3.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry

open Scheme.Modules

variable {Y : Scheme.{u}}

/-! ### Points with values in fields -/

/-- Two different points of a separated scheme with values in a perfect ring stay different after a
map to some perfect field. -/
private theorem exists_isField_specMap_comp_ne {p : ℕ} [Fact p.Prime] [Y.IsSeparated]
    {A : PerfAlg.{u} p} {x y : Spec A.obj ⟶ Y} (hxy : x ≠ y) :
    ∃ (K : PerfAlg.{u} p) (_ : IsField K.obj) (φ : A ⟶ K),
      Spec.map φ.hom ≫ x ≠ Spec.map φ.hom ≫ y := by
  by_contra! H
  refine hxy (ext_of_isSeparated_of_jointly_injective (Limits.terminal.from Y)
    (Limits.terminal.hom_ext _ _) (ι := Σ K : {K : PerfAlg.{u} p // IsField K.obj}, A ⟶ K.val)
    (fun i ↦ i.2.hom) (fun r hr ↦ ?_) fun i ↦ H _ i.1.property i.2)
  exact PerfAlg.eq_of_forall_isField fun K hK φ ↦ (hr ⟨⟨K, hK⟩, φ⟩).trans (map_zero _).symm

/-! ### Sections on the scheme -/

/-- A point with values in a field at which a section of a line bundle does not vanish lands in the
nonvanishing locus of the section. -/
private theorem preimage_nonvanishingLocus_eq_top {K : CommRingCat.{u}} (hK : IsField K)
    {x : Spec K ⟶ Y} {M : InvertibleSheaf Y} {s : Γ(M.obj, ⊤)}
    (h : x.pullbackSections M.obj ⊤ s ≠ 0) : x ⁻¹ᵁ M.obj.nonvanishingLocus s = ⊤ := by
  let := hK.toField
  rw [← x.nonvanishingLocus_pullbackSections s]
  exact (nonvanishingLocus_eq_top_of_ne_zero_of_field (K := K) h)

/-- **A function on the nonvanishing locus of a section is a quotient of sections.** For a section
`s` of a positive power of `L` and a function `r` on its nonvanishing locus `Y_s`, there are
sections `s'` and `t` of a positive power of `L` such that `s'` vanishes nowhere on `Y_s` and
`t = r • s'` there. -/
private theorem exists_map_eq_smul_map [CompactSpace Y] [QuasiSeparatedSpace Y]
    (L : InvertibleSheaf Y) {D : ℕ} (hD : 0 < D) (s : Γ(tensorPow L.obj D, ⊤))
    (r : Γ(Y, (tensorPow L.obj D).nonvanishingLocus s)) :
    ∃ m > 0, ∃ s' t : Γ(tensorPow L.obj m, ⊤),
      (tensorPow L.obj D).nonvanishingLocus s ≤ (tensorPow L.obj m).nonvanishingLocus s' ∧
      (tensorPow L.obj m).presheaf.map ((tensorPow L.obj D).nonvanishingLocus s).leTop.op t =
        r • (tensorPow L.obj m).presheaf.map
          ((tensorPow L.obj D).nonvanishingLocus s).leTop.op s' := by
  obtain ⟨n, hn, t, ht⟩ := ((Filter.eventually_gt_atTop 0).and
    (eventually_exists_map_eq_smul_tensorPowSection (by simpa using isCompact_univ)
      (by simpa using isQuasiSeparated_univ) s r)).exists
  -- Move `s ^ n` and the extension `t` of `r • s ^ n` along `(L^{⊗ D})^{⊗ n} ≅ L^{⊗ (D * n)}`.
  let φ := tensorPowMulIso L.obj D n
  refine ⟨D * n, Nat.mul_pos hD hn, φ.hom.app ⊤ (tensorPowSection s n), φ.hom.app ⊤ t, ?_, ?_⟩
  · rw [nonvanishingLocus_hom_app, nonvanishingLocus_tensorPowSection _ hn]
  · have hφ (z) := (φ.hom.mapPresheaf.naturality_apply
      ((tensorPow L.obj D).nonvanishingLocus s).leTop.op z).symm
    refine (hφ t).trans ((congrArg _ ht).trans ((φ.hom.app_smul _ _).trans ?_))
    rw [← map_tensorPowSection]
    exact congrArg (r • ·) (hφ _).symm

/-! ### Sections of the module of points -/

section PointModule

variable {p : ℕ}

/-- An identity `s(x) ⊗ t(y) = t(x) ⊗ s(y)` between values of sections is preserved by the
transition maps. -/
private theorem eval_tmul_eval_eq_of_map_eq {F : PerfAlg.{u} p ⥤ Type u} {M : PointModule F}
    {s t : M.sections} {A B : PerfAlg.{u} p} (f : A ⟶ B) {x y : F.obj A} {x' y' : F.obj B}
    (hx : F.map f x = x') (hy : F.map f y = y')
    (H : (PointModule.eval s x ⊗ₜ[A.obj] PointModule.eval t y : M.value x ⊗[A.obj] M.value y) =
      PointModule.eval t x ⊗ₜ[A.obj] PointModule.eval s y) :
    (PointModule.eval s x' ⊗ₜ[B.obj] PointModule.eval t y' : M.value x' ⊗[B.obj] M.value y') =
      PointModule.eval t x' ⊗ₜ[B.obj] PointModule.eval s y' := by
  have h := congrArg (TensorProduct.map
    ((ModuleCat.semilinearMapAddEquiv f.hom.hom _ _).symm (M.restrict f hx))
    ((ModuleCat.semilinearMapAddEquiv f.hom.hom _ _).symm (M.restrict f hy))) H
  simpa only [TensorProduct.map_tmul, ModuleCat.semilinearMapAddEquiv_symm_apply_apply,
    PointModule.restrict_eval] using h

/-- A global section `s` of `E` gives a section of the module of points of `E`, with value `x^* s`
at `x`. -/
private theorem exists_section_eval_eq (E : Y.Modules) (s : Γ(E, ⊤)) :
    ∃ σ : ((pointModuleFunctor p Y).obj E).sections, ∀ (A : PerfAlg.{u} p) (x : Spec A.obj ⟶ Y),
      PointModule.eval σ x = E.pointModuleValue x (x.pullbackSections E ⊤ s) :=
  ⟨PointModule.mkSection (fun _ x ↦ E.pointModuleValue x (x.pullbackSectionsLE E ⊤ ⊤ le_top s))
      fun _ _ f _ _ h ↦ E.restrict_pointModuleValue_pullbackSectionsLE f h _ _ s,
    fun _ x ↦ (PointModule.eval_mkSection (F := perfectPoints p Y) _ _ x).trans
      (congrArg _ (x.pullbackSectionsLE_top E s))⟩

/-- If `t = r • s` on an open `V`, then `x^* t = r(x) • x^* s` for every point `x` landing in
`V`. -/
private theorem pointModuleValue_pullbackSections_eq_smul {E : Y.Modules} {V : Y.Opens}
    {s t : Γ(E, ⊤)} {r : Γ(Y, V)}
    (h : E.presheaf.map V.leTop.op t = r • E.presheaf.map V.leTop.op s) {A : PerfAlg.{u} p}
    (x : Spec A.obj ⟶ Y) (hx : x ⁻¹ᵁ V = ⊤) :
    E.pointModuleValue x (x.pullbackSections E ⊤ t) =
      x.sectionValue r • E.pointModuleValue x (x.pullbackSections E ⊤ s) := by
  have hV (z : Γ(E, ⊤)) : x.pullbackSectionsLE E V ⊤ hx.ge (E.presheaf.map V.leTop.op z) =
      x.pullbackSections E ⊤ z :=
    (x.pullbackSectionsLE_map E ⊤ ⊤ le_top V.leTop hx.ge z).trans (x.pullbackSectionsLE_top E z)
  rw [← hV t, h, map_smulₛₗ, hV, x.sectionValue_of_preimage_eq_top hx]
  exact E.pointModuleValue_smul x _ _

/-- The value at `x` of a section of a line bundle is nonzero if the image of `x` contains a point
at which the section does not vanish. -/
private theorem pointModuleValue_pullbackSections_ne_zero {M : InvertibleSheaf Y}
    {s : Γ(M.obj, ⊤)} {A : PerfAlg.{u} p} {x : Spec A.obj ⟶ Y} {q : Spec A.obj}
    (hq : x q ∈ M.obj.nonvanishingLocus s) :
    M.obj.pointModuleValue x (x.pullbackSections M.obj ⊤ s) ≠ 0 := by
  intro h
  have hx := (x.nonvanishingLocus_pullbackSections s).symm.trans
    ((congrArg _ ((AddEquiv.map_eq_zero_iff _).mp h)).trans (nonvanishingLocus_zero _))
  exact (hx.le hq).elim

/-- Let `x` and `y` be points with values in a field landing in an open `V`, and let `s` and `t` be
sections of a line bundle such that `s` vanishes nowhere on `V` and `t = r • s` there. If the
function `r` has different values at `x` and `y`, then `s` and `t` separate `x` and `y`. -/
private theorem pointModuleValue_tmul_ne_of_map_eq_smul {M : InvertibleSheaf Y} {V : Y.Opens}
    {s t : Γ(M.obj, ⊤)} {r : Γ(Y, V)} (hs : V ≤ M.obj.nonvanishingLocus s)
    (h : M.obj.presheaf.map V.leTop.op t = r • M.obj.presheaf.map V.leTop.op s)
    {K : PerfAlg.{u} p} (hK : IsField K.obj) {x y : Spec K.obj ⟶ Y} (hx : x ⁻¹ᵁ V = ⊤)
    (hy : y ⁻¹ᵁ V = ⊤) (hr : x.sectionValue r ≠ y.sectionValue r) :
    M.obj.pointModuleValue x (x.pullbackSections M.obj ⊤ s) ⊗ₜ[K.obj]
        M.obj.pointModuleValue y (y.pullbackSections M.obj ⊤ t) ≠
      M.obj.pointModuleValue x (x.pullbackSections M.obj ⊤ t) ⊗ₜ[K.obj]
        M.obj.pointModuleValue y (y.pullbackSections M.obj ⊤ s) := by
  have := hK.nontrivial
  rw [pointModuleValue_pullbackSections_eq_smul h x hx,
    pointModuleValue_pullbackSections_eq_smul h y hy, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']
  intro H
  obtain ⟨q⟩ : Nonempty (Spec K.obj) := inferInstance
  have H' := PointModule.smul_tmul_injective hK
    (pointModuleValue_pullbackSections_ne_zero (hs (hx.ge (TopologicalSpace.Opens.mem_top q))))
    (pointModuleValue_pullbackSections_ne_zero (hs (hy.ge (TopologicalSpace.Opens.mem_top q)))) H
  exact hr H'.symm

/-- If `L` is ample and `x ≠ y` are points with values in a field, there are sections `s` and `t` of
a positive power of `L` with `x^* s ⊗ y^* t ≠ x^* t ⊗ y^* s`. -/
private theorem exists_pointModuleValue_tmul_ne {L : InvertibleSheaf Y}
    (hL : (LineBundleClass.mk L).IsAmple) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    {x y : Spec K.obj ⟶ Y} (hxy : x ≠ y) :
    ∃ m > 0, ∃ s t : Γ(tensorPow L.obj m, ⊤),
      (tensorPow L.obj m).pointModuleValue x (x.pullbackSections _ ⊤ s) ⊗ₜ[K.obj]
          (tensorPow L.obj m).pointModuleValue y (y.pullbackSections _ ⊤ t) ≠
        (tensorPow L.obj m).pointModuleValue x (x.pullbackSections _ ⊤ t) ⊗ₜ[K.obj]
          (tensorPow L.obj m).pointModuleValue y (y.pullbackSections _ ⊤ s) := by
  have := hL.compactSpace
  have := hL.quasiSeparatedSpace
  -- Choose an affine nonvanishing locus `Y_s` in which `x` lands.
  obtain ⟨D, hD, h⟩ := L.exists_common_power_nonvanishing_cover hL
  have : IsLocalRing K.obj := let := hK.toField; inferInstance
  let q := IsLocalRing.closedPoint K.obj
  obtain ⟨s, hs, hs'⟩ := h (x q)
  by_cases hsy : (tensorPow L.obj D).pointModuleValue y (y.pullbackSections _ ⊤ s) = 0
  · -- If `s` vanishes at `y`, take a section `t` which does not.
    obtain ⟨t, ht, -⟩ := h (y q)
    refine ⟨D, hD, s, t, ?_⟩
    rw [hsy, TensorProduct.tmul_zero]
    let := hK.toField
    exact tmul_ne_zero (pointModuleValue_pullbackSections_ne_zero (M := L.objTensorPow D) hs)
      (pointModuleValue_pullbackSections_ne_zero (M := L.objTensorPow D) ht)
  · -- Otherwise `y` lands in `Y_s` too, and some function `r` on `Y_s` separates `x` and `y`.
    have hx := Scheme.preimage_eq_top_of_closedPoint_mem x hs
    have hy := preimage_nonvanishingLocus_eq_top (M := L.objTensorPow D) hK
      fun h0 ↦ hsy ((congrArg _ h0).trans (map_zero _))
    obtain ⟨r, hr⟩ : ∃ r : Γ(Y, (tensorPow L.obj D).nonvanishingLocus s),
        x.sectionValue r ≠ y.sectionValue r := by
      by_contra! H
      exact hxy (Scheme.Hom.ext_of_sectionValue_eq hs' hy H)
    obtain ⟨m, hm, s', t, hs₁, ht⟩ := exists_map_eq_smul_map L hD s r
    exact ⟨m, hm, s', t, pointModuleValue_tmul_ne_of_map_eq_smul (M := L.objTensorPow m) hs₁ ht hK
      hx hy hr⟩

end PointModule

namespace LineBundleClass

variable {p : ℕ} {L : InvertibleSheaf Y}

/-- **Some section of a power of an ample line bundle is nonzero at a given point.** If `L` is ample
on `Y`, then for every point `x : Spec A ⟶ Y` with values in a nonzero perfect ring `A` some section
of a positive power of `L` is nonzero at `x`. -/
theorem IsAmple.exists_pointModule_eval_ne_zero (hL : (LineBundleClass.mk L).IsAmple)
    {A : PerfAlg.{u} p} [Nontrivial A.obj] (x : Spec A.obj ⟶ Y) :
    ∃ m > 0, ∃ s : ((pointModuleFunctor p Y).obj (tensorPow L.obj m)).sections,
      PointModule.eval s x ≠ 0 := by
  obtain ⟨m, hm, h⟩ := L.exists_common_power_nonvanishing_cover hL
  obtain ⟨q⟩ : Nonempty (Spec A.obj) := inferInstance
  obtain ⟨s, hs, -⟩ := h (x q)
  obtain ⟨σ, hσ⟩ := exists_section_eval_eq (p := p) _ s
  exact ⟨m, hm, σ, fun h0 ↦ pointModuleValue_pullbackSections_ne_zero (M := L.objTensorPow m) hs
    ((hσ A x).symm.trans h0)⟩

/-- **Sections of powers of an ample line bundle separate the points with values in a perfect
ring.** If `L` is ample on `Y` and `x ≠ y` are points of `Y` with values in a perfect ring `A`,
there are sections `s` and `t` of a positive power of `L` with `s(x) ⊗ t(y) ≠ t(x) ⊗ s(y)`. -/
theorem IsAmple.exists_pointModule_eval_tmul_ne [Fact p.Prime]
    (hL : (LineBundleClass.mk L).IsAmple) {A : PerfAlg.{u} p} {x y : Spec A.obj ⟶ Y}
    (hxy : x ≠ y) :
    ∃ m > 0, ∃ s t : ((pointModuleFunctor p Y).obj (tensorPow L.obj m)).sections,
      (PointModule.eval s x ⊗ₜ[A.obj] PointModule.eval t y :
        _ ⊗[A.obj] ((pointModuleFunctor p Y).obj (tensorPow L.obj m)).value y) ≠
        PointModule.eval t x ⊗ₜ[A.obj] PointModule.eval s y := by
  have := hL.isSeparated
  obtain ⟨K, hK, φ, hφ⟩ := exists_isField_specMap_comp_ne hxy
  obtain ⟨m, hm, s, t, h⟩ := exists_pointModuleValue_tmul_ne hL hK hφ
  obtain ⟨σ, hσ⟩ := exists_section_eval_eq (p := p) _ s
  obtain ⟨τ, hτ⟩ := exists_section_eval_eq (p := p) _ t
  rw [← hσ, ← hσ, ← hτ, ← hτ] at h
  exact ⟨m, hm, σ, τ, fun H ↦ h (eval_tmul_eval_eq_of_map_eq φ rfl rfl H)⟩

end LineBundleClass

end TauCeti.AlgebraicGeometry
