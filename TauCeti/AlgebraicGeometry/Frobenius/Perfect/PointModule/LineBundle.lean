/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.FullyFaithful
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Tensor.Pow
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-!
# Line bundles on a perfect scheme and modules on its functor of points

Let `Y` be a perfect scheme over `𝔽_p`. A quasi-coherent module `E` on `Y` defines a module on the
functor of points of `Y` on perfect rings, `TauCeti.pointModuleFunctor p Y`. This file has what is
needed to work with line bundles on `Y` in this form.

* Two line bundles are isomorphic exactly when their modules of points are
  (`TauCeti.nonempty_pointModuleFunctor_iso_iff`).
* A section `s` of a line bundle has a nonzero value at a point `x : Spec K ⟶ Y`, `K` a field,
  exactly when the image of `x` lies in the nonvanishing locus of `s`
  (`TauCeti.pointModule_eval_ne_zero_iff_mem_nonvanishingLocus`).
* Let `ψ` be a map from the functor of points of `Y` to a functor `G`, and `D` a module on `G`. If
  `E` represents `ψ^* D`, then `g^* E` represents the pullback of `D` to `Y'` for `g : Y' ⟶ Y`
  (`TauCeti.nonempty_pointModuleFunctor_pullback_iso`), and `E^{⊗m}` represents `ψ^* D^{⊗m}`
  (`TauCeti.nonempty_pointModuleFunctor_tensorPow_iso`).

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (vector bundles on perfect schemes) and Section 8.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti

variable {p : ℕ} {Y : Scheme.{u}}

section Perfect

variable [Fact p.Prime] [Y.IsPerfect p]

/-- Two line bundles on a perfect scheme are isomorphic exactly when their modules of points are. -/
theorem nonempty_pointModuleFunctor_iso_iff {L L' : InvertibleSheaf Y} :
    Nonempty ((pointModuleFunctor p Y).obj L.obj ≅ (pointModuleFunctor p Y).obj L'.obj) ↔
      LineBundleClass.mk L = LineBundleClass.mk L' :=
  (pointModuleFunctorFullyFaithful p Y).isoEquiv.symm.nonempty_congr.trans
    LineBundleClass.mk_eq_mk_iff.symm

/-- **Nonvanishing at a point over a field.** The value of a section `s` of a line bundle on a
perfect scheme at `x : Spec K ⟶ Y`, `K` a field, is nonzero exactly when `x` maps the point `y` of
`Spec K` into the nonvanishing locus of `s`. -/
theorem pointModule_eval_ne_zero_iff_mem_nonvanishingLocus (L : InvertibleSheaf Y)
    {K : PerfAlg.{u} p} (hK : IsField K.obj) (x : Spec K.obj ⟶ Y) (y : Spec K.obj)
    (s : ((pointModuleFunctor p Y).obj L.obj).sections) :
    PointModule.eval s x ≠ 0 ↔
      x y ∈ L.obj.nonvanishingLocus (L.obj.pointModuleSectionsEquiv (p := p) s) := by
  let := hK.toField
  have : Subsingleton (Spec K.obj) := inferInstanceAs (Subsingleton (PrimeSpectrum K.obj))
  rw [← Scheme.Hom.mem_preimage, ← Scheme.Hom.nonvanishingLocus_pullbackSections,
    ← L.obj.pointModuleValue_pullbackSections_pointModuleSectionsEquiv s x]
  refine (L.obj.pointModuleValue x).map_ne_zero_iff.trans
    ((Scheme.Modules.nonvanishingLocus_eq_bot_iff _).not.symm.trans ?_)
  rw [← ne_eq, TopologicalSpace.Opens.ne_bot_iff_nonempty]
  exact ⟨fun ⟨z, hz⟩ ↦ Subsingleton.elim z y ▸ hz, fun h ↦ ⟨y, h⟩⟩

end Perfect

/-! ### Representing pullbacks of modules -/

variable {G : PerfAlg.{u} p ⥤ Type u} {ψ : perfectPoints p Y ⟶ G} {D : PointModule G}
  {E : Y.Modules}

/-- If `E` represents the pullback of `D` along a map `ψ` from the functor of points of `Y`, then
`g^* E` represents the pullback of `D` along the composite of `g` and `ψ`. -/
theorem nonempty_pointModuleFunctor_pullback_iso
    (h : Nonempty ((pointModuleFunctor p Y).obj E ≅ (PointModule.pullback ψ).obj D))
    {Y' : Scheme.{u}} (g : Y' ⟶ Y) :
    Nonempty ((pointModuleFunctor p Y').obj ((Scheme.Modules.pullback g).obj E) ≅
      (PointModule.pullback (perfectPointsMap p g ≫ ψ)).obj D) :=
  h.map fun e ↦ ((pointModuleFunctorPullbackIso p g).app E).symm ≪≫
    (PointModule.pullback (perfectPointsMap p g)).mapIso e ≪≫
      ((PointModule.pullbackComp (perfectPointsMap p g) ψ).app D).symm

/-- If a quasi-coherent module `E` represents `ψ^* D`, then `E^{⊗m}` represents `ψ^* D^{⊗m}`. -/
theorem nonempty_pointModuleFunctor_tensorPow_iso [E.IsQuasicoherent]
    (h : Nonempty ((pointModuleFunctor p Y).obj E ≅ (PointModule.pullback ψ).obj D)) (m : ℕ) :
    Nonempty ((pointModuleFunctor p Y).obj (tensorPow E m) ≅
      (PointModule.pullback ψ).obj (tensorPow D m)) :=
  h.map fun e ↦ pointModuleTensorPowIso p E m ≪≫ tensorPowMapIso e m ≪≫
    (PointModule.pullbackTensorPowIso ψ D m).symm

/-- If quasi-coherent modules `E` and `E'` represent `ψ^* D` and `ψ^* D'`, then `E ⊗ E'` represents
`ψ^* (D ⊗ D')`. -/
theorem nonempty_pointModuleFunctor_tensorObj_iso {E' : Y.Modules} {D' : PointModule G}
    [E.IsQuasicoherent] [E'.IsQuasicoherent]
    (h : Nonempty ((pointModuleFunctor p Y).obj E ≅ (PointModule.pullback ψ).obj D))
    (h' : Nonempty ((pointModuleFunctor p Y).obj E' ≅ (PointModule.pullback ψ).obj D')) :
    Nonempty ((pointModuleFunctor p Y).obj (E ⊗ E') ≅
      (PointModule.pullback ψ).obj (D ⊗ D')) :=
  h.map2 (fun e e' ↦ pointModuleTensorIso p E E' ≪≫ (e ⊗ᵢ e') ≪≫
    Functor.Monoidal.μIso (PointModule.pullback ψ) D D') h'

end TauCeti
