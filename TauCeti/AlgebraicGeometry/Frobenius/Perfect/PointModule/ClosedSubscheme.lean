/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.LineBundle
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.ClosedImmersion

/-!
# Closed subschemes from sections of line bundles on perfections

Let `X` be a scheme over `𝔽_p` and `L` a line bundle on its perfection `X^perf`. A closed subset of
`X^perf` is sometimes known only through its points over perfect fields, for instance as the
preimage of a subfunctor under a map from `X^perf` to a functor that is not yet known to be a
scheme. If sections of `L` vanish at exactly these points, then the subset is closed, and its points
are those of `B^perf` for a closed subscheme `B` of `X`
(`TauCeti.exists_isClosedImmersion_iff_of_forall_exists_section`). The sections of `L` generate `L`
outside `B`, so the base locus of `L` lies over `B`.

## Main results

* `TauCeti.exists_isClosedImmersion_iff_of_forall_exists_section`: closed subschemes from sections.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), proof of Theorem 8.3.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

/-- **Closed sets from sections.** Let `Q` be a property of the points of a perfect scheme `Y` over
perfect fields, and `L` a line bundle on `Y`. Suppose that for every point `x` without this property
some section of `L` does not vanish at `x` but vanishes at all points with the property `Q`. Then
these are the points which lie in a closed subset `Z` of `Y`, and the sections of `L` generate `L`
outside `Z`. In particular `Q x` depends only on the image of `x` in the space `Y`. -/
private theorem exists_isClosed_mem_iff_of_forall_exists_section {Y : Scheme.{u}} [Y.IsPerfect p]
    (L : InvertibleSheaf Y)
    {Q : ∀ K : PerfAlg.{u} p, (Spec K.obj ⟶ Y) → Prop}
    (hQ : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (x : Spec K.obj ⟶ Y), ¬ Q K x →
      ∃ s : ((pointModuleFunctor p Y).obj L.obj).sections, PointModule.eval s x ≠ 0 ∧
        ∀ (K' : PerfAlg.{u} p) (_ : IsField K'.obj) (x' : Spec K'.obj ⟶ Y),
          Q K' x' → PointModule.eval s x' = 0) :
    ∃ Z : Set Y, IsClosed Z ∧ (∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (x : Spec K.obj ⟶ Y)
      (z : Spec K.obj), x z ∈ Z ↔ Q K x) ∧
        ∀ y ∉ Z, ∃ s : Γ(L.obj, ⊤), y ∈ L.obj.nonvanishingLocus s := by
  let U : Set (Γ(L.obj, ⊤)) := {s | ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (x : Spec K.obj ⟶ Y),
    Q K x → PointModule.eval ((L.obj.pointModuleSectionsEquiv (p := p)).symm s) x = 0}
  have key {K : PerfAlg.{u} p} (hK : IsField K.obj) (x : Spec K.obj ⟶ Y) (z : Spec K.obj) :
      (∃ s ∈ U, x z ∈ L.obj.nonvanishingLocus s) ↔ ¬ Q K x := by
    refine ⟨fun ⟨s, hs, hz⟩ h ↦ ?_, fun h ↦ ?_⟩
    · exact (pointModule_eval_ne_zero_iff_mem_nonvanishingLocus L hK x z _).mpr
        (by rwa [Equiv.apply_symm_apply]) (hs K hK x h)
    · obtain ⟨s, hs, hs'⟩ := hQ K hK x h
      refine ⟨L.obj.pointModuleSectionsEquiv s, fun K' hK' x' h' ↦ ?_,
        (pointModule_eval_ne_zero_iff_mem_nonvanishingLocus L hK x z s).mp hs⟩
      rw [Equiv.symm_apply_apply]
      exact hs' K' hK' x' h'
  refine ⟨(⋃ s ∈ U, (L.obj.nonvanishingLocus s : Set Y))ᶜ,
    (isOpen_biUnion fun s _ ↦ (L.obj.nonvanishingLocus s).isOpen).isClosed_compl,
    fun K hK x z ↦ ?_, fun y hy ↦ ?_⟩
  · rw [Set.mem_compl_iff, Set.mem_iUnion₂, not_iff_comm, ← key hK x z]
    simp only [exists_prop, SetLike.mem_coe]
  · obtain ⟨s, -, hs⟩ := Set.mem_iUnion₂.mp (not_not.mp hy)
    exact ⟨s, hs⟩

/-- **Closed subschemes from sections.** Let `Q` be a property of points of the perfection of `X`
over perfect fields, and `L` a line bundle on `X^perf`. Suppose that for every point `x` without
this property some section of `L` does not vanish at `x` but vanishes at all points with the
property `Q`. Then these are the points of `B^perf` for a closed subscheme `B` of `X`, and the
sections of `L` generate `L` outside `B`. -/
theorem exists_isClosedImmersion_iff_of_forall_exists_section {X : Scheme.{u}}
    {hX : (p : Γ(X, ⊤)) = 0} (L : InvertibleSheaf (X.perfection p hX))
    {Q : ∀ K : PerfAlg.{u} p, (Spec K.obj ⟶ X.perfection p hX) → Prop}
    (hQ : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (x : Spec K.obj ⟶ X.perfection p hX),
      ¬ Q K x → ∃ s : ((pointModuleFunctor p _).obj L.obj).sections, PointModule.eval s x ≠ 0 ∧
        ∀ (K' : PerfAlg.{u} p) (_ : IsField K'.obj) (x' : Spec K'.obj ⟶ X.perfection p hX),
          Q K' x' → PointModule.eval s x' = 0) :
    ∃ (B : Scheme.{u}) (hB : (p : Γ(B, ⊤)) = 0) (i : B ⟶ X) (_ : IsClosedImmersion i),
      (∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (x : Spec K.obj ⟶ X.perfection p hX),
        Q K x ↔ ∃ y, y ≫ i.perfection p hB hX = x) ∧
      ∀ y ∉ X.fromPerfection p hX ⁻¹' Set.range i, ∃ s : Γ(L.obj, ⊤),
        y ∈ L.obj.nonvanishingLocus s := by
  obtain ⟨Z, hZ, hQZ, hZL⟩ := exists_isClosed_mem_iff_of_forall_exists_section L hQ
  -- Let `B` be the reduced subscheme on the image of `Z` in `X`, which has the same space as
  -- `X^perf`.
  let π := X.fromPerfection p hX
  have hπ : IsHomeomorph π := IsUniversalHomeomorphism.isHomeomorph π
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨π '' Z, hπ.isClosedMap Z hZ⟩
  have hI : Set.range I.subschemeι = π '' Z := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hB : (p : Γ(I.subscheme, ⊤)) = 0 := Scheme.natCast_eq_zero_of_hom I.subschemeι hX
  refine ⟨I.subscheme, hB, I.subschemeι, inferInstance, fun K hK x ↦ ?_, fun y hy ↦ hZL y ?_⟩
  · let := hK.toField
    have := Scheme.IsPerfect.isReduced (X := Spec K.obj) (p := p)
    rw [Scheme.exists_comp_perfection_eq_iff, hI, Set.range_subset_iff]
    refine ⟨fun h z ↦ ⟨x z, (hQZ K hK x z).mpr h, rfl⟩, fun h ↦ ?_⟩
    obtain ⟨z', hz', h'⟩ := h (IsLocalRing.closedPoint K.obj)
    exact (hQZ K hK x _).mp (hπ.injective h' ▸ hz')
  · rwa [hI, hπ.injective.preimage_image] at hy

end TauCeti
