/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.Perfection.PointModule

import TauCeti.RingTheory.Perfect.PointModule.HomGluing
import TauCeti.RingTheory.Perfect.PointModule.SectionGluing

/-!
# Descent of sections along v-locally surjective maps

Let `η : F ⟶ G` be a v-locally surjective map of functors from perfect rings in which `p = 0` to
types, and let `M` be a Cartesian module with flat values on `G`, for instance a vector bundle. A
section `s` of the pullback of `M` has a value in `M_x` for every point `y` of `F` with image `x`.
This file shows that `s` is the pullback of a unique section of `M` if its value at `y` depends on
`x` only, for points over perfect fields
(`TauCeti.IsVLocallySurjective.existsUnique_pullbackSection_eq`). This holds for every section `s`
if the fibres of `η` have no nonconstant functions, as for proper maps with geometrically connected
fibres.

## Main results

* `TauCeti.IsVLocallySurjective.existsUnique_pullbackSection_eq`: a section of the pullback of `M`
  which is constant along the fibres is the pullback of a unique section of `M`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (i) (v-descent of sections of vector bundles on perfect schemes) and the
  proof of Proposition 6.1.
-/

public section

open CategoryTheory

universe u

namespace TauCeti

variable {p : ℕ} {F G : PerfAlg.{u} p ⥤ Type u}

/-- **A section descends along a v-locally surjective map if it is constant along the fibres.** Let
`η : F ⟶ G` be v-locally surjective and let `M` be a Cartesian module with flat values on `G`, for
instance a vector bundle. Let `s` be a section of the pullback of `M` which has the same value at
any two points of `F` over the same perfect field with the same image in `G`. Then `s` is the
pullback of a unique section of `M`. -/
theorem IsVLocallySurjective.existsUnique_pullbackSection_eq [Fact p.Prime] {η : F ⟶ G}
    (hη : IsVLocallySurjective η) {M : PointModule G} (hM : M.IsCartesian)
    [∀ (A : PerfAlg.{u} p) (x : G.obj A), Module.Flat A.obj (M.value x)]
    {s : ((PointModule.pullback η).obj M).sections}
    (h : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (y y' : F.obj K)
      (h : G.map (𝟙 K) (η.app K y) = η.app K y'),
      M.restrict (𝟙 K) h (PointModule.eval s y) = PointModule.eval s y') :
    ∃! w : M.sections, PointModule.pullbackSection η w = s := by
  have hx : PointModule.IsVCovering fun y : Σ A, F.obj A ↦ η.app y.1 y.2 := by
    refine PointModule.isVCovering_iff.mpr fun B x ↦ ?_
    obtain ⟨κ, hκ, C, f, hf, hy⟩ := isVLocallySurjective_iff.mp hη B x
    exact ⟨κ, hκ, C, f, hf, fun k ↦ (hy k).elim fun y hy ↦
      ⟨⟨C k, y⟩, 𝟙 _, (G.map_id_apply _ _).trans hy⟩⟩
  refine (existsUnique_congr fun w ↦ ⟨fun hw ↦ PointModule.sections_ext fun A y ↦ ?_, ?_⟩).mp <|
    hM.existsUnique_section_of_isVCovering hx (fun y ↦ PointModule.eval s y.2)
      fun y y' K hK a b z ha hb ↦ ?_
  · exact (PointModule.eval_pullbackSection η w y).trans (hw ⟨A, y⟩)
  · rintro rfl y
    exact (PointModule.eval_pullbackSection η w y.2).symm
  · have hs {A : PerfAlg.{u} p} (g : A ⟶ K) (y : F.obj A)
        (h : G.map g (η.app A y) = η.app K (F.map g y)) :
        M.restrict g h (PointModule.eval s y) = PointModule.eval s (F.map g y) :=
      (PointModule.restrict_pullback η M g rfl _).symm.trans (PointModule.restrict_eval s g rfl)
    have ha' := (η.naturality_apply a y.2).symm
    obtain rfl : η.app K (F.map b y'.2) = z := (η.naturality_apply b y'.2).trans hb
    have hz : G.map (𝟙 K) (η.app K (F.map a y.2)) = η.app K (F.map b y'.2) := by
      rw [G.map_id_apply, ← ha', ha]
    exact (M.restrict_restrict_of_comp_eq (Category.comp_id a) ha' hz ha _).symm.trans <|
      (congrArg _ (hs a y.2 ha')).trans <| (h K hK _ _ hz).trans (hs b y'.2 hb).symm

end TauCeti
