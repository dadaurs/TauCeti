/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Limits commute with fibre products

Let `f : X ⟶ S` and `g : Y ⟶ S` be natural transformations of diagrams `J ⥤ C`, and let
`p₁ : P ⟶ X` and `p₂ : P ⟶ Y` exhibit `P j` as the fibre product of `X j` and `Y j` over `S j`
for every `j`. If `cX`, `cY` and `cS` are limit cones, then a cone over `P` whose point is the
fibre product of the points of `cX` and `cY` over the point of `cS`, compatibly with the
projections, is a limit cone (`CategoryTheory.Limits.isLimitOfIsPullback`). No existence of
limits or fibre products in `C` is assumed: all the relevant cones and squares are given.

When `C` has pullbacks, the fibre product `pullback f g` of the diagrams is computed objectwise
(`CategoryTheory.Limits.isPullback_pullback_app`), and cones over `X`, `Y` and `S` compatible
with `f` and `g` induce a cone over it, whose point is the fibre product of their points
(`CategoryTheory.Limits.conePullback`). It is a limit cone if the three cones are
(`CategoryTheory.Limits.isLimitConePullback`).

## Main declarations

* `CategoryTheory.Limits.isLimitOfIsPullback`: limits commute with fibre products.
* `CategoryTheory.Limits.isPullback_pullback_app`: fibre products of diagrams are computed
  objectwise.
* `CategoryTheory.Limits.conePullback`: the fibre product of cones over diagrams.
* `CategoryTheory.Limits.isLimitConePullback`: the fibre product of limit cones is a limit cone.
-/

public section

universe w' w v u

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] {J : Type w} [Category.{w'} J] {X Y S : J ⥤ C}

section

variable {P : J ⥤ C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
  {cP : Cone P} {cX : Cone X} {cY : Cone Y} {cS : Cone S}
  {p₁c : cP.pt ⟶ cX.pt} {p₂c : cP.pt ⟶ cY.pt} {fc : cX.pt ⟶ cS.pt} {gc : cY.pt ⟶ cS.pt}

/-- **Limits commute with fibre products.** Let `P j` be the fibre product of `X j` and `Y j`
over `S j` for every `j`, let `cX`, `cY` and `cS` be limit cones, and let `cP` be a cone over
`P` whose point is the fibre product of the points of `cX` and `cY` over the point of `cS`,
compatibly with the projections. Then `cP` is a limit cone. -/
noncomputable def isLimitOfIsPullback
    (hP : ∀ j, IsPullback (p₁.app j) (p₂.app j) (f.app j) (g.app j))
    (hPc : IsPullback p₁c p₂c fc gc)
    (hp₁ : ∀ j, cP.π.app j ≫ p₁.app j = p₁c ≫ cX.π.app j)
    (hp₂ : ∀ j, cP.π.app j ≫ p₂.app j = p₂c ≫ cY.π.app j)
    (hf : ∀ j, cX.π.app j ≫ f.app j = fc ≫ cS.π.app j)
    (hg : ∀ j, cY.π.app j ≫ g.app j = gc ≫ cS.π.app j)
    (hX : IsLimit cX) (hY : IsLimit cY) (hS : IsLimit cS) : IsLimit cP :=
  have w (s : Cone P) : hX.lift ((Cone.postcompose p₁).obj s) ≫ fc =
      hY.lift ((Cone.postcompose p₂).obj s) ≫ gc :=
    hS.hom_ext fun j ↦ by
      simp only [Category.assoc, ← hf, ← hg, IsLimit.fac_assoc, Cone.postcompose_obj_π,
        NatTrans.comp_app, (hP j).w]
  { lift s := hPc.lift _ _ (w s)
    fac s j := (hP j).hom_ext
      (by simp only [Category.assoc, hp₁, IsPullback.lift_fst_assoc, IsLimit.fac,
        Cone.postcompose_obj_π, NatTrans.comp_app])
      (by simp only [Category.assoc, hp₂, IsPullback.lift_snd_assoc, IsLimit.fac,
        Cone.postcompose_obj_π, NatTrans.comp_app])
    uniq s m hm := hPc.hom_ext
      (hX.hom_ext fun j ↦ by
        simp only [Category.assoc, ← hp₁, IsPullback.lift_fst, IsLimit.fac,
          Cone.postcompose_obj_π, NatTrans.comp_app, ← hm, Category.assoc])
      (hY.hom_ext fun j ↦ by
        simp only [Category.assoc, ← hp₂, IsPullback.lift_snd, IsLimit.fac,
          Cone.postcompose_obj_π, NatTrans.comp_app, ← hm, Category.assoc]) }

end

variable [HasPullbacks C] (f : X ⟶ S) (g : Y ⟶ S)

/-- The fibre product of two diagrams over a third is computed objectwise. -/
lemma isPullback_pullback_app (j : J) :
    IsPullback ((pullback.fst f g).app j) ((pullback.snd f g).app j) (f.app j) (g.app j) :=
  (IsPullback.of_hasPullback f g).map ((evaluation J C).obj j)

variable {f g} {cX : Cone X} {cY : Cone Y} {cS : Cone S} {fc : cX.pt ⟶ cS.pt}
  {gc : cY.pt ⟶ cS.pt}

/-- The fibre product of cones over diagrams: cones over `X`, `Y` and `S` compatible with
`f : X ⟶ S` and `g : Y ⟶ S` induce a cone over the fibre product of `X` and `Y` over `S`, whose
point is the fibre product of their points. -/
noncomputable abbrev conePullback (hf : ∀ j, cX.π.app j ≫ f.app j = fc ≫ cS.π.app j)
    (hg : ∀ j, cY.π.app j ≫ g.app j = gc ≫ cS.π.app j) : Cone (pullback f g) where
  pt := pullback fc gc
  π := pullback.lift ((Functor.const J).map (pullback.fst fc gc) ≫ cX.π)
    ((Functor.const J).map (pullback.snd fc gc) ≫ cY.π) (by
      ext j
      simp only [NatTrans.comp_app, Functor.const_map_app, Category.assoc, hf, hg,
        pullback.condition_assoc])

variable (hf : ∀ j, cX.π.app j ≫ f.app j = fc ≫ cS.π.app j)
  (hg : ∀ j, cY.π.app j ≫ g.app j = gc ≫ cS.π.app j)

lemma conePullback_π_app_fst (j : J) :
    (conePullback hf hg).π.app j ≫ (pullback.fst f g).app j =
      pullback.fst fc gc ≫ cX.π.app j :=
  NatTrans.congr_app (pullback.lift_fst ((Functor.const J).map (pullback.fst fc gc) ≫ cX.π) _ _) j

lemma conePullback_π_app_snd (j : J) :
    (conePullback hf hg).π.app j ≫ (pullback.snd f g).app j =
      pullback.snd fc gc ≫ cY.π.app j :=
  NatTrans.congr_app (pullback.lift_snd _ ((Functor.const J).map (pullback.snd fc gc) ≫ cY.π) _) j

/-- The fibre product of limit cones is a limit cone. -/
noncomputable def isLimitConePullback (hX : IsLimit cX) (hY : IsLimit cY) (hS : IsLimit cS) :
    IsLimit (conePullback hf hg) :=
  isLimitOfIsPullback (isPullback_pullback_app f g) (IsPullback.of_hasPullback fc gc)
    (conePullback_π_app_fst hf hg) (conePullback_π_app_snd hf hg) hf hg hX hY hS

end CategoryTheory.Limits
