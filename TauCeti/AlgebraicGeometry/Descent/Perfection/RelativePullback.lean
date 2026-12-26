/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.Perfection.PointModule

import TauCeti.Algebra.Category.Ring.Pushout.Perfect
import TauCeti.RingTheory.Perfect.PointModule.HomGluing
import TauCeti.RingTheory.Perfect.PointModule.Transport
import TauCeti.RingTheory.RingHom.VCover.BaseChange

/-!
# Descent of pullbacks of vector bundles along v-locally surjective maps

Let `η : F ⟶ G` and `θ : F ⟶ H` be maps of functors on perfect rings in which `p = 0`, such that
any two points of `F` with the same image in `G` have the same image in `H`. If `M` is a vector
bundle on `H`, then the value of the pullback `θ^* M` at a point `y` of `F` depends only on the
image of `y` in `G`. If `η` is v-locally surjective, then `θ^* M` comes from a vector bundle on `G`
(`TauCeti.IsVLocallySurjective.exists_pullback_iso_pullback`).

An example is the map `η : Hom(B, -) ⟶ Hom(A, -)` given by a v-cover `A ⟶ B`
(`TauCeti.isVLocallySurjective_coyoneda_map`). Then `θ` is a point `x ∈ H(B)` whose images under any
two maps `B ⟶ C` which agree on `A` are equal, and the statement says that the value `M_x` descends
to `A`, even if the point `x` is not known to descend.

## Main results

* `TauCeti.isVLocallySurjective_coyoneda_map`: v-covers give v-locally surjective maps of
  represented functors.
* `TauCeti.IsVLocallySurjective.exists_pullback_iso_pullback`: descent of pullbacks.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (v-descent for vector bundles on perfect schemes) and Section 8.
-/

public section

open CategoryTheory Opposite TauCeti.PerfAlg

universe u

namespace TauCeti

variable {p : ℕ} {A B : PerfAlg.{u} p}

section Datum

variable {F G H : PerfAlg.{u} p ⥤ Type u} {η : F ⟶ G} {θ : F ⟶ H}

/-- If `θ : F ⟶ H` identifies the points of `F` which have the same image under `η : F ⟶ G`, then
the pullback along `θ` of a module on `H` has a descent datum relative to `η`. -/
private noncomputable def descentDatum (M : PointModule H)
    (h : ∀ {A : PerfAlg.{u} p} {y y' : F.obj A}, η.app A y = η.app A y' →
      θ.app A y = θ.app A y') : PointModule.DescentDatum η ((PointModule.pullback θ).obj M) where
  hom y y' e := ModuleCat.ofHom (M.restrictIdEquiv (by simp [h e])).toLinearMap
  restrict_hom f y y' e e' m := by
    have h₁ : H.map f (θ.app _ y') = θ.app _ (F.map f y') := (θ.naturality_apply f y').symm
    have h₂ : H.map f (θ.app _ y) = θ.app _ (F.map f y) := (θ.naturality_apply f y).symm
    refine (congrArg _ (M.restrictIdEquiv_apply _ m)).trans
      ((PointModule.restrict_pullback θ M f rfl _).trans (.trans ?_
        ((M.restrictIdEquiv_apply _ _).trans
          (congrArg _ (PointModule.restrict_pullback θ M f rfl m))).symm))
    exact M.restrict_restrict_eq_of_comp_eq (by simp) _ h₁ h₂ _ m
  hom_self y m := (M.restrictIdEquiv_apply _ m).trans (M.restrict_id _ _ m)
  hom_hom y₁ y₂ y₃ e e' m := by
    refine (M.restrictIdEquiv_apply _ _).trans (.trans (congrArg _ (M.restrictIdEquiv_apply _ m))
      (.trans ?_ (M.restrictIdEquiv_apply _ m).symm))
    exact M.restrict_restrict_of_comp_eq (by simp) _ _ _ m

/-- The definition of the maps of `descentDatum M h`. -/
private theorem descentDatum_hom_apply (M : PointModule H)
    (h : ∀ {A : PerfAlg.{u} p} {y y' : F.obj A}, η.app A y = η.app A y' →
      θ.app A y = θ.app A y') {y y' : F.obj A} (e : η.app A y = η.app A y')
    (e' : H.map (𝟙 A) (θ.app A y) = θ.app A y') (m : M.value (θ.app A y)) :
    (descentDatum M h).hom y y' e m = M.restrict (𝟙 A) e' m :=
  M.restrictIdEquiv_apply e' m

/-- A map which commutes with the identifications given by the descent data commutes with all
transition maps. -/
private theorem appAt_restrict_eq_restrict_appAt {N : PointModule G} {M : PointModule H}
    {h : ∀ {A : PerfAlg.{u} p} {y y' : F.obj A}, η.app A y = η.app A y' → θ.app A y = θ.app A y'}
    {φ : (PointModule.pullback η).obj N ⟶ (PointModule.pullback θ).obj M}
    (hφ : ∀ {A : PerfAlg.{u} p} (y y' : F.obj A) (e : η.app A y = η.app A y')
      (e' : G.map (𝟙 A) (η.app A y) = η.app A y') (m : N.value (η.app A y)),
      PointModule.appAt φ y' (N.restrict (𝟙 A) e' m) =
        (descentDatum M h).hom y y' e (PointModule.appAt φ y m))
    (c : A ⟶ B) {y : F.obj A} {y' : F.obj B} (e : G.map c (η.app A y) = η.app B y')
    (e' : H.map c (θ.app A y) = θ.app B y') (m : N.value (η.app A y)) :
    PointModule.appAt φ y' (N.restrict c e m) = M.restrict c e' (PointModule.appAt φ y m) := by
  have e₁ : G.map c (η.app A y) = η.app B (F.map c y) := (η.naturality_apply c y).symm
  have e₂ : H.map c (θ.app A y) = θ.app B (F.map c y) := (θ.naturality_apply c y).symm
  -- First move along `c`, then compare the points `F(c) y` and `y'`.
  have H₁ : PointModule.appAt φ (F.map c y) (N.restrict c e₁ m) =
      M.restrict c e₂ (PointModule.appAt φ y m) :=
    ((congrArg _ (PointModule.restrict_pullback η N c rfl m)).symm.trans
      (PointModule.appAt_restrict φ c rfl m)).trans (PointModule.restrict_pullback θ M c rfl _)
  have e₃ : H.map (𝟙 B) (θ.app B (F.map c y)) = θ.app B y' := by simp [← e₂, e']
  rw [← N.restrict_restrict_of_comp_eq (Category.comp_id c) e₁ (by simp [← e₁, e]) e m]
  refine (hφ _ _ (e₁.symm.trans e) _ _).trans ((descentDatum_hom_apply M h _ e₃ _).trans ?_)
  exact (congrArg _ H₁).trans (M.restrict_restrict_of_comp_eq (Category.comp_id c) e₂ e₃ e' _)

end Datum

variable [Fact p.Prime]

/-- If `f : A ⟶ B` is a v-cover, then the map `Hom(B, -) ⟶ Hom(A, -)` of functors on perfect rings
is v-locally surjective. -/
theorem isVLocallySurjective_coyoneda_map {f : A ⟶ B} (hf : f.hom.hom.IsVCover) :
    IsVLocallySurjective (coyoneda.map f.op) := by
  refine isVLocallySurjective_iff.mpr fun C (q : A ⟶ C) ↦ ?_
  let := f.hom.hom.toAlgebra
  let := q.hom.hom.toAlgebra
  have h : (RingHom.pi fun _ : Unit ↦ algebraMap A.obj B.obj).IsVCover :=
    .of_comp (g := Pi.evalRingHom _ ()) hf
  exact ⟨Unit, inferInstance, fun _ ↦ tensorObj A C B, fun _ ↦ tensorInl A C B,
    RingHom.IsVCover.pi_algebraMap_tensorProduct h, fun _ ↦ ⟨tensorInr A C B,
      (isPushout_tensorObj (f := q) (g := f) rfl rfl).w.symm⟩⟩

/-- **Descent of pullbacks of vector bundles.** Let `η : F ⟶ G` be v-locally surjective, and let
`θ : F ⟶ H` identify the points of `F` which have the same image under `η`. For a vector bundle `M`
of rank `r` on `H` there is a vector bundle `N` of rank `r` on `G` with an isomorphism
`η^* N ≅ θ^* M`. This isomorphism carries the transition maps of `N` between the images of points of
`F` to those of `M`, also for points of `F` which are only related through their images. -/
theorem IsVLocallySurjective.exists_pullback_iso_pullback {F G H : PerfAlg.{u} p ⥤ Type u}
    {η : F ⟶ G} {θ : F ⟶ H} (hη : IsVLocallySurjective η)
    (hθ : ∀ {A : PerfAlg.{u} p} (y y' : F.obj A), η.app A y = η.app A y' →
      θ.app A y = θ.app A y') {M : PointModule H} {r : ℕ} (hM : M.IsVectorBundle r) :
    ∃ (N : PointModule G) (_ : N.IsVectorBundle r)
      (φ : (PointModule.pullback η).obj N ≅ (PointModule.pullback θ).obj M),
      ∀ {A B : PerfAlg.{u} p} (c : A ⟶ B) (y : F.obj A) (y' : F.obj B)
        (e : G.map c (η.app A y) = η.app B y') (e' : H.map c (θ.app A y) = θ.app B y')
        (m : N.value (η.app A y)),
        PointModule.appAt φ.hom y' (N.restrict c e m) =
          M.restrict c e' (PointModule.appAt φ.hom y m) := by
  obtain ⟨N, hN, φ, hφ⟩ := hη.exists_pullback_iso (hM.pullback θ) (descentDatum M (hθ _ _))
  exact ⟨N, hN, φ, fun c _ _ e e' m ↦ appAt_restrict_eq_restrict_appAt hφ c e e' m⟩

end TauCeti
