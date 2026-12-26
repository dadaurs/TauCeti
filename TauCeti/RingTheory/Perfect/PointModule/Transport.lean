/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.PointModule.Basic

import TauCeti.RingTheory.Perfect.PointModule.HomGluing

/-!
# Transport of sections of modules on functors of perfect rings

Let `M` be a module on a functor `G` of perfect rings, and `η : F ⟶ G` a map of functors. A section
of `η^* M` has a value in `M_{η x}` for each point `x` of `F`. If two maps `η`, `θ` are equal, but
not by definition, then the values of sections of `η^* M` and `θ^* M` are compared by the transition
maps of `M` along identities of rings. This file has lemmas which transport sections and
isomorphisms in this way. They are used to pass from a functor to a scheme that represents it, and
back.

## Main declarations

* `TauCeti.PointModule.restrictIdEquiv`: the transition map along the identity between equal points,
  as a linear equivalence.
* `TauCeti.PointModule.restrict_restrict_id_eval`: the transition maps on the values of a section of
  a pullback, read at any point which is equal to the image point.
* `TauCeti.PointModule.exists_section_eval_eq_of_surjective`: extension of sections along a
  commutative square of maps of functors.
* `TauCeti.PointModule.surjective_pullbackSection`: every section of the pullback of a module along
  an isomorphism of functors is the pullback of a section.
* `TauCeti.PointModule.nonempty_iso_pullback_inv`: `e^* N ≅ M` gives `N ≅ (e⁻¹)^* M` for an
  isomorphism `e` of functors.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F G : PerfAlg.{u} p ⥤ Type u}

/-- The transition map along the identity between two equal points, as a linear equivalence. -/
noncomputable def restrictIdEquiv (M : PointModule F) {A : PerfAlg.{u} p} {x y : F.obj A}
    (h : F.map (𝟙 A) x = y) : M.value x ≃ₗ[A.obj] M.value y where
  toFun a := M.restrict (𝟙 A) h a
  map_add' := map_add _
  map_smul' r a := M.restrict_smul (𝟙 A) h r a
  invFun a := M.restrict (𝟙 A) (y := x) (by simpa using h.symm) a
  left_inv a := by
    obtain rfl : x = y := by simpa using h
    exact (M.restrict_id x _ _).trans (M.restrict_id x _ a)
  right_inv a := by
    obtain rfl : x = y := by simpa using h
    exact (M.restrict_id x _ _).trans (M.restrict_id x _ a)

/-- `TauCeti.PointModule.restrictIdEquiv` is the transition map along the identity. -/
@[simp]
theorem restrictIdEquiv_apply (M : PointModule F) {A : PerfAlg.{u} p} {x y : F.obj A}
    (h : F.map (𝟙 A) x = y) (a : M.value x) : M.restrictIdEquiv h a = M.restrict (𝟙 A) h a :=
  (rfl)

/-- The inverse of `TauCeti.PointModule.restrictIdEquiv` is the transition map along the identity in
the other direction. -/
@[simp]
theorem restrictIdEquiv_symm (M : PointModule F) {A : PerfAlg.{u} p} {x y : F.obj A}
    (h : F.map (𝟙 A) x = y) :
    (M.restrictIdEquiv h).symm = M.restrictIdEquiv (by simpa using h.symm) :=
  (rfl)

/-- Let `s` be a section of the pullback of `M` along `η : F ⟶ G`, and let `x` be the image of
`c ∈ F(A)`. The image of `s c ∈ M_x` under the transition map along `g : A ⟶ B` is the value of `s`
at the image of `c` in `F(B)`. The points `x` and `y` are variables, because the values of two
sections are compared at points which are equal but not by definition. -/
theorem restrict_restrict_id_eval {M : PointModule G} {η : F ⟶ G}
    (s : ((pullback η).obj M).sections) {A B : PerfAlg.{u} p}
    (g : A ⟶ B) (c : F.obj A) {x : G.obj A} {y : G.obj B}
    (h : G.map (𝟙 A) (η.app A c) = x) (hy : G.map g x = y)
    (h' : G.map (𝟙 B) (η.app B (F.map g c)) = y) :
    M.restrict g hy (M.restrict (𝟙 A) h (eval s c)) = M.restrict (𝟙 B) h' (eval s (F.map g c)) :=
  (M.restrict_restrict_eq_of_comp_eq (by simp) h hy (η.naturality_apply g c).symm h' _).trans
    (congrArg (M.restrict (𝟙 B) h')
      ((restrict_pullback η M g rfl (eval s c)).symm.trans (restrict_eval s g rfl)))

/-- A section of `η^* M` is a section of `θ^* M` if `η = θ`, with the same values. -/
private theorem exists_section_of_eq {η θ : F ⟶ G} (h : η = θ) {M : PointModule G}
    (s : ((pullback η).obj M).sections) :
    ∃ t : ((pullback θ).obj M).sections, ∀ (A : PerfAlg.{u} p) (x : F.obj A)
      (hx : G.map (𝟙 A) (η.app A x) = θ.app A x),
      eval t x = M.restrict (𝟙 A) hx (eval s x) := by
  subst h
  exact ⟨s, fun A x hx ↦ (M.restrict_id _ hx _).symm⟩

/-- Let `σ`, `ι`, `g`, `ψ` form a commutative square of maps of functors, and let `M` be a module on
the target. If the sections of `ψ^* M` restrict surjectively along `g`, then for every section `t`
of `ι^* M` there is a section of `ψ^* M` with the same pullback to the source of the square. -/
theorem exists_section_eval_eq_of_surjective {F' G' : PerfAlg.{u} p ⥤ Type u} {σ : F' ⟶ G'}
    {ι : G' ⟶ G} {g : F' ⟶ F} {ψ : F ⟶ G} (h : σ ≫ ι = g ≫ ψ) {M : PointModule G}
    (hg : Function.Surjective (pullbackSection g (M := (pullback ψ).obj M)))
    (t : ((pullback ι).obj M).sections) :
    ∃ s : ((pullback ψ).obj M).sections, ∀ (A : PerfAlg.{u} p) (y : F'.obj A)
      (hy : G.map (𝟙 A) (ψ.app A (g.app A y)) = ι.app A (σ.app A y)),
        M.restrict (𝟙 A) hy (eval s (g.app A y)) = eval t (σ.app A y) := by
  obtain ⟨u, hu⟩ := exists_section_of_eq h (pullbackSection σ t)
  obtain ⟨s, rfl⟩ := hg u
  refine ⟨s, fun A y hy ↦ ?_⟩
  have hy' : G.map (𝟙 A) (ι.app A (σ.app A y)) = ψ.app A (g.app A y) := by
    rw [← hy, Functor.map_id_apply, Functor.map_id_apply]
  have h₁ : eval s (g.app A y) = M.restrict (𝟙 A) hy' (eval t (σ.app A y)) :=
    (eval_pullbackSection g s y).symm.trans ((hu A y hy').trans
      (congrArg _ (eval_pullbackSection σ t y)))
  exact (congrArg _ h₁).trans ((M.restrictIdEquiv hy).apply_symm_apply _)

/-- Every section of the pullback `η^* M` along an isomorphism `η` of functors is the pullback of a
section of `M`. -/
theorem surjective_pullbackSection (η : F ⟶ G) [IsIso η] (M : PointModule G) :
    Function.Surjective (pullbackSection η (M := M)) := by
  intro s
  obtain ⟨t, ht⟩ := exists_section_of_eq (M := M) (IsIso.inv_hom_id η) (pullbackSection (inv η) s)
  have hinv {A : PerfAlg.{u} p} (x : F.obj A) : (inv η).app A (η.app A x) = x :=
    congr($(IsIso.hom_inv_id η).app A x)
  refine ⟨t, sections_ext fun A x ↦ ?_⟩
  have hx : F.map (𝟙 A) ((inv η).app A (η.app A x)) = x := by
    rw [Functor.map_id_apply, hinv]
  have hx' : G.map (𝟙 A) (η.app A ((inv η).app A (η.app A x))) = η.app A x := by
    rw [Functor.map_id_apply, hinv]
  refine (eval_pullbackSection η t x).trans ((ht A _ hx').trans ?_)
  exact (congrArg (M.restrict (𝟙 A) hx') (eval_pullbackSection (inv η) s _)).trans
    ((restrict_pullback η M (𝟙 A) hx _).symm.trans (restrict_eval s _ hx))

/-- Let `e : F ≅ G`. If the pullback of `N` along `e` is isomorphic to `M`, then `N` is isomorphic
to the pullback of `M` along the inverse of `e`. -/
theorem nonempty_iso_pullback_inv (e : F ≅ G) {M : PointModule F} {N : PointModule G}
    (h : Nonempty ((pullback e.hom).obj N ≅ M)) : Nonempty (N ≅ (pullback e.inv).obj M) := by
  have hN : Nonempty (N ≅ (pullback (e.inv ≫ e.hom)).obj N) := by
    rw [e.inv_hom_id]
    exact ⟨Iso.refl _⟩
  exact hN.map2 (fun e₁ e₂ ↦ e₁ ≪≫ (pullbackComp e.inv e.hom).app N ≪≫
    (pullback e.inv).mapIso e₂) h

end TauCeti.PointModule
