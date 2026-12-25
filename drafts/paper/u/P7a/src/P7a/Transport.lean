/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.PointModule.Basic

/-!
# Transport of sections of modules on functors of perfect rings

Let `M` be a module on a functor `G` of perfect rings, and `η : F ⟶ G` a map of functors. A section
of `η^* M` has a value in `M_{η x}` for each point `x` of `F`. If two maps `η`, `θ` are equal, but
not by definition, then the values of sections of `η^* M` and `θ^* M` are compared by the transition
maps of `M` along identities of rings. This file has lemmas which transport sections and
isomorphisms in this way.

## Main results

* `TauCeti.PointModule.exists_linearEquiv_eq_restrict_id`: the transition map along the identity
  between equal points is a linear equivalence.
* `TauCeti.PointModule.exists_section_eval_eq_of_surjective`: sections along a commutative square of
  maps of functors.
* `TauCeti.PointModule.exists_pullbackSection_inv_eq`,
  `TauCeti.PointModule.nonempty_iso_pullback_inv`: sections and modules on isomorphic functors. They
  are used to pass from a functor to a scheme that represents it, and back.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F G : PerfAlg.{u} p ⥤ Type u}

/-- The transition maps along the identity between two equal points are inverse to each other. -/
private theorem restrict_id_restrict_id (M : PointModule F) {A : PerfAlg.{u} p} {x y : F.obj A}
    (h : F.map (𝟙 A) x = y) (h' : F.map (𝟙 A) y = x) (a : M.value x) :
    (M.restrict (𝟙 A) h' (M.restrict (𝟙 A) h a) : M.value x) = a := by
  obtain rfl : x = y := (F.map_id_apply _ x).symm.trans h
  rw [restrict_id, restrict_id]

/-- The transition map along the identity between two equal points is a linear equivalence. -/
theorem exists_linearEquiv_eq_restrict_id (M : PointModule F) {A : PerfAlg.{u} p} {x y : F.obj A}
    (h : F.map (𝟙 A) x = y) :
    ∃ e : M.value x ≃ₗ[A.obj] M.value y, ∀ a, e a = M.restrict (𝟙 A) h a := by
  obtain rfl : x = y := (F.map_id_apply _ x).symm.trans h
  exact ⟨.refl _ _, fun a ↦ (M.restrict_id _ h a).symm⟩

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
  exact (congrArg _ h₁).trans (M.restrict_id_restrict_id hy' hy _)

/-- Every section of the pullback `e⁻¹^* M` along an isomorphism `e : F ≅ G` is the pullback of a
section of `M`. -/
theorem exists_pullbackSection_inv_eq (e : F ≅ G) {M : PointModule F}
    (s : ((pullback e.inv).obj M).sections) : ∃ t : M.sections, pullbackSection e.inv t = s := by
  obtain ⟨t, ht⟩ := exists_section_of_eq (M := M) e.hom_inv_id (pullbackSection e.hom s)
  refine ⟨t, sections_ext fun A x ↦ ?_⟩
  have hx : F.map (𝟙 A) (e.inv.app A (e.hom.app A (e.inv.app A x))) = e.inv.app A x := by
    rw [Functor.map_id_apply]
    exact e.hom_inv_id_app_apply A _
  have hx' : G.map (𝟙 A) (e.hom.app A (e.inv.app A x)) = x := by
    rw [Functor.map_id_apply]
    exact e.inv_hom_id_app_apply A x
  refine (eval_pullbackSection e.inv t x).trans ((ht A _ hx).trans ?_)
  exact (congrArg (M.restrict (𝟙 A) hx) (eval_pullbackSection e.hom s _)).trans
    ((restrict_pullback e.inv M (𝟙 A) hx' _).symm.trans (restrict_eval s _ hx'))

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
