/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InnerFibration
public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import TauCeti.AlgebraicTopology.SimplicialNerve.HornThickening.Gluing

/-!
# Simplicial nerves of local Kan fibrations

Let `F : C ⥤ D` be a simplicial functor all of whose maps of mapping simplicial sets are Kan
fibrations. Then the map of simplicial nerves induced by `F` is an inner fibration. For `D` the
terminal simplicial category this says that the simplicial nerve of a locally Kan simplicial
category is a quasicategory.

A lifting problem of an inner horn against `N(F)` is a simplicial functor `C[Λ^{n+2}_i] ⥤ C`
together with an extension of its image to `C[Δ^{n+2}] ⥤ D`, and the only mapping simplicial set of
`C[Λ^{n+2}_i]` that differs from that of `C[Δ^{n+2}]` is the one from the first to the last vertex,
where the inclusion is anodyne (`TauCeti.HornThickening.exists_relative_extension`).

## References

* J. Lurie, *Higher Topos Theory*, Remark 1.1.5.11 and Proposition 2.4.1.10.
-/

public section

open CategoryTheory EnrichedCategory SSet Simplicial Opposite

universe v u

namespace CategoryTheory.SimplicialNerve

open TauCeti

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D]

private lemma yonedaEquiv_face {X : SSet.{u}} {n : ℕ} {i : Fin (n + 3)}
    (σ₀ : (Λ[n + 2, i] : SSet.{u}) ⟶ X) (j : Fin (n + 3)) (hj : j ≠ i) :
    SSet.yonedaEquiv (horn.ι i j hj ≫ σ₀) = σ₀.app _ (horn.face i j hj) := by
  rw [SSet.yonedaEquiv_comp, horn.yonedaEquiv_ι]

private lemma yonedaEquiv_δ_comp {X : SSet.{u}} {n : ℕ} (f : Δ[n + 1] ⟶ X) (j : Fin (n + 2)) :
    SSet.yonedaEquiv (stdSimplex.δ j ≫ f) = X.δ j (SSet.yonedaEquiv f) := by
  rw [← SSet.yonedaEquiv.symm_apply_apply f, stdSimplex.δ_comp_yonedaEquiv_symm,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

open SSet.modelCategoryQuillen in
/-- **The simplicial nerve of a local Kan fibration is an inner fibration.** If the maps of mapping
simplicial sets induced by a simplicial functor `F` are Kan fibrations, then the map of simplicial
nerves induced by `F` is an inner fibration. -/
theorem innerFibration_simplicialNerveMap (F : EnrichedFunctor SSet.{v} C D)
    (hF : ∀ x y, HomotopicalAlgebra.Fibration (F.map x y)) :
    InnerFibration (simplicialNerveMap F) := by
  refine ⟨fun _ _ _ hj ↦ ?_⟩
  obtain @⟨n, i, h₀, h₁⟩ := hj
  refine ⟨fun {t b} sq ↦ ?_⟩
  have key (j : Fin (n + 3)) (hj : j ≠ i) (m : Fin (n + 2)) :
      SSet.yonedaEquiv (stdSimplex.δ m ≫ horn.ι i j hj ≫ t) =
        (SimplicialNerve C).δ m (t.app _ (horn.face i j hj)) := by
    rw [yonedaEquiv_δ_comp, yonedaEquiv_face]
  -- The horn is a simplicial functor on the rigidified horn.
  obtain ⟨G, hG⟩ := HornThickening.exists_desc h₀ h₁ (fun j hj ↦ t.app _ (horn.face i j hj))
    fun j k hj hk hjk ↦ by
      have := congrArg SSet.yonedaEquiv
        ((horn.isCompatible_iff _).1 (horn.IsCompatible.of_hom t) j k hj hk hjk)
      rwa [key, key] at this
  obtain ⟨T, rfl⟩ := SSet.yonedaEquiv.symm.surjective b
  have hT : (HornThickening.ι _ _).comp SSet T = G.comp SSet F := by
    refine HornThickening.enrichedFunctor_ext h₀ h₁ fun j hj ↦ ?_
    have h₁ : (SimplicialNerve D).δ j T =
        (simplicialNerveMap F).app _ (t.app _ (horn.face i j hj)) := by
      rw [← yonedaEquiv_face, ← SSet.yonedaEquiv_comp, Category.assoc, sq.w, horn.ι_ι_assoc,
        yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    rw [simplicialNerveMap_app] at h₁
    refine (congrArg (fun K ↦ EnrichedFunctor.comp SSet K T)
      (HornThickening.δ_comp_ι j hj)).trans (Eq.trans h₁ ?_)
    exact congrArg (fun K ↦ EnrichedFunctor.comp SSet K F) (hG j hj).symm
  obtain ⟨H, hHG, hHT⟩ : ∃ H : (SimplicialNerve C) _⦋n + 2⦌,
      (HornThickening.ι _ _).comp SSet H = G ∧ (simplicialNerveMap F).app _ H = T := by
    obtain ⟨H, hHG, hHT⟩ := HornThickening.exists_relative_extension
      (c := (⟨i⟩ : ULift.{v} (Fin (n + 3))))
      (bot_lt_iff_ne_bot.2 fun h ↦ h₀.ne' (congrArg ULift.down h))
      (lt_top_iff_ne_top.2 fun h ↦ h₁.ne (congrArg ULift.down h)) F G (hF _ _) T hT
    exact ⟨H, hHG, (simplicialNerveMap_app F (op ⦋n + 2⦌) H).trans hHT⟩
  refine ⟨⟨SSet.yonedaEquiv.symm H, horn.hom_ext' fun j hj ↦ SSet.yonedaEquiv.injective ?_,
    SSet.yonedaEquiv.injective ?_⟩⟩
  · rw [horn.ι_ι_assoc, yonedaEquiv_δ_comp, Equiv.apply_symm_apply, yonedaEquiv_face]
    refine Eq.trans ?_ (hG j hj)
    rw [← hHG]
    exact (congrArg (fun K ↦ EnrichedFunctor.comp SSet K H) (HornThickening.δ_comp_ι j hj)).symm
  · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hHT]

end CategoryTheory.SimplicialNerve

end
