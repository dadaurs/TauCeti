/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
import TauCeti.CategoryTheory.Monoidal.Closed.Cartesian

/-!
# Functoriality of simplicial sets of lifts

For `f : K ⟶ B`, the simplicial set `ihomOver p f` of maps from `K` to `E` over `B` is functorial
in the simplicial set `p : E ⟶ B` over `B`, and it preserves pullbacks in this variable.

## Main definitions and results

* `SSet.ihomOver.map`: the map induced by a map over `B`.
* `SSet.ihomOver.isPullback_map`: simplicial sets of lifts preserve pullbacks over `B`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite

namespace SSet.ihomOver

variable {K B E E' E'' : SSet.{u}} {p : E ⟶ B} {p' : E' ⟶ B} {p'' : E'' ⟶ B}

/-- The map between simplicial sets of lifts induced by a map over the base. -/
noncomputable def map (g : E ⟶ E') (hg : g ≫ p' = p) (f : K ⟶ B) :
    (ihomOver p f : SSet) ⟶ ihomOver p' f :=
  homEquiv.symm ⟨(homEquiv (𝟙 _)).val ≫ g, by rw [Category.assoc, hg, (homEquiv _).property]⟩

lemma homEquiv_comp_map_coe (g : E ⟶ E') (hg : g ≫ p' = p) (f : K ⟶ B) {Z : SSet.{u}}
    (φ : Z ⟶ ihomOver p f) : (homEquiv (φ ≫ map g hg f)).val = (homEquiv φ).val ≫ g := by
  rw [homEquiv_comp_coe, map, Equiv.apply_symm_apply, ← Category.assoc, ← homEquiv_comp_coe,
    Category.comp_id]

lemma obj₀Equiv_map_app_coe (g : E ⟶ E') (hg : g ≫ p' = p) (f : K ⟶ B)
    (v : (ihomOver p f : SSet) _⦋0⦌) :
    (obj₀Equiv ((map g hg f).app _ v)).val = (obj₀Equiv v).val ≫ g := by
  rw [obj₀Equiv_app_coe, ← Category.id_comp (map g hg f), homEquiv_comp_map_coe,
    ← Category.assoc, ← obj₀Equiv_app_coe]
  rfl

lemma hom_ext {Z : SSet.{u}} {f : K ⟶ B} {φ ψ : Z ⟶ ihomOver p f}
    (h : (homEquiv φ).val = (homEquiv ψ).val) : φ = ψ :=
  homEquiv.injective (Subtype.ext h)

@[reassoc]
lemma map_comp_map (g : E ⟶ E') (hg : g ≫ p' = p) (g' : E' ⟶ E'') (hg' : g' ≫ p'' = p')
    (f : K ⟶ B) :
    map g hg f ≫ map g' hg' f = map (g ≫ g') (by rw [Category.assoc, hg', hg]) f := by
  refine hom_ext ?_
  rw [← Category.id_comp (map g hg f), Category.assoc, ← Category.assoc, homEquiv_comp_map_coe,
    homEquiv_comp_map_coe, ← Category.id_comp (map (g ≫ g') _ f), homEquiv_comp_map_coe,
    Category.assoc]

/-- Simplicial sets of lifts preserve pullbacks over the base. -/
theorem isPullback_map {P E₁ E₂ E₀ : SSet.{u}} {p : P ⟶ B} {p₁ : E₁ ⟶ B} {p₂ : E₂ ⟶ B}
    {p₀ : E₀ ⟶ B} {a₁ : P ⟶ E₁} {a₂ : P ⟶ E₂} {b₁ : E₁ ⟶ E₀} {b₂ : E₂ ⟶ E₀}
    (h : IsPullback a₁ a₂ b₁ b₂) (ha₁ : a₁ ≫ p₁ = p) (ha₂ : a₂ ≫ p₂ = p) (hb₁ : b₁ ≫ p₀ = p₁)
    (hb₂ : b₂ ≫ p₀ = p₂) (f : K ⟶ B) :
    IsPullback (map a₁ ha₁ f) (map a₂ ha₂ f) (map b₁ hb₁ f) (map b₂ hb₂ f) := by
  have lift {Z : SSet.{u}} {z₁ : Z ⟶ ihomOver p₁ f} {z₂ : Z ⟶ ihomOver p₂ f}
      (hz : z₁ ≫ map b₁ hb₁ f = z₂ ≫ map b₂ hb₂ f) :
      ∃ m : Z ⟶ ihomOver p f, m ≫ map a₁ ha₁ f = z₁ ∧ m ≫ map a₂ ha₂ f = z₂ := by
    have hz' : (homEquiv z₁).val ≫ b₁ = (homEquiv z₂).val ≫ b₂ := by
      rw [← homEquiv_comp_map_coe _ hb₁, hz, homEquiv_comp_map_coe]
    refine ⟨homEquiv.symm ⟨h.lift _ _ hz', ?_⟩, hom_ext ?_, hom_ext ?_⟩
    · rw [← ha₁, h.lift_fst_assoc, (homEquiv z₁).property]
    · rw [homEquiv_comp_map_coe, Equiv.apply_symm_apply, h.lift_fst]
    · rw [homEquiv_comp_map_coe, Equiv.apply_symm_apply, h.lift_snd]
  refine ⟨⟨by simp only [map_comp_map, h.w]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ (lift s.condition).choose) (fun s ↦ (lift s.condition).choose_spec.1)
    (fun s ↦ (lift s.condition).choose_spec.2) fun s m h₁ h₂ ↦ hom_ext (h.hom_ext ?_ ?_)⟩⟩
  · rw [← homEquiv_comp_map_coe _ ha₁, ← homEquiv_comp_map_coe _ ha₁, h₁,
      (lift s.condition).choose_spec.1]
  · rw [← homEquiv_comp_map_coe _ ha₂, ← homEquiv_comp_map_coe _ ha₂, h₂,
      (lift s.condition).choose_spec.2]

end SSet.ihomOver

end
