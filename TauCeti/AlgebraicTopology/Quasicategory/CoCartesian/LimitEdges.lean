/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.LimitCone
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling

/-!
# Limits of coCartesian edges

Let `p : X ⟶ S` be a coCartesian fibration and `e : s ⟶ t` an edge of `S`. Consider a natural
transformation over `e` between two limit cones, in the fibres over `s` and `t`, which is given by
coCartesian edges on the diagrams. We show that its component at the cone point is coCartesian if
transport along `e` preserves the first of the two limits.

## Main results

* `SSet.IsLimitCone.isCoCartesian_component`: limits of coCartesian edges are coCartesian.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

variable {X S J K : SSet.{u}}

/-- The components of a family of `2`-simplices, whose faces opposite to `2` and `1` are given
homotopies. -/
private lemma exists_homotopy_compStruct {f g g' : K ⟶ X} (H : Homotopy f g) (H' : Homotopy f g')
    {l : K ⊗ Δ[2] ⟶ X} (h₂ : K ◁ stdSimplex.δ 2 ≫ l = H.h) (h₁ : K ◁ stdSimplex.δ 1 ≫ l = H'.h) :
    ∃ G : Homotopy g g', G.h = K ◁ stdSimplex.δ 0 ≫ l ∧ ∀ x,
      Nonempty (Edge.CompStruct (H.component x) (G.component x) (H'.component x)) := by
  have hend {k : K ⟶ X} (U : Homotopy f k) (j : Fin 3)
      (hj : K ◁ stdSimplex.δ j ≫ l = U.h) (v : Fin 2)
      (hv : stdSimplex.δ v ≫ stdSimplex.δ 0 = stdSimplex.δ 0 ≫ stdSimplex.δ j) :
      K ◁ stdSimplex.δ v ≫ K ◁ stdSimplex.δ 0 ≫ l = fst _ _ ≫ k := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc,
      hv, MonoidalCategory.whiskerLeft_comp_assoc, hj, whiskerLeft_stdSimplex_δ_zero,
      Category.assoc, U.h₁]
  have e₀ : ι₀ ≫ K ◁ stdSimplex.δ 0 ≫ l = g := by
    have := hend H 2 h₂ 1 (CosimplicialObject.δ_comp_δ _ (i := 0) (j := 1) (by decide)).symm
    rw [whiskerLeft_stdSimplex_δ_one, Category.assoc] at this
    simpa using lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫= this
  have e₁ : ι₁ ≫ K ◁ stdSimplex.δ 0 ≫ l = g' := by
    have := hend H' 1 h₁ 0 (CosimplicialObject.δ_comp_δ _ (i := 0) (j := 0) le_rfl).symm
    rw [whiskerLeft_stdSimplex_δ_zero, Category.assoc] at this
    simpa using lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫= this
  refine ⟨.mk' _ e₀ e₁, rfl, fun x ↦ ⟨.mk (yonedaEquiv (lift (const x) (𝟙 Δ[2]) ≫ l)) ?_ ?_ ?_⟩⟩
  all_goals
    rw [← stdSimplex.yonedaEquiv_δ_comp, comp_lift_assoc, comp_const, Category.comp_id,
      Homotopy.component_edge]
  · rw [← h₂, lift_whiskerLeft_assoc, Category.id_comp]
  · rw [Homotopy.mk'_h, lift_whiskerLeft_assoc, Category.id_comp]
  · rw [← h₁, lift_whiskerLeft_assoc, Category.id_comp]

/-- **Limits of coCartesian edges.** Let `Φ` be a natural transformation over an edge `e` between
cones, which is given by coCartesian edges on the diagrams. If the target is a limit cone, and
the transport along `e` of the source is a limit cone, then the component of `Φ` at the cone point
is coCartesian. -/
theorem IsLimitCone.isCoCartesian_component [IsWeaklyContractible J] [S.Quasicategory] {p : X ⟶ S}
    [CoCartesianFibration p] {s t : S _⦋0⦌} {e : Edge s t} (T : CoCartesianTransport p e)
    {χ χ' : (join J Δ[0]).op ⟶ X} (Φ : Homotopy χ χ')
    (hΦ : Φ.h ≫ p = snd _ _ ≫ yonedaEquiv.symm e.edge) (hχ' : IsLimitCone χ')
    {χ₀ : (join J Δ[0]).op ⟶ (fiber p s : SSet)} (hχ₀ : χ₀ ≫ (fiber p s).ι = χ)
    (hT : IsLimitCone (χ₀ ≫ T.functor ≫ (fiber p t).ι))
    (h : ∀ k, (Φ.component ((opFunctor.map (join.inl J Δ[0])).app _ k)).IsCoCartesian p) :
    (Φ.component (conePoint J)).IsCoCartesian p := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  let H : Homotopy χ (χ₀ ≫ T.functor ≫ (fiber p t).ι) := .mk' (χ₀ ▷ _ ≫ T.homotopy)
    (by rw [ι₀_comp_assoc, T.ι₀_homotopy, hχ₀])
    (by rw [ι₁_comp_assoc, T.ι₁_homotopy])
  have hH : H.h ≫ p = snd _ _ ≫ yonedaEquiv.symm e.edge := by
    rw [Homotopy.mk'_h, Category.assoc, T.homotopy_comp, whiskerRight_snd_assoc]
  have hc (x) : (H.component x).IsCoCartesian p := (T.isCoCartesian (χ₀.app _ x)).of_edge_eq (by
    rw [Homotopy.component_edge, Homotopy.mk'_h, lift_whiskerRight_assoc, const_comp]
    rfl)
  obtain ⟨l, h₂, h₁, hl⟩ := H.exists_lift_stdSimplex_two_of_isCoCartesian Φ
    (yonedaEquiv.symm (S.σ 1 e.edge))
    (by rw [hH, stdSimplex.δ_comp_yonedaEquiv_symm]
        exact congrArg (fun φ ↦ snd _ _ ≫ yonedaEquiv.symm φ)
          (δ_comp_σ_succ_apply (1 : Fin 2) _).symm)
    (by rw [hΦ, stdSimplex.δ_comp_yonedaEquiv_symm]
        exact congrArg (fun φ ↦ snd _ _ ≫ yonedaEquiv.symm φ)
          (δ_comp_σ_self_apply (1 : Fin 2) _).symm)
    fun x ↦ (hc x).of_edge_eq (Homotopy.component_edge _ _)
  obtain ⟨G, hG, hGc⟩ := exists_homotopy_compStruct H Φ h₂ h₁
  have hconst : (yonedaEquiv.symm (S.δ 0 (S.σ 1 e.edge)) : Δ[1] ⟶ S) = const t := by
    rw [Equiv.symm_apply_eq, yonedaEquiv_const_one, Edge.id_edge]
    exact (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) (Fin.zero_le _) _).trans
      (congrArg (S.σ 0) e.tgt_eq)
  have hGp : G.h ≫ p = const t := by
    rw [hG, Category.assoc, hl, whiskerLeft_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hconst,
      comp_const]
  have hGe (x) : ((G.component x).map p).IsEquivalence := by
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).2 (Edge.isEquivalence_id t)
    rw [Edge.map_edge, Homotopy.component_edge, ← yonedaEquiv_comp, Category.assoc, hGp, comp_const,
      yonedaEquiv_const_one]
  have hGi := hT.isEquivalence_of_homotopy G hχ' fun k ↦
    (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map _ p).2
      ⟨(hc _).right_of_compStruct (h k) (hGc _).some, hGe _⟩
  exact (hc _).of_compStruct (hGi.isCoCartesian p) (hGc _).some

end SSet
