/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexPresentation
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Preservation
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence

/-!
# Restriction along monomorphisms in `RexCardinal κ`

Let `F : X ⟶ Y` be a functor of quasicategories with `κ`-small colimits which preserves these
colimits. If `F` is a monomorphism of simplicial sets, the restriction `Hom(Y, Z) ⟶ Hom(X, Z)`
between the mapping spaces of functors that preserve `κ`-small colimits is a Kan fibration. Indeed
the restriction `Fun(Y, Z) ⟶ Fun(X, Z)` is a categorical fibration, so it induces a Kan fibration
of cores, and preserving `κ`-small colimits is invariant under equivalence of functors.

## Main results

* `SSet.preservesCardinalSmallColimits_iff_of_isEquivalence`: equivalent functors preserve the same
  `κ`-small colimits.
* `SSet.fibration_eHomWhiskerRight_rexHom`: the restriction is a Kan fibration.
-/

public section

open CategoryTheory MonoidalCategory SimplicialCategory MonoidalClosed MorphismProperty Simplicial
  HomotopicalAlgebra SSet.modelCategoryQuillen

universe w u

namespace SSet

open CatInftyΔ QCat

variable {κ : Cardinal.{w}}

/-- Preserving `κ`-small colimits is invariant under equivalence in the quasicategory of
functors. -/
theorem preservesCardinalSmallColimits_iff_of_isEquivalence {C D : SSet.{u}} [D.Quasicategory]
    {F G : ((ihom C).obj D) _⦋0⦌} (e : Edge F G) (he : e.IsEquivalence) :
    PreservesCardinalSmallColimits (ihomObj₀Equiv C D F) κ ↔
      PreservesCardinalSmallColimits (ihomObj₀Equiv C D G) κ := by
  obtain ⟨f, rfl⟩ := (ihomObj₀Equiv C D).symm.surjective F
  obtain ⟨g, rfl⟩ := (ihomObj₀Equiv C D).symm.surjective G
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let H : Homotopy f g := ihomEdgeEquiv f g e
  have h k : (H.component k).IsEquivalence := by
    rw [Homotopy.component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff, Equiv.symm_apply_apply]
    exact he.map _
  constructor
  · exact fun hf ↦ ⟨fun K hK p q hq c hc ↦
      (coslice.isColimit_map_iff_of_pointwiseEquivalence H h (Category.id_comp _) hq c).1
        (hf.isColimit_map hK (Category.id_comp _) hc)⟩
  · exact fun hg ↦ ⟨fun K hK p q hq c hc ↦
      (coslice.isColimit_map_iff_of_pointwiseEquivalence H h hq (Category.id_comp _) c).2
        (hg.isColimit_map hK (Category.id_comp _) hc)⟩

variable {X Y Z : QCat.{u}} (hX : IsRexObject.{w, u} κ X) (hY : IsRexObject.{w, u} κ Y)
  (hZ : IsRexObject.{w, u} κ Z)

/-- Restriction along a monomorphism is a Kan fibration of mapping spaces. -/
theorem fibration_eHomWhiskerRight_rexHom (F : X ⟶ Y)
    (hF : PreservesCardinalSmallColimits F.hom κ) [Mono F.hom] :
    Fibration (eHomWhiskerRight SSet (rexHom hX hY F hF) (rexMk Z hZ)) := by
  rw [fibration_iff, rlp_J_iff]
  intro n i
  refine ⟨fun {t b} sq ↦ ?_⟩
  let cX := (coreHomEquiv _ _).symm (rexι hX hZ)
  let cY := (coreHomEquiv _ _).symm (rexι hY hZ)
  have hc : eHomWhiskerRight SSet (rexHom hX hY F hF) (rexMk Z hZ) ≫ cX =
      cY ≫ core.map ((pre F.hom).app Z.obj) := by
    rw [← cancel_mono (core _).ι, Category.assoc, Category.assoc, coreHomEquiv_symm_apply_ι,
      core.map_ι, coreHomEquiv_symm_apply_ι_assoc]
    exact eHomWhiskerRight_rexHom_rexι hX hY hZ F hF
  have sq' : CommSq (t ≫ cY) Λ[n + 1, i].ι (core.map ((pre F.hom).app Z.obj)) (b ≫ cX) :=
    ⟨by rw [Category.assoc, ← hc, sq.w_assoc]⟩
  have : sq'.HasLift := inferInstance
  have hl : Λ[n + 1, i].ι ≫ sq'.lift ≫ (core _).ι = t ≫ rexι hY hZ := by
    rw [sq'.fac_left_assoc, Category.assoc, coreHomEquiv_symm_apply_ι]
  have he (x : Δ[n + 1] _⦋1⦌) :
      (Edge.mk' ((sq'.lift ≫ (core _).ι).app _ x)).IsEquivalence :=
    (Edge.edge_mem_core_iff (Edge.mk' _)).1 (sq'.lift.app _ x).property
  have hx (x : Δ[n + 1] _⦋0⦌) : PreservesCardinalSmallColimits
      (ihomObj₀Equiv _ _ ((sq'.lift ≫ (core _).ι).app _ x)) κ := by
    -- The vertex `x` is joined by an edge to a vertex of the horn.
    obtain ⟨j, hj⟩ := exists_ne i
    let v : (Λ[n + 1, i] : SSet.{u}) _⦋0⦌ := (horn.ι i j hj).app _ (stdSimplex.obj₀Equiv.symm 0)
    have hv : PreservesCardinalSmallColimits
        (ihomObj₀Equiv _ _ ((sq'.lift ≫ (core _).ι).app _ (Λ[n + 1, i].ι.app _ v))) κ := by
      rw [← NatTrans.comp_app_apply, hl]
      exact preservesCardinalSmallColimits_rexι hY hZ (t.app _ v)
    obtain ⟨a, ha⟩ := stdSimplex.obj₀Equiv.symm.surjective (Λ[n + 1, i].ι.app _ v)
    obtain ⟨c, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    rw [← ha] at hv
    let e (a c : Fin (n + 2)) (h : a ≤ c) :
        Edge (X := Δ[n + 1]) (stdSimplex.obj₀Equiv.symm a) (stdSimplex.obj₀Equiv.symm c) :=
      Edge.mk (stdSimplex.edge.{u} (n + 1) a c h) (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
        (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
    have he' (a c h) : ((e a c h).map (sq'.lift ≫ (core _).ι)).IsEquivalence :=
      (Edge.isEquivalence_iff_of_edge_eq (by rw [Edge.map_edge, Edge.mk'_edge])).2
        (he (e a c h).edge)
    obtain h | h := le_total a c
    · exact (preservesCardinalSmallColimits_iff_of_isEquivalence _ (he' a c h)).1 hv
    · exact (preservesCardinalSmallColimits_iff_of_isEquivalence _ (he' c a h)).2 hv
  obtain ⟨g, hg⟩ := exists_comp_rexι_eq hY hZ (sq'.lift ≫ (core _).ι) hx he
  refine ⟨⟨g, ?_, ?_⟩⟩
  · rw [← cancel_mono (rexι hY hZ), Category.assoc, hg, hl]
  · rw [← cancel_mono (rexι hX hZ), Category.assoc, eHomWhiskerRight_rexHom_rexι, reassoc_of% hg,
      ← core.map_ι, sq'.fac_right_assoc, Category.assoc, coreHomEquiv_symm_apply_ι]

end SSet
