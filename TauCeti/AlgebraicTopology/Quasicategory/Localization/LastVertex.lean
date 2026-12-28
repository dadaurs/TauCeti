/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Localization
public import TauCeti.AlgebraicTopology.SimplicialSet.CategoryOfSimplices
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import TauCeti.AlgebraicTopology.SimplicialSet.Skeleton
import TauCeti.AlgebraicTopology.Quasicategory.Localization.Colimits
import TauCeti.AlgebraicTopology.Quasicategory.Localization.Criterion
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence

/-!
# The last vertex map is a localization

Every simplicial set `S` is a localization of the nerve of its category of simplices: the last
vertex map `TauCeti.SSet.lastVertexMap.app S`, from the nerve of `S.Elementsᵒᵖ` to `S`, is a
localization at the maps of simplices that preserve the last vertex. Hence functors out of an
arbitrary simplicial set can be constructed from functors out of the nerve of a category.

For `S = Δ[n]` the last vertex map is the nerve of a functor with a fully faithful right adjoint,
whose unit preserves last vertices. The general case follows by induction on skeleta, since the
nerve of the category of simplices preserves colimits and monomorphisms and localizations glue along
pushouts of monomorphisms, coproducts and sequences of monomorphisms.

## Main results

* `SSet.isLocalization_lastVertexMap`: the last vertex map of `S` is a localization at
  `SSet.lastVertexEdges S`.

## References

* J. Lurie, *Kerodon*, Corollary 6.3.6.5 (tag 04JV).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Simplicial TauCeti.SSet

universe u

namespace SSet

/-- The assertion proved in this file, for the simplicial set `S`. -/
private abbrev Good (S : SSet.{u}) : Prop :=
  IsLocalization (lastVertexMap.app S) S.lastVertexEdges

private lemma isIso_homMk_map_lastVertexMap (S : SSet.{u}) {w : (simplicesNerve.obj S) _⦋1⦌}
    (hw : w ∈ S.lastVertexEdges) :
    IsIso (HomotopyCategory.homMk ((Edge.mk' w).map (lastVertexMap.app S))) := by
  refine (Edge.isIso_homotopyCategoryHomMk_iff_of_edge_eq (X := S)
    (e := (Edge.mk' w).map (lastVertexMap.app S)) (e' := Edge.id _)
    (lastVertexMap_app_eq_σ hw)).2 ?_
  · rw [HomotopyCategory.homMk_id]
    infer_instance

private lemma good_stdSimplex (n : ℕ) : Good (Δ[n] : SSet.{u}) := by
  refine isLocalization_iff_exists_nonempty_iso_and_forall_nonempty_iso.2
    ⟨fun _ ↦ isIso_homMk_map_lastVertexMap _, fun E _ ↦ ⟨fun g hg ↦ ?_, fun h h' ⟨i⟩ ↦ ?_⟩⟩
  · refine ⟨stdSimplex.toSimplicesNerve n ≫ g, ?_⟩
    rw [stdSimplex.lastVertexMap_app_comp_toSimplicesNerve_assoc]
    have := HomotopyCategory.nonempty_iso_mk_nerveMap_comp (L := g)
      (.symm _ _ (.rel (𝟭 _) (stdSimplex.lastObject n ⋙ stdSimplex.initialSegment n)
        ⟨(stdSimplex.lastObjectAdjunction n).unit, fun a ↦
          (Edge.isEquivalence_iff_of_edge_eq (by rfl)).1
            (hg (nerve.edgeMk ((stdSimplex.lastObjectAdjunction n).unit.app a)).edge
            ((mk₁_mem_lastVertexEdges_iff _).2
              (stdSimplex.preservesTop_lastObjectAdjunction_unit_app a)))⟩))
    exact this.map fun i ↦ i
  · have j := (mapHomotopyCategory
      ((pre (stdSimplex.toSimplicesNerve n)).app E)).mapIso i
    rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk, pre_app_app_ihomObj₀Equiv_symm,
      pre_app_app_ihomObj₀Equiv_symm, stdSimplex.toSimplicesNerve_comp_lastVertexMap_app_assoc,
      stdSimplex.toSimplicesNerve_comp_lastVertexMap_app_assoc] at j
    exact ⟨j⟩

private lemma Good.of_iso {S T : SSet.{u}} (h : Good S) (e : S ≅ T) : Good T := by
  have H := IsLocalization.of_iso_preimage (f := lastVertexMap.app T) h
    (simplicesNerve.mapIso e) e (by
    rw [Functor.mapIso_inv, lastVertexMap.naturality_assoc, Functor.id_map, e.inv_hom_id]
    exact Category.comp_id _)
  refine (congrArg (IsLocalization (lastVertexMap.app T)) (Set.ext fun w ↦ ?_)).mp H
  exact (simplicesNerve_map_app_mem_lastVertexEdges_iff e.inv w)

private lemma good_sigma {ι : Type u} (X : ι → SSet.{u}) (h : ∀ i, Good (X i)) : Good (∐ X) := by
  refine (IsLocalization.of_isColimit_cofan
    (isColimitCofanMkObjOfIsColimit simplicesNerve _ _ (coproductIsCoproduct X))
    (coproductIsCoproduct X) (f' := fun i ↦ lastVertexMap.app (X i))
    (f := lastVertexMap.app (∐ X))
    (fun j ↦ lastVertexMap.naturality _) h).of_subset ?_ fun _ ↦ isIso_homMk_map_lastVertexMap _
  rintro _ hw
  obtain ⟨i, w, hw', rfl⟩ := Set.mem_iUnion.1 hw
  exact (simplicesNerve_map_app_mem_lastVertexEdges_iff _ _).2 hw'

private lemma good_of_isPushout {X₀ X₁ X₂ X : SSet.{u}} {t : X₀ ⟶ X₁} {l : X₀ ⟶ X₂} {r : X₁ ⟶ X}
    {b : X₂ ⟶ X} (hX : IsPushout t l r b) [Mono t] (h₀ : Good X₀) (h₁ : Good X₁)
    (h₂ : Good X₂) : Good X := by
  refine (IsLocalization.of_isPushout (hX.map simplicesNerve) hX (lastVertexMap.naturality _)
    (lastVertexMap.naturality _) (lastVertexMap.naturality _) h₀ h₁ h₂).of_subset ?_
      fun _ ↦ isIso_homMk_map_lastVertexMap _
  rintro w (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
  exacts [(simplicesNerve_map_app_mem_lastVertexEdges_iff _ _).2 hw,
    (simplicesNerve_map_app_mem_lastVertexEdges_iff _ _).2 hw]

open relativeCellComplexOfMono in
private lemma good_skeleton (n : ℕ) (K : SSet.{u}) : Good (K.skeleton n : SSet.{u}) := by
  induction n generalizing K with
  | zero =>
    rw [skeleton_zero]
    have h := good_sigma.{u} (fun i : PEmpty.{u + 1} ↦ i.elim) (fun i ↦ i.elim)
    exact h.of_iso (IsInitial.uniqueUpToIso
      (.ofUniqueHom (fun _ ↦ Sigma.desc fun i ↦ i.elim) fun _ _ ↦ Sigma.hom_ext _ _ fun i ↦ i.elim)
      (isInitialOfNotNonempty Subcomplex.not_nonempty_bot))
  | succ n ih =>
    rw [← skeletonOfMono_bot_eq_skeleton]
    have hb : Good (sigmaBoundary (⊥ : K.Subcomplex).ι n) := good_sigma _ fun _ ↦ by
      have h := ih (∂Δ[n] : SSet.{u})
      rw [skeleton_eq_top_of_hasDimensionLT] at h
      exact h.of_iso (Subcomplex.topIso _)
    have : Mono (l (⊥ : K.Subcomplex).ι n) := inferInstanceAs (Mono (Limits.Sigma.map
      (fun (_ : Cell (⊥ : K.Subcomplex).ι n) ↦ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι)))
    refine good_of_isPushout (isPushout (⊥ : K.Subcomplex).ι n).flip hb
      (good_sigma _ fun _ ↦ good_stdSimplex n) ?_
    rw [skeletonOfMono_bot_eq_skeleton]
    exact ih K

/-- **The last vertex map is a localization** (Kerodon, Corollary 6.3.6.5). -/
theorem isLocalization_lastVertexMap (S : SSet.{u}) :
    IsLocalization (lastVertexMap.app S) S.lastVertexEdges := by
  let c := relativeCellComplex S
  have (n : ℕ) : Mono (c.F.map (homOfLE (Nat.le_add_right n 1))) :=
    inferInstanceAs (Mono (Subcomplex.homOfLE ((skeletonOfMono (⊥ : S.Subcomplex).ι).monotone
      (Nat.le_add_right n 1))))
  have (n : ℕ) : Mono ((c.F ⋙ simplicesNerve).map (homOfLE (Nat.le_add_right n 1))) :=
    inferInstanceAs (Mono (simplicesNerve.map (c.F.map _)))
  refine (IsLocalization.of_isColimit_nat (isColimitOfPreserves simplicesNerve c.isColimit)
    c.isColimit (Functor.whiskerLeft c.F lastVertexMap) (f := lastVertexMap.app S)
    (W := fun n ↦ (c.F.obj n).lastVertexEdges)
    (fun n ↦ lastVertexMap.naturality _) (fun n ↦ ?_)).of_subset ?_
      fun _ ↦ isIso_homMk_map_lastVertexMap _
  · change Good (skeletonOfMono (⊥ : S.Subcomplex).ι n : SSet.{u})
    rw [skeletonOfMono_bot_eq_skeleton]
    exact good_skeleton n S
  · rintro _ hw
    obtain ⟨i, w, hw', rfl⟩ := Set.mem_iUnion.1 hw
    exact (simplicesNerve_map_app_mem_lastVertexEdges_iff _ _).2 hw'

end SSet
