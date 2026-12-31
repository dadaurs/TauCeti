/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.StrictModelLift
public import TauCeti.AlgebraicTopology.Quasicategory.LiftCategory
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.ArrowCone
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.StrictModelEquivalence

/-!
# Strict replacement of functors out of the total space of a diagram

Let `Φ` be a diagram of quasicategories indexed by a small category `C`, let `q : X ⟶ N(C)` be a
coCartesian fibration, and let `G : ∫ Φ ⟶ X` be a functor over `N(C)` which preserves coCartesian
edges. We show that `G` is equivalent to the functor induced by a strict natural transformation
from `Φ` to the strict model of `q`, under an equivalence from `X` to the total space of the strict
model which does not depend on `G`.

## Main results

* `SSet.strictModel.exists_iso_map_lift`

## References

* J. Lurie, *Higher Topos Theory*, §3.2.5 and Proposition 3.2.5.18.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open CategoryTheory.Functor CategoryTheory.Functor.weightedNerve

namespace SSet

variable {C : Type u} [SmallCategory C] {X : SSet.{u}} (q : X ⟶ nerve C) [CoCartesianFibration q]

/-- **Strict replacement of functors.** A coCartesian fibration `q` over the nerve of a category has
an equivalence `E` to the total space of its strict model, such that for each functor `G` from the
total space of a diagram `Φ` to `q` the functor `G ≫ E` is equivalent to the functor induced by the
strict natural transformation from `Φ` to the strict model given by `G`. -/
theorem strictModel.exists_iso_map_lift :
    ∃ E : CoCartesianFunctor q (π (strictModel q)), E.IsFiberwiseEquivalence ∧
      ∀ {Φ : C ⥤ SSet.{u}} [∀ c, Quasicategory (Φ.obj c)] (G : CoCartesianFunctor (π Φ) q),
        Nonempty (LiftCategory.of (p := π (strictModel q)) (r := π Φ) (G.hom ≫ E.hom)
          (by rw [Category.assoc, E.hom_comp, G.hom_comp]) ≅
            .of (map (strictModel.lift G)) (map_π _)) := by
  obtain ⟨T, hT, hT', E, hE, hE'⟩ := arrowPushforward.exists_isArrowPushforward q
  refine ⟨E, hE', fun {Φ} _ G ↦ ?_⟩
  have h : arrowSourceId (π Φ) ≫ arrowSourceMap G.hom G.hom_comp = G.hom ≫ arrowSourceId q := by
    ext1
    · rw [Category.assoc, arrowSourceMap_fst, arrowSourceId_fst_assoc, Category.assoc,
        arrowSourceId_fst, Category.comp_id]
    · rw [Category.assoc, arrowSourceMap_snd, Category.assoc]
      refine (arrowSourceId_snd _).trans (Eq.trans ?_ (congrArg (G.hom ≫ ·)
        (arrowSourceId_snd q).symm))
      rw [G.hom_comp_assoc]
  obtain ⟨K, hK, hK'⟩ := (isArrowPushforward_arrowCone.comp_coCartesianFunctor
    G).exists_homotopy_functor (hT.arrowSourceMap_comp G.hom G.hom_comp) (by
      rw [arrowSourceId_arrowCone_assoc, reassoc_of% h, hT', Category.comp_id])
  let K' : Homotopy (map (strictModel.lift G)) (G.hom ≫ E.hom) := .mk' K.h
    (K.h₀.trans (strictModel.map_lift G).symm)
    (K.h₁.trans ((hT.comp_functor G.hom G.hom_comp).symm.trans (congrArg (G.hom ≫ ·) hE.symm)))
  have : IsIso (LiftCategory.homClass (p := π (strictModel q)) (r := π Φ)
      (a := .of (map (strictModel.lift G)) (map_π _)) (b := .of (G.hom ≫ E.hom)
        (by rw [Category.assoc, E.hom_comp, G.hom_comp])) K' hK) :=
    LiftCategory.isIso_homClass _ _ fun x ↦ (hK' x).of_edge_eq (by
      rw [Homotopy.component_edge, Homotopy.component_edge]
      rfl)
  exact ⟨(asIso (LiftCategory.homClass K' hK)).symm⟩

end SSet

end
