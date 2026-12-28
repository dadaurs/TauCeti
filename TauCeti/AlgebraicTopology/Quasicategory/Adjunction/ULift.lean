/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Triangle
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Homotopy

/-!
# Adjunctions and universe lifts

The universe lift of quasicategories preserves and reflects adjunctions: functors `F : C ⟶ D` and
`G : D ⟶ C` of quasicategories are adjoint if and only if their universe lifts are. Indeed
homotopies between functors, and two-simplices of such homotopies, correspond to those between
the universe lifts.

## Main definitions

* `SSet.QCat.ulift`, `SSet.QCat.uliftMap`: the universe lifts of a quasicategory and of a functor.

## Main results

* `SSet.QCat.nonempty_adjunction_uliftMap_iff`
-/

public section

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory

universe v u

namespace SSet

/-- The universe lift of a quasicategory. -/
@[expose]
def QCat.ulift (X : QCat.{u}) : QCat.{max u v} := ⟨uliftFunctor.{v}.obj X.obj, inferInstance⟩

/-- The universe lift of a functor. -/
@[expose]
def QCat.uliftMap {X Y : QCat.{u}} (f : X ⟶ Y) : QCat.ulift.{v} X ⟶ QCat.ulift.{v} Y :=
  ObjectProperty.homMk (uliftFunctor.{v}.map f.hom)

namespace Homotopy

variable {X Y Z : SSet.{u}} {f g : X ⟶ Y}

private lemma ulift_precomp (H : Homotopy f g) (k : Z ⟶ X) :
    (H.precomp k).ulift.{u, v} = H.ulift.{u, v}.precomp (uliftFunctor.{v}.map k) := by
  apply RelativeMorphism.Homotopy.ext
  rw [precomp_h]
  ext m p
  exact (ulift_h_app_apply (H.precomp k) m p).trans ((congrArg ULift.up
    congr($(H.precomp_h k).app m (p.1.down, stdSimplex.objEquiv.symm
      (stdSimplex.objEquiv p.2)))).trans
        (ulift_h_app_apply H m ((uliftFunctor.{v}.map k).app m p.1, p.2)).symm)

private lemma ulift_postcomp (H : Homotopy f g) (k : Y ⟶ Z) :
    (H.postcomp k).ulift.{u, v} = H.ulift.{u, v}.postcomp (uliftFunctor.{v}.map k) := by
  apply RelativeMorphism.Homotopy.ext
  rw [postcomp_h]
  ext m p
  exact ((ulift_h_app_apply (H.postcomp k) m p).trans (congrArg ULift.up
    congr($(H.postcomp_h k).app m (p.1.down, stdSimplex.objEquiv.symm
      (stdSimplex.objEquiv p.2))))).trans
        (congrArg ((uliftFunctor.{v}.map k).app m) (ulift_h_app_apply H m p).symm)

/-- The universe lift of a map `X ⊗ Δ[2] ⟶ Y`. -/
private def uliftTriangle (T : X ⊗ Δ[2] ⟶ Y) :
    uliftFunctor.{v}.obj X ⊗ Δ[2] ⟶ uliftFunctor.{v}.obj Y where
  app m := ↾fun p ↦ ULift.up
    (T.app m ⟨p.1.down, stdSimplex.objEquiv.{u}.symm (stdSimplex.objEquiv p.2)⟩)
  naturality m _ α := by
    ext ⟨⟨x⟩, t⟩
    apply ULift.ext
    dsimp
    exact (NatTrans.naturality_apply T α
      (⟨x, stdSimplex.objEquiv.{u}.symm (stdSimplex.objEquiv t)⟩ : (X ⊗ Δ[2]).obj m))

/-- The map `X ⊗ Δ[2] ⟶ Y` which underlies a map of universe lifts. -/
private def ofUliftTriangle (T : uliftFunctor.{v}.obj X ⊗ Δ[2] ⟶ uliftFunctor.{v}.obj Y) :
    X ⊗ Δ[2] ⟶ Y where
  app m := ↾fun p ↦
    (T.app m ⟨ULift.up p.1, stdSimplex.objEquiv.{max u v}.symm (stdSimplex.objEquiv p.2)⟩).down
  naturality m _ α := by
    ext ⟨x, t⟩
    exact congrArg ULift.down (NatTrans.naturality_apply T α
      (⟨ULift.up x, stdSimplex.objEquiv.{max u v}.symm (stdSimplex.objEquiv t)⟩ :
        (uliftFunctor.{v}.obj X ⊗ Δ[2]).obj m))

/-- Two-simplices of homotopies can be tested on universe lifts. -/
private lemma exists_triangle_ulift_iff (H : Homotopy f g) (J : Homotopy g f) :
    (∃ T : uliftFunctor.{v}.obj X ⊗ Δ[2] ⟶ uliftFunctor.{v}.obj Y,
      _ ◁ stdSimplex.δ 2 ≫ T = H.ulift.{u, v}.h ∧ _ ◁ stdSimplex.δ 0 ≫ T = J.ulift.{u, v}.h ∧
        _ ◁ stdSimplex.δ 1 ≫ T = fst _ Δ[1] ≫ uliftFunctor.{v}.map f) ↔
    ∃ T : X ⊗ Δ[2] ⟶ Y, X ◁ stdSimplex.δ 2 ≫ T = H.h ∧ X ◁ stdSimplex.δ 0 ≫ T = J.h ∧
        X ◁ stdSimplex.δ 1 ≫ T = fst X Δ[1] ≫ f := by
  constructor
  · rintro ⟨T, h₂, h₀, h₁⟩
    refine ⟨ofUliftTriangle T, ?_, ?_, ?_⟩
    · ext m ⟨x, t⟩
      exact (congrArg ULift.down (congr($(h₂).app m
        (ULift.up x, stdSimplex.objEquiv.{max u v}.symm (stdSimplex.objEquiv t))).trans
          (H.ulift_h_app_apply m _))).trans (by simp)
    · ext m ⟨x, t⟩
      exact (congrArg ULift.down (congr($(h₀).app m
        (ULift.up x, stdSimplex.objEquiv.{max u v}.symm (stdSimplex.objEquiv t))).trans
          (J.ulift_h_app_apply m _))).trans (by simp)
    · ext m ⟨x, t⟩
      exact congrArg ULift.down congr($(h₁).app m
        (ULift.up x, stdSimplex.objEquiv.{max u v}.symm (stdSimplex.objEquiv t)))
  · rintro ⟨T, h₂, h₀, h₁⟩
    refine ⟨uliftTriangle T, ?_, ?_, ?_⟩
    · ext m ⟨⟨x⟩, t⟩
      exact (congrArg ULift.up congr($(h₂).app m
        (x, stdSimplex.objEquiv.{u}.symm (stdSimplex.objEquiv t)))).trans
          (H.ulift_h_app_apply m (ULift.up x, t)).symm
    · ext m ⟨⟨x⟩, t⟩
      exact (congrArg ULift.up congr($(h₀).app m
        (x, stdSimplex.objEquiv.{u}.symm (stdSimplex.objEquiv t)))).trans
          (J.ulift_h_app_apply m (ULift.up x, t)).symm
    · ext m ⟨⟨x⟩, t⟩
      exact ULift.ext congr($(h₁).app m
        (x, stdSimplex.objEquiv.{u}.symm (stdSimplex.objEquiv t)))

private lemma homotopyClass₂_ulift_comp_eq_id_iff {C D : QCat.{u}} {F G : C ⟶ D}
    {F' G' : QCat.ulift.{v} C ⟶ QCat.ulift.{v} D} (hF : F' = QCat.uliftMap.{v} F)
    (hG : G' = QCat.uliftMap.{v} G) (H : Homotopy F.hom G.hom) (J : Homotopy G.hom F.hom)
    (H' : Homotopy F'.hom G'.hom) (J' : Homotopy G'.hom F'.hom)
    (hH : H'.h = H.ulift.{u, v}.h) (hJ : J'.h = J.ulift.{u, v}.h) :
    homotopyClass₂ (f := F') (g := G') H' ≫ homotopyClass₂ (f := G') (g := F') J' = 𝟙 F' ↔
      homotopyClass₂ (f := F) (g := G) H ≫ homotopyClass₂ (f := G) (g := F) J = 𝟙 F := by
  subst hF hG
  rw [homotopyClass₂_comp_eq_id_iff, homotopyClass₂_comp_eq_id_iff, homMk_comp_eq_id_iff,
    homMk_comp_eq_id_iff]
  rw [hH, hJ]
  exact exists_triangle_ulift_iff H J

end Homotopy

namespace QCat

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- **Adjunctions and universe lifts.** Functors `F` and `G` of quasicategories are adjoint if and
only if their universe lifts are. -/
theorem nonempty_adjunction_uliftMap_iff :
    Nonempty (Bicategory.Adjunction (uliftMap.{v} F) (uliftMap.{v} G)) ↔
      Nonempty (Bicategory.Adjunction F G) := by
  constructor
  · rintro ⟨adj⟩
    obtain ⟨H, hH⟩ := Homotopy.homotopyClass₂_surjective (f := 𝟙 (ulift.{v} C))
      (g := uliftMap.{v} F ≫ uliftMap.{v} G) adj.unit
    obtain ⟨J, hJ⟩ := Homotopy.homotopyClass₂_surjective
      (f := uliftMap.{v} G ≫ uliftMap.{v} F) (g := 𝟙 (ulift.{v} D)) adj.counit
    -- `uliftFunctor` preserves identities and composites by definition.
    let H₀ : Homotopy (𝟙 C.obj) (F.hom ≫ G.hom) := Homotopy.ofUlift.{u, v} H
    let J₀ : Homotopy (G.hom ≫ F.hom) (𝟙 D.obj) := Homotopy.ofUlift.{u, v} J
    have hH₀ : H₀.ulift.{u, v} = H := Homotopy.ulift_ofUlift (f := 𝟙 C.obj) (g := F.hom ≫ G.hom) H
    have hJ₀ : J₀.ulift.{u, v} = J := Homotopy.ulift_ofUlift (f := G.hom ≫ F.hom) (g := 𝟙 D.obj) J
    refine ⟨.ofHomotopies H₀ J₀ ?_ ?_⟩
    · refine (Homotopy.homotopyClass₂_ulift_comp_eq_id_iff.{v} (F := F) (G := F ≫ G ≫ F) rfl rfl
        _ _ _ _ ?_ ?_).1 (adj.left_triangle_homotopyClass₂ H J hH hJ)
      · exact congrArg (·.h) ((congrArg (Homotopy.postcomp · _) hH₀.symm).trans
          (Homotopy.ulift_postcomp H₀ F.hom).symm)
      · exact congrArg (·.h) ((congrArg (Homotopy.precomp · _) hJ₀.symm).trans
          (Homotopy.ulift_precomp J₀ F.hom).symm)
    · refine (Homotopy.homotopyClass₂_ulift_comp_eq_id_iff.{v} (F := G) (G := G ≫ F ≫ G) rfl rfl
        _ _ _ _ ?_ ?_).1 (adj.right_triangle_homotopyClass₂ H J hH hJ)
      · exact congrArg (·.h) ((congrArg (Homotopy.precomp · _) hH₀.symm).trans
          (Homotopy.ulift_precomp H₀ G.hom).symm)
      · exact congrArg (·.h) ((congrArg (Homotopy.postcomp · _) hJ₀.symm).trans
          (Homotopy.ulift_postcomp J₀ G.hom).symm)
  · rintro ⟨adj⟩
    obtain ⟨H, hH⟩ := Homotopy.homotopyClass₂_surjective (f := 𝟙 C) (g := F ≫ G) adj.unit
    obtain ⟨J, hJ⟩ := Homotopy.homotopyClass₂_surjective (f := G ≫ F) (g := 𝟙 D) adj.counit
    refine ⟨.ofHomotopies (F := uliftMap.{v} F) (G := uliftMap.{v} G)
      (Homotopy.ulift.{u, v} H) (Homotopy.ulift.{u, v} J) ?_ ?_⟩
    · exact (Homotopy.homotopyClass₂_ulift_comp_eq_id_iff.{v} (F := F) (G := F ≫ G ≫ F) rfl rfl
        _ _ _ _ (congrArg (·.h) (Homotopy.ulift_postcomp H F.hom).symm)
        (congrArg (·.h) (Homotopy.ulift_precomp J F.hom).symm)).2
          (adj.left_triangle_homotopyClass₂ H J hH hJ)
    · exact (Homotopy.homotopyClass₂_ulift_comp_eq_id_iff.{v} (F := G) (G := G ≫ F ≫ G) rfl rfl
        _ _ _ _ (congrArg (·.h) (Homotopy.ulift_precomp H G.hom).symm)
        (congrArg (·.h) (Homotopy.ulift_postcomp J G.hom).symm)).2
          (adj.right_triangle_homotopyClass₂ H J hH hJ)

end QCat

end SSet
