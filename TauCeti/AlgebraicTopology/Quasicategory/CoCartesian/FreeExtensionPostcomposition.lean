/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module



public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyPostcomposition
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FreeExtension
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Functors
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HomotopyUniqueness
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyEvaluation

/-!
# Functoriality of the free extension of functors

Let `t : X ⟶ X'` be a coCartesian functor between coCartesian fibrations over `B`. For a
coreflection `i : L ⟶ P`, postcomposition with `t` commutes with the free extension of functors
along `i`, up to an equivalence over the base.

## Main results

* `SSet.ihomFamily.exists_homotopy`: homotopies of maps to a family of functors.
* `SSet.Coreflection.exists_homotopy_freeFunctor_postcomp`: the free functor commutes with
  postcomposition.

## References

* J. Lurie, *Higher Algebra*, §§3.1.3 and 4.2.4.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

variable {X X' B K Z Y : SSet.{u}} {q : X ⟶ B} {q' : X' ⟶ B}

/-- **Homotopies of families of functors.** A homotopy over the base between the evaluations of two
maps to a family of functors comes from a homotopy over the base between the maps. -/
theorem ihomFamily.exists_homotopy {f : K ⊗ Z ⟶ B} {F G : Y ⟶ ihomFamily q f}
    (L : Homotopy (K ◁ F ≫ ihomFamily.ev q f) (K ◁ G ≫ ihomFamily.ev q f))
    (hπ : F ≫ ihomFamily.π q f = G ≫ ihomFamily.π q f)
    (hL : L.h ≫ q = fst _ _ ≫ (K ◁ F ≫ ihomFamily.ev q f) ≫ q) :
    ∃ H : Homotopy F G, H.h ≫ ihomFamily.π q f = fst _ _ ≫ F ≫ ihomFamily.π q f ∧
      ∀ y k, ((H.component y).map (ihomFamily.evalAt q f k)).edge = (L.component (k, y)).edge := by
  let T : Y ⊗ Δ[1] ⟶ ihomFamily q f :=
    ihomFamily.lift (fst _ _ ≫ F ≫ ihomFamily.π q f) ((α_ _ _ _).inv ≫ L.h) (by
      rw [Category.assoc, hL, Category.assoc, ihomFamily.ev_comp]
      rfl)
  have hT : K ◁ T ≫ ihomFamily.ev q f = (α_ _ _ _).inv ≫ L.h := ihomFamily.whiskerLeft_lift_ev _ _ _
  have hT' : T ≫ ihomFamily.π q f = fst _ _ ≫ F ≫ ihomFamily.π q f := ihomFamily.lift_π _ _ _
  let H : Homotopy F G := .mk' T
    (ihomFamily.hom_ext (by rw [Category.assoc, hT']; rfl)
      (by rw [whiskerLeft_comp_assoc, hT]; exact L.h₀))
    (ihomFamily.hom_ext (by rw [Category.assoc, hT', hπ]; rfl)
      (by rw [whiskerLeft_comp_assoc, hT]; exact L.h₁))
  refine ⟨H, hT', fun y k ↦ ?_⟩
  rw [Edge.map_edge, Homotopy.component_edge, Homotopy.component_edge, ← yonedaEquiv_comp,
    Homotopy.mk'_h, Category.assoc, ihomFamily.comp_evalAt, ← Category.id_comp T,
    ← lift_whiskerLeft_assoc, hT]
  rfl

namespace Coreflection

variable {P L : SSet.{u}} {i : L ⟶ P} (R : Coreflection i)

/-- **The free functor commutes with postcomposition.** -/
theorem exists_homotopy_freeFunctor_postcomp [B.Quasicategory] [Z.Quasicategory]
    [CoCartesianFibration q] [CoCartesianFibration q'] (c : UnitalCleavage q)
    (c' : UnitalCleavage q') (β : P ⊗ Z ⟶ B) (t : CoCartesianFunctor q q') :
    ∃ H : Homotopy (R.freeFunctor c β ≫ ihomFamily.postcomp β t.hom t.hom_comp)
        (ihomFamily.postcomp (i ▷ Z ≫ β) t.hom t.hom_comp ≫ R.freeFunctor c' β),
      H.h ≫ ihomFamily.π q' β = fst _ _ ≫ ihomFamily.π q _ ∧
        ∀ G, Edge.IsEquivalence (H.component G) := by
  have : X'.Quasicategory := quasicategory_of_innerFibration q'
  let T := ihomFamily.postcomp (i ▷ Z ≫ β) t.hom t.hom_comp
  have h₀ : (P ◁ T) ≫ lift (fst _ _ ≫ R.right) (snd _ _) ≫ ihomFamily.ev q' (i ▷ Z ≫ β) =
      (lift (fst _ _ ≫ R.right) (snd _ _) ≫ ihomFamily.ev q (i ▷ Z ≫ β)) ≫ t.hom := by
    rw [Category.assoc, ← ihomFamily.whiskerLeft_postcomp_ev _ t.hom_comp]
    rfl
  let H₁ : Homotopy ((lift (fst _ _ ≫ R.right) (snd _ _) ≫ ihomFamily.ev q (i ▷ Z ≫ β)) ≫ t.hom)
      (P ◁ (R.freeFunctor c β ≫ ihomFamily.postcomp β t.hom t.hom_comp) ≫ ihomFamily.ev q' β) :=
    .mk' ((R.freeHomotopy c β).h ≫ t.hom) (by rw [Homotopy.h₀_assoc]) (by
      rw [Homotopy.h₁_assoc, whiskerLeft_comp_assoc, ihomFamily.whiskerLeft_postcomp_ev,
        Category.assoc])
  let H₂ : Homotopy ((lift (fst _ _ ≫ R.right) (snd _ _) ≫ ihomFamily.ev q (i ▷ Z ≫ β)) ≫ t.hom)
      (P ◁ (T ≫ R.freeFunctor c' β) ≫ ihomFamily.ev q' β) :=
    .mk' ((P ◁ T) ▷ Δ[1] ≫ (R.freeHomotopy c' β).h) (by rw [ι₀_comp_assoc, Homotopy.h₀, h₀]) (by
      rw [ι₁_comp_assoc, Homotopy.h₁, whiskerLeft_comp_assoc])
  obtain ⟨L, hL, hLe⟩ := H₁.exists_of_isCoCartesian (p := q') H₂ (by
      rw [Homotopy.mk'_h, Homotopy.mk'_h, Category.assoc, Category.assoc, t.hom_comp,
        freeHomotopy_h_comp, freeHomotopy_h_comp]
      have : T ≫ ihomFamily.π q' (i ▷ Z ≫ β) = ihomFamily.π q (i ▷ Z ≫ β) :=
        ihomFamily.postcomp_π _ _
      rw [← this]
      rfl)
    (fun x ↦ (t.isCoCartesian_map _ (R.isCoCartesian_freeHomotopy_component c β x)).of_edge_eq (by
      rw [Edge.map_edge, Homotopy.component_edge, Homotopy.component_edge, ← yonedaEquiv_comp,
        Homotopy.mk'_h, Category.assoc]))
    (fun x ↦ (R.isCoCartesian_freeHomotopy_component c' β ((P ◁ T).app _ x)).of_edge_eq (by
      rw [Homotopy.component_edge, Homotopy.component_edge, Homotopy.mk'_h, lift_whiskerRight_assoc,
        const_comp]))
  obtain ⟨H, hH, hHe⟩ := ihomFamily.exists_homotopy L (by simp [T]) (by
    rw [hL, Category.assoc])
  have hHπ : H.h ≫ ihomFamily.π q' β = fst _ _ ≫ ihomFamily.π q _ := by
    rw [hH, Category.assoc, ihomFamily.postcomp_π, freeFunctor_π]
  refine ⟨H, hHπ, fun G ↦ (ihomFamily.isEquivalence_iff _).2 ⟨?_, fun k ↦ ?_⟩⟩
  · refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
      (Edge.isEquivalence_id ((ihomFamily.π q _).app _ G))
    rw [Edge.map_edge, Homotopy.component_edge, ← yonedaEquiv_comp, Category.assoc, hHπ,
      lift_fst_assoc, const_comp, Edge.id_edge, σ_zero_eq_yonedaEquiv_const]
  · exact (Edge.isEquivalence_iff_of_edge_eq (hHe G k)).2 (hLe (k, G))

end Coreflection

end SSet
