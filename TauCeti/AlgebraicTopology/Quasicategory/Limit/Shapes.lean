/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.Coslice
import TauCeti.AlgebraicTopology.SimplicialSet.SmallFamily

/-!
# Colimits of diagrams of given shapes

Let `K i` be a family of simplicial sets. We consider the simplicial sets in which every diagram
`K i ⟶ X` has a colimit cocone, and the maps between them that preserve these colimit cocones.
In quasicategories of functors, such colimits are computed objectwise.

For a small family of representatives of the `κ`-small simplicial sets, we recover `κ`-small
colimits.

## Main definitions

* `SSet.HasColimitsOfShapes K X`: every diagram `K i ⟶ X` has a colimit cocone.
* `SSet.PreservesColimitsOfShapes K p`: the map `p` preserves colimit cocones of shape `K i`.

## Main results

* `SSet.HasColimitsOfShapes.hasColimitsOfShapes_ihom`,
  `SSet.HasColimitsOfShapes.preservesColimitsOfShapes_pre_app`: quasicategories of functors have
  colimits of the given shapes, and restriction preserves them.
* `SSet.exists_isCardinalShapeFamily`: `κ`-small colimits are the colimits of the shapes in a small
  family.
-/

public section

open CategoryTheory Limits MonoidalClosed Simplicial

universe w u w'

namespace SSet

variable {ι : Type w'} (K : ι → SSet.{u}) {X Y Z : SSet.{u}}

/-- Every diagram indexed by one of the simplicial sets `K i` has a colimit cocone. -/
@[expose]
def HasColimitsOfShapes (X : SSet.{u}) : Prop :=
  ∀ (i : ι) (f : K i ⟶ X), ∃ φ : join (K i) Δ[0] ⟶ X, join.inl _ _ ≫ φ = f ∧ IsColimitCocone φ

/-- The map `p` preserves colimits of diagrams indexed by the simplicial sets `K i`. -/
@[expose]
def PreservesColimitsOfShapes (p : X ⟶ Y) : Prop :=
  ∀ (i : ι) (φ : join (K i) Δ[0] ⟶ X), IsColimitCocone φ → IsColimitCocone (φ ≫ p)

variable {K}

lemma hasColimitsOfShapes_iff : HasColimitsOfShapes K X ↔ ∀ (i : ι) (f : K i ⟶ X),
    ∃ φ : join (K i) Δ[0] ⟶ X, join.inl _ _ ≫ φ = f ∧ IsColimitCocone φ := Iff.rfl

lemma preservesColimitsOfShapes_iff {p : X ⟶ Y} : PreservesColimitsOfShapes K p ↔
    ∀ (i : ι) (φ : join (K i) Δ[0] ⟶ X), IsColimitCocone φ → IsColimitCocone (φ ≫ p) := Iff.rfl

lemma PreservesColimitsOfShapes.comp {p : X ⟶ Y} {q : Y ⟶ Z} (hp : PreservesColimitsOfShapes K p)
    (hq : PreservesColimitsOfShapes K q) : PreservesColimitsOfShapes K (p ≫ q) := fun i φ hφ ↦ by
  rw [← Category.assoc]
  exact hq i _ (hp i φ hφ)

variable {L : SSet.{u}}

/-- The image of a colimit cocone in terms of the pushforward of cocones. -/
lemma isColimitCocone_comp_iff {f : L ⟶ X} (c : (coslice f) _⦋0⦌) (p : X ⟶ Y) {g : L ⟶ Y}
    (h : 𝟙 L ≫ f ≫ p = g) :
    IsColimitCocone ((coslice.objEquiv c).val ≫ p) ↔
      coslice.IsColimit g ((coslice.map (𝟙 L) p h).app _ c) := by
  rw [← isColimitCocone_iff, coslice.objEquiv_map_app_coe]
  simp

/-- The diagram `f` has a colimit if and only if it has a colimit cocone. -/
lemma exists_isColimitCocone_iff (f : L ⟶ X) :
    (∃ φ : join L Δ[0] ⟶ X, join.inl _ _ ≫ φ = f ∧ IsColimitCocone φ) ↔
      ∃ c, coslice.IsColimit f c := by
  refine ⟨fun ⟨φ, h, hφ⟩ ↦ ⟨_, (isColimitCocone_iff_of_eq h).1 hφ⟩, fun ⟨c, hc⟩ ↦
    ⟨_, (coslice.objEquiv c).property, (isColimitCocone_iff c).2 hc⟩⟩

/-- Restriction along an isomorphism preserves and reflects colimit cocones. -/
lemma isColimitCocone_map_comp_iff {L' : SSet.{u}} (i : L' ⟶ L) [IsIso i]
    (φ : join L Δ[0] ⟶ X) : IsColimitCocone (join.map i (𝟙 _) ≫ φ) ↔ IsColimitCocone φ := by
  let c := coslice.objEquiv.symm ⟨φ, rfl⟩
  have h : i ≫ (join.inl L Δ[0] ≫ φ) ≫ 𝟙 X = i ≫ join.inl _ _ ≫ φ := by simp
  have hc := coslice.isColimit_map_iff_of_isIso i (𝟙 X) h c
  rw [← isColimitCocone_iff, ← isColimitCocone_iff, coslice.objEquiv_map_app_coe,
    Equiv.apply_symm_apply, Category.comp_id] at hc
  exact hc

section Functors

variable [Quasicategory Y] {S : SSet.{u}}

/-- A family of cocones is a colimit cocone if it is one at every vertex. -/
lemma isColimitCocone_of_forall_evalAt (φ : join L Δ[0] ⟶ (ihom S).obj Y)
    (h : ∀ s : S _⦋0⦌, IsColimitCocone (φ ≫ evalAt s Y)) : IsColimitCocone φ := by
  refine coslice.isColimit_of_forall_evalAt _ fun s ↦ ?_
  rw [← isColimitCocone_comp_iff, Equiv.apply_symm_apply]
  exact h s

/-- A colimit cocone in a quasicategory of functors is a colimit cocone at every vertex, if the
colimits exist at every vertex. -/
lemma IsColimitCocone.comp_evalAt {φ : join L Δ[0] ⟶ (ihom S).obj Y} (hφ : IsColimitCocone φ)
    (h : ∀ s : S _⦋0⦌, ∃ ψ : join L Δ[0] ⟶ Y,
      join.inl _ _ ≫ ψ = (join.inl _ _ ≫ φ) ≫ evalAt s Y ∧ IsColimitCocone ψ) (s : S _⦋0⦌) :
    IsColimitCocone (φ ≫ evalAt s Y) := by
  have := (coslice.isColimit_iff_forall_evalAt
    (fun s ↦ (exists_isColimitCocone_iff _).1 (h s)) _).1 hφ s
  rwa [← isColimitCocone_comp_iff, Equiv.apply_symm_apply] at this

/-- Quasicategories of functors have the colimits that the target has. -/
theorem HasColimitsOfShapes.hasColimitsOfShapes_ihom (hY : HasColimitsOfShapes K Y) (S : SSet.{u}) :
    HasColimitsOfShapes K ((ihom S).obj Y) := fun i f ↦
  (exists_isColimitCocone_iff f).2 (coslice.exists_isColimit_of_forall_evalAt fun s ↦
    (exists_isColimitCocone_iff _).1 (hY i (f ≫ evalAt s Y)))

/-- Evaluation at a vertex preserves colimits. -/
theorem HasColimitsOfShapes.preservesColimitsOfShapes_evalAt (hY : HasColimitsOfShapes K Y)
    (s : S _⦋0⦌) : PreservesColimitsOfShapes K (evalAt s Y) := fun i _ hφ ↦
  hφ.comp_evalAt (fun _ ↦ hY i _) s

/-- Preservation of colimits by a functor to a quasicategory of functors is an objectwise
property. -/
theorem HasColimitsOfShapes.preservesColimitsOfShapes_iff_forall_evalAt
    (hY : HasColimitsOfShapes K Y) (F : X ⟶ (ihom S).obj Y) :
    PreservesColimitsOfShapes K F ↔ ∀ s : S _⦋0⦌, PreservesColimitsOfShapes K (F ≫ evalAt s Y) :=
  ⟨fun h s ↦ h.comp (hY.preservesColimitsOfShapes_evalAt s), fun h i φ hφ ↦
    isColimitCocone_of_forall_evalAt _ fun s ↦ by simpa using h s i φ hφ⟩

/-- Restriction of functors preserves colimits. -/
theorem HasColimitsOfShapes.preservesColimitsOfShapes_pre_app (hY : HasColimitsOfShapes K Y)
    {S' : SSet.{u}} (j : S' ⟶ S) : PreservesColimitsOfShapes K ((pre j).app Y) := by
  rw [HasColimitsOfShapes.preservesColimitsOfShapes_iff_forall_evalAt hY]
  intro s
  have : (pre j).app Y ≫ evalAt s Y = evalAt (j.app _ s) Y := by
    simp
  rw [this]
  exact HasColimitsOfShapes.preservesColimitsOfShapes_evalAt hY _

end Functors

/-- A family of small simplicial sets with fewer than `κ` nondegenerate simplices such that a
quasicategory with colimits of the shapes in the family has `κ`-small colimits, and a functor from
such a quasicategory which preserves colimits of these shapes preserves `κ`-small colimits. -/
structure IsCardinalShapeFamily (κ : Cardinal.{w}) (K : ι → SSet.{u}) : Prop where
  /-- The shapes are small. -/
  small (i : ι) : Small.{w} (Σ n : ℕ, K i _⦋n⦌)
  /-- The shapes have fewer than `κ` nondegenerate simplices. -/
  hasCardinalLT (i : ι) : HasCardinalLT (K i).N κ
  /-- Colimits of the shapes give all `κ`-small colimits. -/
  hasCardinalSmallColimits (X : SSet.{u}) [Quasicategory X] (hX : HasColimitsOfShapes K X) :
    X.HasCardinalSmallColimits κ
  /-- Functors that preserve colimits of the shapes preserve all `κ`-small colimits. -/
  preservesCardinalSmallColimits ⦃X Y : SSet.{u}⦄ [Quasicategory X] [Quasicategory Y]
    [X.HasCardinalSmallColimits κ] (p : X ⟶ Y) (hp : PreservesColimitsOfShapes K p) :
    PreservesCardinalSmallColimits p κ

namespace IsCardinalShapeFamily

variable {κ : Cardinal.{w}} (hK : IsCardinalShapeFamily κ K)

include hK

/-- Functors that preserve `κ`-small colimits preserve colimits of the shapes. -/
lemma preservesColimitsOfShapes {p : X ⟶ Y} (hp : PreservesCardinalSmallColimits p κ) :
    PreservesColimitsOfShapes K p := fun i φ hφ ↦ by
  have := hp.isColimit_map (hK.hasCardinalLT i) (Category.id_comp _) hφ
  rwa [← isColimitCocone_comp_iff, Equiv.apply_symm_apply] at this

/-- A quasicategory has `κ`-small colimits if and only if it has colimits of the shapes. -/
lemma hasColimitsOfShapes_iff (X : SSet.{u}) [Quasicategory X] :
    HasColimitsOfShapes K X ↔ X.HasCardinalSmallColimits κ :=
  ⟨hK.hasCardinalSmallColimits X, fun h i f ↦
    (exists_isColimitCocone_iff f).2 (h.exists_isColimit (hK.hasCardinalLT i) f)⟩

/-- A functor preserves `κ`-small colimits if and only if it preserves colimits of the shapes. -/
lemma preservesColimitsOfShapes_iff [Quasicategory X] [Quasicategory Y]
    [X.HasCardinalSmallColimits κ] (p : X ⟶ Y) :
    PreservesColimitsOfShapes K p ↔ PreservesCardinalSmallColimits p κ :=
  ⟨hK.preservesCardinalSmallColimits p, hK.preservesColimitsOfShapes⟩

end IsCardinalShapeFamily

/-- **Small colimits as colimits of a small family of shapes.** For a cardinal `κ` of the universe
`w`, there is a `w`-small family of `w`-small simplicial sets such that having or preserving
`κ`-small colimits is the same as having or preserving colimits of the shapes in the family. -/
theorem exists_isCardinalShapeFamily (κ : Cardinal.{w}) :
    ∃ (ι : Type w) (K : ι → SSet.{max w u}), IsCardinalShapeFamily κ K := by
  obtain ⟨ι, T, hT⟩ := exists_small_family_of_hasCardinalLT.{w, u} κ
  let I := {i : ι // HasCardinalLT (uliftFunctor.{u}.obj (T i)).N κ}
  have hI {L : SSet.{max w u}} (hL : HasCardinalLT L.N κ) {i : ι}
      (e : uliftFunctor.{u}.obj (T i) ≅ L) : HasCardinalLT (uliftFunctor.{u}.obj (T i)).N κ :=
    (hasCardinalLT_N_iff_of_iso e).2 hL
  refine ⟨I, fun i ↦ uliftFunctor.{u}.obj (T i.val), fun i ↦ ?_, fun i ↦ i.property, fun X _ h ↦
    ⟨fun L hL f ↦ ?_⟩, fun X Y _ _ _ p h ↦ ⟨fun L hL f g hg c hc ↦ ?_⟩⟩
  · change Small.{w} (Σ n : ℕ, ULift.{u} ((T i.val) _⦋n⦌))
    infer_instance
  · obtain ⟨i, ⟨e⟩⟩ := hT L hL
    obtain ⟨φ, hφ, hφ'⟩ := h ⟨i, hI hL e⟩ (e.hom ≫ f)
    refine (exists_isColimitCocone_iff f).1 ⟨join.map e.inv (𝟙 _) ≫ φ, ?_,
      (isColimitCocone_map_comp_iff _ _).2 hφ'⟩
    rw [join.inl_map_assoc, hφ, Iso.inv_hom_id_assoc]
  · obtain ⟨i, ⟨e⟩⟩ := hT L hL
    rw [← isColimitCocone_comp_iff, ← isColimitCocone_map_comp_iff e.hom, ← Category.assoc]
    exact h ⟨i, hI hL e⟩ _ ((isColimitCocone_map_comp_iff _ _).2 ((isColimitCocone_iff c).2 hc))

end SSet
