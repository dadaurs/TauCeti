/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization
import TauCeti.AlgebraicTopology.Quasicategory.Localization.Colimits
import TauCeti.AlgebraicTopology.Quasicategory.Localization.Criterion
import TauCeti.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# Natural localizations are detected on simplices

Let `φ : F ⟶ G` be a natural transformation of functors from simplicial sets to simplicial sets
which preserve colimits and monomorphisms, and let `W K` be a natural set of edges of `F K` which
`φ` sends to isomorphisms. If `φ` is a localization at `W` for every standard simplex, then it is a
localization at `W` for every simplicial set. The proof is by induction on skeleta, since
localizations glue along pushouts of monomorphisms, coproducts and sequences.

We also record that a map `f` with a section `s` is a localization at `W` if `f ≫ s` becomes
equivalent to the identity in every quasicategory in which `W` is inverted.

## Main results

* `SSet.IsLocalization.of_section`: a criterion for maps with a section.
* `SSet.IsLocalization.app_of_stdSimplex`: natural localizations are detected on simplices.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial

namespace SSet.IsLocalization

/-- A map `f` with a section `s` is a localization at `W` if it inverts `W` and `f ≫ s` is
equivalent to the identity after every map to a quasicategory which inverts `W`. -/
theorem of_section {X Y : SSet.{u}} {W : Set (X _⦋1⦌)} {f : X ⟶ Y} (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y)
    (hW : ∀ w ∈ W, IsIso (HomotopyCategory.homMk ((Edge.mk' w).map f)))
    (h : ∀ (E : SSet.{u}) [Quasicategory E] (g : X ⟶ E),
      (∀ w ∈ W, ((Edge.mk' w).map g).IsEquivalence) →
        Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (f ≫ s ≫ g)) ≅
          HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm g))) : IsLocalization f W := by
  refine isLocalization_iff_exists_nonempty_iso_and_forall_nonempty_iso.2
    ⟨hW, fun E _ ↦ ⟨fun g hg ↦ ⟨s ≫ g, h E g hg⟩, fun k k' ⟨i⟩ ↦ ?_⟩⟩
  have j := (mapHomotopyCategory ((pre s).app E)).mapIso i
  rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk, pre_app_app_ihomObj₀Equiv_symm,
    pre_app_app_ihomObj₀Equiv_symm, reassoc_of% hs, reassoc_of% hs] at j
  exact ⟨j⟩

variable {F G : SSet.{u} ⥤ SSet.{u}} [PreservesColimitsOfSize.{u, u} F]
  [PreservesColimitsOfSize.{u, u} G] [F.PreservesMonomorphisms] [G.PreservesMonomorphisms]
  {φ : F ⟶ G} {W : ∀ K : SSet.{u}, Set ((F.obj K) _⦋1⦌)}

open relativeCellComplexOfMono in
/-- **Natural localizations are detected on simplices.** If a natural transformation between
functors preserving colimits and monomorphisms is a localization at `W` on every standard simplex,
then it is so on every simplicial set. -/
theorem app_of_stdSimplex (hW : ∀ {K L : SSet.{u}} (f : K ⟶ L), ∀ w ∈ W K, (F.map f).app _ w ∈ W L)
    (hφ : ∀ (K : SSet.{u}), ∀ w ∈ W K, IsIso (HomotopyCategory.homMk ((Edge.mk' w).map (φ.app K))))
    (h : ∀ n : ℕ, IsLocalization (φ.app Δ[n]) (W Δ[n])) (K : SSet.{u}) :
    IsLocalization (φ.app K) (W K) := by
  -- The statement passes to coproducts, pushouts of monomorphisms and isomorphic simplicial sets.
  have cofan {ι : Type u} {X : ι → SSet.{u}} {P : SSet.{u}} (c : ∀ i, X i ⟶ P)
      (hc : IsColimit (Cofan.mk P c))
      (hX : ∀ i, IsLocalization (φ.app (X i)) (W (X i))) :
      IsLocalization (φ.app P) (W P) := by
    refine (of_isColimit_cofan (isColimitMapCoconeCofanMkEquiv F _ _ (isColimitOfPreserves F hc))
      (isColimitMapCoconeCofanMkEquiv G _ _ (isColimitOfPreserves G hc))
      (f' := fun i ↦ φ.app (X i)) (f := φ.app P) (fun i ↦ φ.naturality _) hX).of_subset ?_
      (hφ _)
    intro _ hw
    obtain ⟨i, w, hw', rfl⟩ := Set.mem_iUnion.1 hw
    exact hW _ w hw'
  have iso {X Y : SSet.{u}} (e : X ≅ Y) (hX : IsLocalization (φ.app X) (W X)) :
      IsLocalization (φ.app Y) (W Y) :=
    cofan (ι := PUnit) (X := fun _ ↦ X) (fun _ ↦ e.hom)
      (Cofan.IsColimit.mk _ (fun s ↦ e.inv ≫ s.inj ⟨⟩) (fun s _ ↦ e.hom_inv_id_assoc _)
        fun s m hm ↦ (Iso.eq_inv_comp e).2 (hm ⟨⟩)) fun _ ↦ hX
  have pushout {X₀ X₁ X₂ X : SSet.{u}} {t : X₀ ⟶ X₁} {l : X₀ ⟶ X₂} {r : X₁ ⟶ X} {b : X₂ ⟶ X}
      (sq : IsPushout t l r b) [Mono t] (h₀ : IsLocalization (φ.app X₀) (W X₀))
      (h₁ : IsLocalization (φ.app X₁) (W X₁)) (h₂ : IsLocalization (φ.app X₂) (W X₂)) :
      IsLocalization (φ.app X) (W X) := by
    refine (of_isPushout (sq.map F) (sq.map G) (φ.naturality t) (φ.naturality r)
      (φ.naturality b) h₀ h₁ h₂).of_subset ?_ (hφ _)
    rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    exacts [hW _ w hw, hW _ w hw]
  -- Induction on the skeleta.
  have key (n : ℕ) : ∀ (K : SSet.{u}),
      IsLocalization (φ.app (K.skeleton n)) (W (K.skeleton n)) := by
    induction n with
    | zero =>
      intro K
      rw [skeleton_zero]
      exact cofan (ι := PEmpty) (X := fun x ↦ x.elim) (fun x ↦ x.elim)
        (Cofan.IsColimit.mk _ (fun s ↦ Subcomplex.isInitialBot.to _) (fun s x ↦ x.elim)
          fun s m _ ↦ Subcomplex.isInitialBot.hom_ext _ _) fun x ↦ x.elim
    | succ n ih =>
      intro K
      have ih' (X : SSet.{u}) [X.HasDimensionLT n] : IsLocalization (φ.app X) (W X) :=
        iso (Subcomplex.eqToIso (skeleton_eq_top_of_hasDimensionLT X n) ≪≫ Subcomplex.topIso X)
          (ih X)
      rw [← skeletonOfMono_bot_eq_skeleton]
      have : Mono (l (Subcomplex.ι (⊥ : K.Subcomplex)) n) :=
        inferInstanceAs (Mono (Limits.Sigma.map
          (fun (_ : Cell _ n) ↦ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι)))
      refine pushout (isPushout (Subcomplex.ι (⊥ : K.Subcomplex)) n).flip (ih' _)
        (cofan _ (coproductIsCoproduct _) fun _ ↦ h n) ?_
      rw [skeletonOfMono_bot_eq_skeleton]
      exact ih K
  -- `K` is the union of its skeleta.
  let T := relativeCellComplex K
  have : ∀ n, Mono (T.F.map (homOfLE (Nat.le_add_right n 1))) := fun n ↦
    inferInstanceAs
    (Mono (Subcomplex.homOfLE ((skeletonOfMono (Subcomplex.ι (⊥ : K.Subcomplex))).monotone
      (Nat.le_add_right n 1))))
  have := preservesSmallestColimits_of_preservesColimits F
  have := preservesSmallestColimits_of_preservesColimits G
  have (n : ℕ) : Mono ((T.F ⋙ F).map (homOfLE (Nat.le_add_right n 1))) :=
    inferInstanceAs (Mono (F.map _))
  have (n : ℕ) : Mono ((T.F ⋙ G).map (homOfLE (Nat.le_add_right n 1))) :=
    inferInstanceAs (Mono (G.map _))
  refine (of_isColimit_nat (F := T.F ⋙ F) (G := T.F ⋙ G) (isColimitOfPreserves F T.isColimit)
    (isColimitOfPreserves G T.isColimit) (Functor.whiskerLeft T.F φ) (f := φ.app K)
    (W := fun n ↦ W (T.F.obj n)) (fun n ↦ φ.naturality _) fun n ↦ ?_).of_subset ?_ (hφ _)
  · change IsLocalization (φ.app (skeletonOfMono (Subcomplex.ι (⊥ : K.Subcomplex)) n))
      (W (skeletonOfMono (Subcomplex.ι (⊥ : K.Subcomplex)) n))
    rw [skeletonOfMono_bot_eq_skeleton]
    exact key n K
  · intro _ hw
    obtain ⟨n, w, hw', rfl⟩ := Set.mem_iUnion.1 hw
    exact hW _ w hw'

end SSet.IsLocalization
