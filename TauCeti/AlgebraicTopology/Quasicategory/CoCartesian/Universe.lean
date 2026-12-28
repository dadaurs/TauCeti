/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner
public import TauCeti.AlgebraicTopology.SimplicialSet.SmallFibration.Basic

import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornExtension
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Local
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.ULift
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.ULift
import TauCeti.AlgebraicTopology.SimplicialSet.HornULift
import TauCeti.AlgebraicTopology.SimplicialSet.Shrink
import TauCeti.AlgebraicTopology.SimplicialSet.SmallFibration.Classify

/-!
# The universe of small coCartesian fibrations

CoCartesian fibrations are stable under base change and can be checked on the base changes to
simplices, so that small coCartesian fibrations are classified by a simplicial set
`SSet.smallFibrations SSet.coCartesianFibrations`. Since every coCartesian fibration over an inner
horn extends to the simplex, this simplicial set is a quasicategory
(`SSet.quasicategory_smallFibrations_coCartesianFibrations`), a model of the ∞-category of small
∞-categories. By lifting against it, every coCartesian fibration extends along every inner anodyne
extension (`SSet.CoCartesianFibration.exists_extension_of_innerAnodyneExtensions`).

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Section 5.2.
* J. Lurie, *Higher Topos Theory*, Section 3.3.2.
-/

public section

universe w u

open CategoryTheory Limits Simplicial

namespace SSet

/-- The class of coCartesian fibrations. -/
@[expose]
def coCartesianFibrations : MorphismProperty SSet.{u} := fun _ _ p ↦ CoCartesianFibration p

lemma coCartesianFibrations_iff {X S : SSet.{u}} (p : X ⟶ S) :
    coCartesianFibrations p ↔ CoCartesianFibration p :=
  Iff.rfl

instance : coCartesianFibrations.{u}.IsStableUnderBaseChange where
  of_isPullback sq h :=
    have := (coCartesianFibrations_iff _).1 h
    CoCartesianFibration.of_isPullback sq

instance : IsLocalOnSimplices coCartesianFibrations.{u} where
  of_forall_stdSimplex _ h := CoCartesianFibration.of_forall_stdSimplex h

private lemma isPullback_uliftFunctor_map_iff {X Y Z W : SSet.{u}} {f : X ⟶ Y} {g : X ⟶ Z}
    {h : Y ⟶ W} {k : Z ⟶ W} :
    IsPullback (uliftFunctor.{w}.map f) (uliftFunctor.{w}.map g) (uliftFunctor.{w}.map h)
      (uliftFunctor.{w}.map k) ↔ IsPullback f g h k := by
  have : PreservesLimitsOfShape WalkingCospan uliftFunctor.{w, u} :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj CategoryTheory.uliftFunctor.{w, u}))
  exact ⟨fun h ↦ h.of_map_of_faithful _, fun h ↦ h.map _⟩

/-- A map whose source and target are small is isomorphic to the universe lift of a map, over any
identification of the target with a universe lift. -/
private lemma exists_uliftFunctor_map_eq {X B : SSet.{w + 1}} {B₀ : SSet.{w}}
    [Small.{w} (Σ n : ℕ, X _⦋n⦌)] (p : X ⟶ B) (b : uliftFunctor.{w + 1}.obj B₀ ≅ B) :
    ∃ (X₀ : SSet.{w}) (a : uliftFunctor.{w + 1}.obj X₀ ≅ X) (p₀ : X₀ ⟶ B₀),
      uliftFunctor.{w + 1}.map p₀ = a.hom ≫ p ≫ b.inv := by
  obtain ⟨X₀, ⟨a⟩⟩ := exists_iso_uliftFunctor_obj.{w, w + 1} X
  exact ⟨X₀, a, uliftFunctor.{w + 1}.preimage _, uliftFunctor.{w + 1}.map_preimage _⟩

/-- **Small coCartesian fibrations are classified by a quasicategory.** -/
instance quasicategory_smallFibrations_coCartesianFibrations :
    (smallFibrations.{w} coCartesianFibrations).Quasicategory := by
  refine ⟨fun {n k} φ h₀ hn ↦ ?_⟩
  have := small_sigma_stdSimplex.{w, w + 1} (n + 2)
  have := small_sigma_subcomplex.{w} (Λ[n + 2, k] : Subcomplex.{w + 1} _)
  have := small_sigma_of_hasSmallFibers.{w} (smallFibrations.fibration φ).proj
  have hc : CoCartesianFibration (smallFibrations.fibration φ).proj :=
    (smallFibrations.fibration φ).mem
  -- Extend the coCartesian fibration in the smaller universe.
  obtain ⟨X, a, p, hp⟩ :=
    exists_uliftFunctor_map_eq (smallFibrations.fibration φ).proj (hornUliftIso (n + 2) k)
  have : CoCartesianFibration p := by
    rw [← coCartesianFibration_uliftFunctor_map_iff.{w + 1}, ← coCartesianFibrations_iff, hp,
      coCartesianFibrations.cancel_left_of_respectsIso,
      coCartesianFibrations.cancel_right_of_respectsIso]
    exact hc
  obtain ⟨G, π, x, _, sq⟩ := CoCartesianFibration.exists_extension_horn p h₀ hn
  have hπ : coCartesianFibrations
      (uliftFunctor.{w + 1}.map π ≫ stdSimplexUliftIso.hom.app ⦋n + 2⦌) := by
    rw [coCartesianFibrations.cancel_right_of_respectsIso]
    exact coCartesianFibration_uliftFunctor_map_iff.2 ‹_›
  have : Small.{w} (Σ n : ℕ, G _⦋n⦌) := inferInstance
  have := small_sigma_uliftFunctor.{w, w, w + 1} G
  have := HasSmallFibers.of_small.{w}
    (uliftFunctor.{w + 1}.map π ≫ stdSimplexUliftIso.hom.app ⦋n + 2⦌)
  have sq' : IsPullback (a.inv ≫ uliftFunctor.{w + 1}.map x) (smallFibrations.fibration φ).proj
      (uliftFunctor.{w + 1}.map π ≫ stdSimplexUliftIso.hom.app ⦋n + 2⦌) Λ[n + 2, k].ι := by
    refine IsPullback.of_iso (isPullback_uliftFunctor_map_iff.2 sq) a (Iso.refl _)
      (hornUliftIso _ _) (stdSimplexUliftIso.app _) (by simp) (by simp [hp]) (by simp) ?_
    exact (hornUliftIso_hom_ι _ _).symm
  obtain ⟨ψ, -, hψ, -⟩ := smallFibrations.exists_classify_extension _ φ _ hπ _ sq'
  exact ⟨ψ, hψ.symm⟩

/-- **CoCartesian fibrations extend along inner anodyne extensions.** -/
theorem CoCartesianFibration.exists_extension_of_innerAnodyneExtensions {A B X : SSet.{u}}
    {i : A ⟶ B} (hi : innerAnodyneExtensions i) (p : X ⟶ A) [CoCartesianFibration p] :
    ∃ (Y : SSet.{u}) (π : Y ⟶ B) (x : X ⟶ Y), CoCartesianFibration π ∧ IsPullback x p π i := by
  have := small_sigma_uliftFunctor.{u, u, u + 1} X
  have := small_sigma_uliftFunctor.{u, u, u + 1} B
  have := HasSmallFibers.of_small.{u} (uliftFunctor.{u + 1}.map p)
  -- Classify the fibration in the larger universe and extend the classifying map.
  obtain ⟨φ, e, he⟩ := smallFibrations.exists_classify (P := coCartesianFibrations)
    (uliftFunctor.{u + 1}.map p) (coCartesianFibration_uliftFunctor_map_iff.2 ‹_›)
  have := (quasicategory_iff_of_isTerminal
    (terminal.from (smallFibrations.{u} coCartesianFibrations)) terminalIsTerminal).1 inferInstance
  have := innerAnodyneExtensions_uliftFunctor_map.{u + 1} hi _ (mem_innerFibrations
    (terminal.from (smallFibrations.{u} coCartesianFibrations)))
  have sq : CommSq φ (uliftFunctor.{u + 1}.map i)
    (terminal.from (smallFibrations.{u} coCartesianFibrations)) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  obtain ⟨ψ, rfl⟩ : ∃ ψ, uliftFunctor.{u + 1}.map i ≫ ψ = φ := ⟨sq.lift, sq.fac_left⟩
  obtain ⟨E, e, he⟩ : ∃ (E : SmallFibration.{u} coCartesianFibrations (uliftFunctor.{u + 1}.obj B))
      (e : uliftFunctor.{u + 1}.obj X ≅ (E.pullback (uliftFunctor.{u + 1}.map i)).total),
      e.hom ≫ (E.pullback (uliftFunctor.{u + 1}.map i)).proj = uliftFunctor.{u + 1}.map p :=
    ⟨smallFibrations.fibration ψ, by rw [← smallFibrations.fibration_comp]; exact ⟨e, he⟩⟩
  have := small_sigma_of_hasSmallFibers.{u} E.proj
  obtain ⟨Y, a, π, hπ⟩ := exists_uliftFunctor_map_eq E.proj (Iso.refl _)
  have hπ' : uliftFunctor.{u + 1}.map π = a.hom ≫ E.proj := by simpa using hπ
  let x : X ⟶ Y := uliftFunctor.{u + 1}.preimage
    (e.hom ≫ E.pullbackMap (uliftFunctor.{u + 1}.map i) ≫ a.inv)
  have hx : uliftFunctor.{u + 1}.map x =
      e.hom ≫ E.pullbackMap (uliftFunctor.{u + 1}.map i) ≫ a.inv :=
    uliftFunctor.{u + 1}.map_preimage _
  refine ⟨Y, π, x, ?_, isPullback_uliftFunctor_map_iff.{u + 1}.1 ?_⟩
  · rw [← coCartesianFibration_uliftFunctor_map_iff.{u + 1}, ← coCartesianFibrations_iff, hπ',
      coCartesianFibrations.cancel_left_of_respectsIso]
    exact E.mem
  · exact IsPullback.of_iso (E.isPullback_pullbackMap (uliftFunctor.{u + 1}.map i)) e.symm a.symm
      (Iso.refl _) (Iso.refl _) (by simp [hx]) (by simp [← he]) (by simp [hπ']) (by simp)

end SSet
