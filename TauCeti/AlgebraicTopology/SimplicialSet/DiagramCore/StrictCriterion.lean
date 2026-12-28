/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.Criterion
public import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.StrictGluing
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.Filtration

/-!
# Strict relative extensions from equivalences on diagram categories

Along a monomorphism, essential surjectivity on homotopy categories gives
strict extension. Full faithfulness gives paths over the identity between
extensions. Applying these two statements to the parameter and its boundary
gives the lifting property for arbitrary parameter inclusions.
-/

public section

open CategoryTheory Simplicial MonoidalClosed MorphismProperty

universe u

namespace SSet

open diagramCore

variable {A B L K Q X Y : SSet.{u}}

/-- In the presence of two monomorphisms, a relative comparison can be
strictified to a lift of the original square. -/
theorem extendsDiagramsUpToEquivalence_iff_hasLiftingProperty (f : L ⟶ K) [Mono f]
    (j : A ⟶ B) [Mono j] (Q : SSet.{u}) [Q.Quasicategory] :
    ExtendsDiagramsUpToEquivalence f j Q ↔ HasLiftingProperty f ((pre j).app Q) := by
  constructor
  · intro h
    refine ⟨fun {v a} sq ↦ ?_⟩
    obtain ⟨b, hb, H, h₀, h₁, he⟩ := h v a sq.w
    obtain ⟨u, hu, hu'⟩ := exists_comp_eq_of_core_path j f v a b hb H h₀ h₁ he
    exact ⟨⟨{ l := u, fac_left := hu, fac_right := hu' }⟩⟩
  · intro h v a e
    have sq : CommSq v f ((pre j).app Q) a := ⟨e⟩
    have ht : ∀ i : Fin 2, stdSimplex.δ i ≫ stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 Δ[0] :=
      fun _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _
    refine ⟨sq.lift, sq.fac_right, stdSimplex.isTerminalObj₀.from _ ≫ vertex v, ?_, ?_, ?_⟩
    · rw [← Category.assoc, ht, Category.id_comp]
    · rw [← Category.assoc, ht, Category.id_comp, sq.fac_left]
    · rw [Category.assoc, vertex_comp_ihom_map, e]

/-- For restriction along a monomorphism, fullness on homotopy categories
already implies strict lifting of edges with prescribed endpoints. -/
theorem full_mapHomotopyCategory_pre_app_iff (f : L ⟶ K) [Mono f]
    (Q : SSet.{u}) [Q.Quasicategory] :
    (mapHomotopyCategory ((pre f).app Q)).Full ↔
      HasLiftingProperty ∂Δ[1].ι ((pre f).app Q) := by
  rw [full_mapHomotopyCategory_iff_boundary_one, liftsBoundaryUpToEquivalence_pre_app_iff,
    extendsDiagramsUpToEquivalence_iff_hasLiftingProperty, hasLiftingProperty_pre_app_iff]

/-- A functor reflecting isomorphisms on homotopy categories reflects
factorization through the core. -/
lemma range_le_core_iff_of_reflectsIsomorphisms [X.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y) [(mapHomotopyCategory p).ReflectsIsomorphisms] (v : B ⟶ X) :
    Subcomplex.range (v ≫ p) ≤ Y.core ↔ Subcomplex.range v ≤ X.core := by
  rw [range_le_core_iff, range_le_core_iff]
  apply forall_congr'
  intro b
  let e := Edge.mk' (v.app _ b)
  have he : (e.map p).edge = (v ≫ p).app _ b := rfl
  rw [← he, Edge.isEquivalence_mk'_edge_iff,
    Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk,
    Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, ← mapHomotopyCategory_map_homMk]
  exact isIso_iff_of_reflects_iso _ _

/-- If a functor lifts edges with prescribed endpoints and reflects equivalences,
then the induced map on cores also lifts edges with prescribed endpoints. -/
theorem hasLiftingProperty_boundary_one_core_map [X.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y) [(mapHomotopyCategory p).ReflectsIsomorphisms]
    [HasLiftingProperty ∂Δ[1].ι p] : HasLiftingProperty ∂Δ[1].ι (core.map p) := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  have s : CommSq (a ≫ X.core.ι) ∂Δ[1].ι p (b ≫ Y.core.ι) :=
    ⟨by rw [Category.assoc, ← core.map_ι, ← Category.assoc, sq.w, Category.assoc]⟩
  have hr : Subcomplex.range s.lift ≤ X.core := by
    rw [← range_le_core_iff_of_reflectsIsomorphisms p, s.fac_right]
    exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le
  refine ⟨⟨{ l := Subcomplex.lift _ hr, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← cancel_mono X.core.ι, Category.assoc, Subcomplex.lift_ι, s.fac_left]
  · rw [← cancel_mono Y.core.ι, Category.assoc, core.map_ι, Subcomplex.lift_ι_assoc, s.fac_right]

/-- A path in the target lifts with given endpoints as soon as lifting
against the boundary of the interval holds. -/
lemma exists_interval_lift (p : X ⟶ Y) [HasLiftingProperty ∂Δ[1].ι p]
    (a b : Δ[0] ⟶ X) (h : Δ[1] ⟶ Y)
    (h₀ : stdSimplex.δ 1 ≫ h = a ≫ p) (h₁ : stdSimplex.δ 0 ≫ h = b ≫ p) :
    ∃ H : Δ[1] ⟶ X, stdSimplex.δ 1 ≫ H = a ∧ stdSimplex.δ 0 ≫ H = b ∧ H ≫ p = h := by
  let c := boundary.descOne (yonedaEquiv a) (yonedaEquiv b)
  have hc : boundary.ι 1 ≫ c = a := by
    simp only [c, boundary.ι_one_comp_descOne, Equiv.symm_apply_apply]
  have hd : boundary.ι 0 ≫ c = b := by
    simp only [c, boundary.ι_zero_comp_descOne, Equiv.symm_apply_apply]
  have s : CommSq c ∂Δ[1].ι p h := by
    refine ⟨(boundary.eq_ι_comp_iff _ _).mpr fun j ↦ ?_⟩
    rw [← Category.assoc, ← stdSimplex.yonedaEquiv_δ_comp]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> decide
    · rw [hd, h₁]
    · rw [hc, h₀]
  refine ⟨s.lift, ?_, ?_, s.fac_right⟩
  · exact yonedaEquiv.injective (by
      rw [stdSimplex.yonedaEquiv_δ_comp, ← (boundary.eq_ι_comp_iff _ _).mp s.fac_left.symm, hc])
  · exact yonedaEquiv.injective (by
      rw [stdSimplex.yonedaEquiv_δ_comp, ← (boundary.eq_ι_comp_iff _ _).mp s.fac_left.symm, hd])

/-- Along a monomorphism, essential surjectivity for the parameter and
full faithfulness for its boundary imply strict relative extension. -/
theorem hasLiftingProperty_pre_app_of_essSurj_of_fullyFaithful (f : L ⟶ K) [Mono f]
    (j : A ⟶ B) [Mono j] (Q : SSet.{u}) [Q.Quasicategory]
    [(mapHomotopyCategory ((pre f).app ((ihom B).obj Q))).EssSurj]
    [(mapHomotopyCategory ((pre f).app ((ihom A).obj Q))).Full]
    [(mapHomotopyCategory ((pre f).app ((ihom A).obj Q))).Faithful] :
    HasLiftingProperty f ((pre j).app Q) := by
  have := (full_mapHomotopyCategory_pre_app_iff f ((ihom A).obj Q)).mp inferInstance
  have := hasLiftingProperty_boundary_one_core_map ((pre f).app ((ihom A).obj Q))
  refine ⟨fun {v a} sq ↦ ?_⟩
  obtain ⟨x, hx⟩ := CategoricalFibration.surjective_app_zero_of_essSurj
    ((pre f).app ((ihom B).obj Q)) ((ihomObj₀Equiv L _).symm v)
  obtain ⟨b, rfl⟩ := (ihomObj₀Equiv K _).symm.surjective x
  rw [pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_eq_iff_eq] at hx
  have ht : ∀ i : Fin 2, stdSimplex.δ i ≫ stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 Δ[0] :=
    fun _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨G, g₀, g₁, he⟩ := exists_interval_lift (core.map ((pre f).app ((ihom A).obj Q)))
    (vertex a) (vertex (b ≫ (pre j).app Q)) (stdSimplex.isTerminalObj₀.from _ ≫ vertex (f ≫ a))
    (by rw [← Category.assoc, ht, Category.id_comp, vertex_comp_pre])
    (by rw [← Category.assoc, ht, Category.id_comp, vertex_comp_pre, ← Category.assoc, hx, sq.w])
  obtain ⟨u, hu, hu'⟩ := exists_comp_eq_of_core_paths j f v a b
    (stdSimplex.isTerminalObj₀.from _ ≫ vertex v) G
    (by rw [← Category.assoc, ht, Category.id_comp])
    (by rw [← Category.assoc, ht, Category.id_comp, hx]) g₀ g₁
    (by rw [he, Category.assoc, vertex_comp_ihom_map, sq.w])
  exact ⟨⟨{ l := u, fac_left := hu, fac_right := hu' }⟩⟩

/-- Restriction along a monomorphism which induces equivalences on homotopy
categories of diagrams into all quasicategories is a trivial fibration for
every quasicategory of coefficients. -/
theorem rlp_monomorphisms_pre_app_of_isEquivalence (f : L ⟶ K) [Mono f]
    (h : ∀ (D : SSet.{u}) [D.Quasicategory],
      (hoFunctor.map ((pre f).app D)).toFunctor.IsEquivalence)
    (Q : SSet.{u}) [Q.Quasicategory] :
    (monomorphisms SSet.{u}).rlp ((pre f).app Q) := by
  intro A B j (_ : Mono j)
  have : (mapHomotopyCategory ((pre f).app ((ihom A).obj Q))).IsEquivalence := h _
  have : (mapHomotopyCategory ((pre f).app ((ihom B).obj Q))).IsEquivalence := h _
  exact (hasLiftingProperty_pre_app_iff j f Q).mpr
    (hasLiftingProperty_pre_app_of_essSurj_of_fullyFaithful f j Q)

end SSet
