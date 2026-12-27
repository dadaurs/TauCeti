/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction
public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Density
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalArrow
import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.LeftFibration
import TauCeti.AlgebraicTopology.Quasicategory.Comma

/-!
# Compact objects detect filtered colimits

Let `D` be a `κ`-accessible quasicategory. A cocone under a `κ`-filtered diagram in `D` is a colimit
cocone as soon as the functors corepresented by the `κ`-compact objects take it to colimit cocones
of spaces (`SSet.IsCardinalAccessible.isColimit_of_isCardinalFiltered`). The vertices of the
diagram need not be compact.

Consequently, if a left adjoint `F : C ⟶ D` between quasicategories preserves `κ`-compact objects
and `C` is `κ`-accessible, then its right adjoint preserves `κ`-filtered colimits
(`CategoryTheory.Bicategory.Adjunction.preservesCardinalFilteredColimits_right`).

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.5.7.2.
-/

public section

open CategoryTheory Limits Simplicial MorphismProperty HomotopicalAlgebra

universe w u

namespace SSet

open modelCategoryQuillen

variable {C D K : SSet.{u}} {κ : Cardinal.{w}}

/-- A restriction map of comma simplicial sets only depends on the diagram up to equality. -/
private lemma isWeakHomotopyEquivalence_map_of_eq {A B : SSet.{u}} {a : A ⟶ B} {i j : B ⟶ D}
    {i' j' : A ⟶ D} {x : D _⦋0⦌} (hi : a ≫ i = i') (hj : a ≫ j = j') (h : i = j)
    (hw : IsWeakHomotopyEquivalence (comma.map (b := x) a hi)) :
    IsWeakHomotopyEquivalence (comma.map (b := x) a hj) := by
  subst hi hj h
  exact hw

/-- The inclusion of `Δ[1]` into `K ⋆ Δ[1]` is right anodyne. -/
private lemma rightAnodyneExtensions_inr_stdSimplex_one (K : SSet.{u}) :
    rightAnodyneExtensions (join.inr K Δ[1]) := by
  have := join.isIso_inr (L := Δ[1]) (Subcomplex.not_nonempty_bot (X := K))
  rw [← Category.id_comp (join.inr K Δ[1]), ← join.inr_map (⊥ : K.Subcomplex).ι (𝟙 Δ[1])]
  rw [cancel_left_of_respectsIso rightAnodyneExtensions.{u}]
  exact join.rightAnodyneExtensions_map_id _
    (rightAnodyneExtensions_le_anodyneExtensions _ rightAnodyneExtensions.δ_one_zero)

/-- Let `m : K ⋆ Δ[1] ⟶ D` be a morphism of cocones. If `Hom_D(x, -)` takes the source of `m` to a
colimit cocone of spaces, then it does so for the target exactly when it takes the edge between the
cone points to an equivalence. -/
private lemma isWeakHomotopyEquivalence_map_inl_iff_of_join [Quasicategory D]
    (m : join K Δ[1] ⟶ D) (x : D _⦋0⦌) {m₀ m₁ : join K Δ[0] ⟶ D} {p : K ⟶ D} {e : Δ[1] ⟶ D}
    {y : Δ[0] ⟶ D} (hm₀ : join.map (𝟙 K) (stdSimplex.δ 1) ≫ m = m₀)
    (hm₁ : join.map (𝟙 K) (stdSimplex.δ 0) ≫ m = m₁) (hp₀ : join.inl K Δ[0] ≫ m₀ = p)
    (hp₁ : join.inl K Δ[0] ≫ m₁ = p) (he : join.inr K Δ[1] ≫ m = e)
    (hy : stdSimplex.δ (1 : Fin 2) ≫ e = y)
    (h₀ : IsWeakHomotopyEquivalence (comma.map (b := x) (join.inl K Δ[0]) hp₀)) :
    IsWeakHomotopyEquivalence (comma.map (b := x) (join.inl K Δ[0]) hp₁) ↔
      IsWeakHomotopyEquivalence (comma.map (b := x) (stdSimplex.δ (1 : Fin 2)) hy) := by
  -- Restrictions along right anodyne maps are weak homotopy equivalences.
  have hr {A B : SSet.{u}} {a : A ⟶ B} (ha : rightAnodyneExtensions a) (i : B ⟶ D) {i' : A ⟶ D}
      (h : a ≫ i = i') : IsWeakHomotopyEquivalence (comma.map (b := x) a h) :=
    (rightAnodyneExtensions_le_anodyneExtensions _
      (comma.rightAnodyneExtensions_map x ha h)).isWeakHomotopyEquivalence
  -- Two factorizations of the restriction along a composite.
  have hc {A B B' E : SSet.{u}} {a : A ⟶ B} {b : B ⟶ E} {a' : A ⟶ B'} {b' : B' ⟶ E}
      (h : a ≫ b = a' ≫ b') (i : E ⟶ D) (i₁ : B ⟶ D) (hi₁ : b ≫ i = i₁) (i₂ : B' ⟶ D)
      (hi₂ : b' ≫ i = i₂) (i₀ : A ⟶ D) (hi : a ≫ i₁ = i₀) (hi' : a' ≫ i₂ = i₀) :
      comma.map (b := x) a hi ≫ comma.map b hi₁ = comma.map a' hi' ≫ comma.map b' hi₂ := by
    rw [comma.map_comp, comma.map_comp]
    simp only [h]
  -- The restriction of `m` to the last vertex of `Δ[1]`.
  have w₁ : IsWeakHomotopyEquivalence (comma.map (b := x)
      (join.map (𝟙 K) (stdSimplex.δ (0 : Fin 2))) hm₁) := by
    have h₁ := hr (join.rightAnodyneExtensions_inr K) m₁ rfl
    have h₂ := hr rightAnodyneExtensions.δ_one_zero e rfl
    have h₃ := hr (rightAnodyneExtensions_inr_stdSimplex_one K) m he
    have hw : join.inr K Δ[0] ≫ m₁ = stdSimplex.δ (0 : Fin 2) ≫ e := by
      rw [← hm₁, ← he, join.inr_map_assoc]
    have h := hc (join.inr_map (𝟙 K) (stdSimplex.δ (0 : Fin 2))) m m₁ hm₁ e he _ rfl hw.symm
    have : IsWeakHomotopyEquivalence (comma.map (b := x) (join.inr K Δ[0]) rfl ≫
        comma.map (join.map (𝟙 K) (stdSimplex.δ (0 : Fin 2))) hm₁) := by
      have h₂' := hr rightAnodyneExtensions.δ_one_zero e hw.symm
      rw [h]
      infer_instance
    exact .of_precomp (comma.map (b := x) (join.inr K Δ[0]) rfl) _
  -- The edge between the cone points and the restriction to the first vertex of `Δ[1]`.
  have w₂ : IsWeakHomotopyEquivalence (comma.map (b := x) (stdSimplex.δ (1 : Fin 2)) hy) ↔
      IsWeakHomotopyEquivalence (comma.map (b := x)
        (join.map (𝟙 K) (stdSimplex.δ (1 : Fin 2))) hm₀) := by
    have hw : join.inr K Δ[0] ≫ m₀ = y := by rw [← hm₀, ← hy, ← he, join.inr_map_assoc]
    have h₁ := hr (join.rightAnodyneExtensions_inr K) m₀ hw
    have h₃ := hr (rightAnodyneExtensions_inr_stdSimplex_one K) m he
    have h := hc (join.inr_map (𝟙 K) (stdSimplex.δ (1 : Fin 2))) m m₀ hm₀ e he _ hw hy
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · have : IsWeakHomotopyEquivalence (comma.map (b := x) (join.inr K Δ[0]) hw ≫
        comma.map (join.map (𝟙 K) (stdSimplex.δ (1 : Fin 2))) hm₀) := h ▸ inferInstance
      exact .of_precomp (comma.map (b := x) (join.inr K Δ[0]) hw) _
    · have : IsWeakHomotopyEquivalence (comma.map (b := x) (stdSimplex.δ (1 : Fin 2)) hy ≫
        comma.map (join.inr K Δ[1]) he) := h ▸ inferInstance
      exact .of_postcomp _ (comma.map (b := x) (join.inr K Δ[1]) he)
  -- Both restrictions of `m` to `K ⋆ Δ[0]` restrict further to the same map on `K`.
  have h := hc (a := join.inl K Δ[0]) (a' := join.inl K Δ[0])
    (b := join.map (𝟙 K) (stdSimplex.δ (0 : Fin 2)))
    (b' := join.map (𝟙 K) (stdSimplex.δ (1 : Fin 2)))
    (by rw [join.inl_map, join.inl_map]) m m₁ hm₁ m₀ hm₀ p hp₁ hp₀
  rw [w₂]
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have : IsWeakHomotopyEquivalence (comma.map (b := x) (join.inl K Δ[0]) hp₀ ≫
      comma.map (join.map (𝟙 K) (stdSimplex.δ (1 : Fin 2))) hm₀) := h ▸ inferInstance
    exact .of_precomp (comma.map (b := x) (join.inl K Δ[0]) hp₀) _
  · have : IsWeakHomotopyEquivalence (comma.map (b := x) (join.inl K Δ[0]) hp₁ ≫
      comma.map (join.map (𝟙 K) (stdSimplex.δ (0 : Fin 2))) hm₁) := h ▸ inferInstance
    exact .of_postcomp _ (comma.map (b := x) (join.map (𝟙 K) (stdSimplex.δ (0 : Fin 2))) hm₁)

namespace coslice

/-- Let `e : c ⟶ c'` be an edge between cocones under `p`. If `Hom_D(x, -)` takes `c` to a colimit
cocone of spaces, then it does so for `c'` exactly when it takes the edge between the cone points
to an equivalence. -/
theorem isWeakHomotopyEquivalence_map_iff_of_edge [Quasicategory D] {p : K ⟶ D}
    {c c' : (coslice p) _⦋0⦌} (e : Edge c c') (x : D _⦋0⦌)
    (h₀ : IsWeakHomotopyEquivalence
      (comma.map (b := x) (join.inl K Δ[0]) (objEquiv c).property)) :
    IsWeakHomotopyEquivalence (comma.map (b := x) (join.inl K Δ[0]) (objEquiv c').property) ↔
      IsWeakHomotopyEquivalence (comma.map (b := x)
        (i := yonedaEquiv.symm ((coslice.π p).app _ e.edge)) (stdSimplex.δ (1 : Fin 2)) rfl) := by
  refine isWeakHomotopyEquivalence_map_inl_iff_of_join (homEquiv (yonedaEquiv.symm e.edge)).val x
    ?_ ?_ _ _ ?_ _ h₀
  · rw [← homEquiv_comp_coe, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
    exact congrArg Subtype.val (objEquiv_apply c).symm
  · rw [← homEquiv_comp_coe, stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]
    exact congrArg Subtype.val (objEquiv_apply c').symm
  · rw [← comp_π, yonedaEquiv_symm_comp]

end coslice

namespace IsCardinalAccessible

variable [Quasicategory D] [IsCardinalAccessible D κ]

/-- **Compact objects detect equivalences**, in the form of the functors which they corepresent. -/
theorem isEquivalence_of_isWeakHomotopyEquivalence_comma {y z : D _⦋0⦌} (e : Edge y z)
    (h : ∀ x : D _⦋0⦌, IsCardinalCompact x κ → IsWeakHomotopyEquivalence
      (comma.map (b := x) (i := yonedaEquiv.symm e.edge) (stdSimplex.δ (1 : Fin 2)) rfl)) :
    e.IsEquivalence := by
  -- Write `y` as a filtered colimit of compact objects. Its cocone, composed with `e`, is a colimit
  -- cocone.
  obtain ⟨J, _, _, q, a, ha, hy⟩ := exists_isColimit_compactObjects (κ := κ) y
  obtain rfl : (coslice.π _).app _ a = y := by
    rw [coslice.π_app, hy, yonedaEquiv_const]
  obtain ⟨a', rfl, e', he'⟩ := LeftFibration.exists_edge_lift (coslice.π _) e
  refine (Edge.isEquivalence_iff_of_edge_eq (e := e'.map (coslice.π _)) (e' := e) he').1
    ((ha.isColimit_iff_isEquivalence_map_π e').1 ?_)
  refine isColimit_of_isWeakHomotopyEquivalence (κ := κ) q fun x hx ↦ ?_
  refine (coslice.isWeakHomotopyEquivalence_map_iff_of_edge e' x
    (IsCardinalCompact.isWeakHomotopyEquivalence_map (x := x) κ ha)).2 ?_
  exact isWeakHomotopyEquivalence_map_of_eq rfl rfl (congrArg yonedaEquiv.symm he').symm (h x hx)

/-- **Compact objects detect filtered colimits.** In a `κ`-accessible quasicategory, a cocone under
a `κ`-filtered diagram is a colimit cocone as soon as the functors corepresented by the `κ`-compact
objects take it to colimit cocones of spaces. -/
theorem isColimit_of_isCardinalFiltered [Small.{w} (Σ n : ℕ, K _⦋n⦌)] [K.IsCardinalFiltered κ]
    {p : K ⟶ D} {c : (coslice p) _⦋0⦌} (h : ∀ x : D _⦋0⦌, IsCardinalCompact x κ →
      IsWeakHomotopyEquivalence
        (comma.map (b := x) (join.inl K Δ[0]) (coslice.objEquiv c).property)) :
    coslice.IsColimit p c := by
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := D) (κ := κ)
  obtain ⟨a, ha⟩ := HasCardinalFilteredColimits.exists_isColimit (κ := κ) p
  obtain ⟨e⟩ := ((coslice.isColimit_iff a).1 ha).nonempty_edge c
  refine (ha.isColimit_iff_isEquivalence_map_π e).2
    (isEquivalence_of_isWeakHomotopyEquivalence_comma (κ := κ) _ fun x hx ↦ ?_)
  exact (coslice.isWeakHomotopyEquivalence_map_iff_of_edge e x
    (IsCardinalCompact.isWeakHomotopyEquivalence_map (x := x) κ ha)).1 (h x hx)

end IsCardinalAccessible

end SSet

namespace CategoryTheory.Bicategory.Adjunction

open SSet

/-- **A right adjoint preserves `κ`-filtered colimits if its left adjoint preserves `κ`-compact
objects**, for a left adjoint defined on a `κ`-accessible quasicategory. -/
theorem preservesCardinalFilteredColimits_right {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Bicategory.Adjunction F G) {κ : Cardinal.{w}} [IsCardinalAccessible C.obj κ]
    (hF : ∀ x : C.obj _⦋0⦌, IsCardinalCompact x κ → IsCardinalCompact (F.hom.app _ x) κ) :
    SSet.PreservesCardinalFilteredColimits G.hom κ where
  isColimit_map K _ _ p q h c hc := by
    refine IsCardinalAccessible.isColimit_of_isCardinalFiltered (κ := κ) fun x hx ↦ ?_
    have := hF x hx
    obtain ⟨u, hu, he⟩ := adj.exists_isInitialVertex_comma x
    have h₁ : IsWeakHomotopyEquivalence (comma.map (b := (comma.π G.hom x).app _ u)
        (join.inl K Δ[0]) (coslice.objEquiv c).property) := by
      rw [he]
      exact IsCardinalCompact.isWeakHomotopyEquivalence_map κ hc
    refine isWeakHomotopyEquivalence_map_of_eq _ _ ?_
      ((comma.isWeakHomotopyEquivalence_map_iff_of_isInitialVertex G.hom hu _ _).1 h₁)
    rw [coslice.objEquiv_map_app_coe, join.map_id, Category.id_comp]

end CategoryTheory.Bicategory.Adjunction
