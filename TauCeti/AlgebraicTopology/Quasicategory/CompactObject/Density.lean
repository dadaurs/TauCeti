/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Final
public import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.Cocone
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.LeftComma
import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.PreservesColimit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Apex
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.CommaComparison
import TauCeti.AlgebraicTopology.Quasicategory.Slice.IdVertex
import TauCeti.AlgebraicTopology.SimplicialSet.Join.ConeCollapse

/-!
# Density of compact objects

Let `C` be a quasicategory with full subcategory `C^κ` of `κ`-compact objects, and let `x` be a
vertex of `C` that is a colimit of a `κ`-filtered diagram `p : K ⟶ C` of `κ`-compact objects. The
colimit cocone defines a map from `K` to the simplicial set `C^κ ×_C C_{/x}` of edges `y ⟶ x` with
`y` a `κ`-compact object. We show that this map is final (`SSet.isFinal_lift_compactObjects`). It
follows that a functor `G : C ⟶ D` which preserves the colimit of `p` takes the canonical cocone of
`C^κ ×_C C_{/x}` to a colimit cocone (`SSet.isColimit_pointwiseCocone_compactObjects`).

If `C` is `κ`-accessible, this applies to all vertices `x`. In particular, the `κ`-compact objects
are dense in `C` (`SSet.IsCardinalAccessible.isColimit_pointwiseCocone_id`): the identity of `C` is
a left Kan extension of the inclusion `C^κ ⟶ C` along itself. If moreover `D` has `κ`-filtered
colimits, then a functor `G : C ⟶ D` preserves `κ`-filtered colimits if and only if it is a left
Kan extension of its restriction to `C^κ`
(`SSet.IsCardinalAccessible.preservesCardinalFilteredColimits_iff`).

## References

* J. Lurie, *Higher Topos Theory*, Lemmas 5.1.5.3 and 5.3.5.8, Propositions 5.3.5.10 and 5.3.5.11
  and Theorem 4.1.3.1.
-/

public section

open CategoryTheory Limits Simplicial MorphismProperty

universe w u

namespace SSet

variable {C D K : SSet.{u}} {κ : Cardinal.{w}}

variable [Quasicategory C]

/-- Let `r : K ⋆ Δ[0] ⟶ C` be a cocone with vertex `x`, and `q : K ⟶ C_{/x}` the corresponding map.
Let `y` be a vertex of `C_{/x}` over a vertex `y'` of `C` such that `Hom_C(y', -)` takes the cocone
to a colimit cocone of spaces. Then the simplicial set `K ×_{C_{/x}} (C_{/x})_{y/}` is weakly
contractible. -/
theorem isWeaklyContractible_comma_homEquiv_symm_of_isWeakHomotopyEquivalence {p : K ⟶ C}
    {a : (coslice p) _⦋0⦌} {x : C _⦋0⦌} (hx : join.inr _ _ ≫ (coslice.objEquiv a).val = const x)
    (y : (slice (const x : Δ[0] ⟶ C)) _⦋0⦌)
    (ha : IsWeakHomotopyEquivalence
      (comma.map (b := (slice.π _).app _ y) (join.inl K Δ[0]) (coslice.objEquiv a).property)) :
    IsWeaklyContractible (comma (slice.homEquiv.symm ⟨(coslice.objEquiv a).val, hx⟩) y) := by
  let v := (coslice.objEquiv a).val
  -- Degenerate `v` to a cocone in the slice whose vertex is the identity of `x`.
  have hr : join.inr _ _ ≫ join.coneCollapse K ≫ v = const x := by
    rw [join.inr_coneCollapse_assoc]
    exact hx
  let q : join K Δ[0] ⟶ slice (const x : Δ[0] ⟶ C) := slice.homEquiv.symm ⟨_, hr⟩
  have hq : join.inl _ _ ≫ q = slice.homEquiv.symm ⟨v, hx⟩ := by
    apply slice.hom_ext
    rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      join.map_inl_id_coneCollapse_assoc]
  have hq' : join.inr _ _ ≫ q = const (slice.idVertex x) := by
    rw [slice.const_idVertex]
    apply slice.hom_ext
    rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      join.map_inr_id_coneCollapse_assoc]
    exact (congrArg (_ ≫ ·) hx).trans (comp_const _ _)
  have hπ : q ≫ slice.π _ = v := by
    rw [slice.comp_π, Equiv.apply_symm_apply, join.inl_coneCollapse_assoc]
  rw [← hq]
  exact (comma.isWeakHomotopyEquivalence_map_inl_iff (slice.isTerminalVertex_idVertex x) q hq'
    (coslice.objEquiv a).property hπ ((slice.π _).app _ y)).1 ha y rfl

/-- Let `r : K ⋆ Δ[0] ⟶ C` be a colimit cocone of a `κ`-filtered diagram, with vertex `x`, and
`q : K ⟶ C_{/x}` the corresponding map. For every vertex `y` of `C_{/x}` whose image in `C` is
`κ`-compact, the simplicial set `K ×_{C_{/x}} (C_{/x})_{y/}` is weakly contractible. -/
theorem isWeaklyContractible_comma_homEquiv_symm [Small.{w} (Σ n : ℕ, K _⦋n⦌)]
    [K.IsCardinalFiltered κ] {p : K ⟶ C} {a : (coslice p) _⦋0⦌} (ha : coslice.IsColimit p a)
    {x : C _⦋0⦌} (hx : join.inr _ _ ≫ (coslice.objEquiv a).val = const x)
    (y : (slice (const x : Δ[0] ⟶ C)) _⦋0⦌) [IsCardinalCompact ((slice.π _).app _ y) κ] :
    IsWeaklyContractible (comma (slice.homEquiv.symm ⟨(coslice.objEquiv a).val, hx⟩) y) :=
  isWeaklyContractible_comma_homEquiv_symm_of_isWeakHomotopyEquivalence hx y
    (IsCardinalCompact.isWeakHomotopyEquivalence_map (x := (slice.π _).app _ y) κ ha)

/-- Let `x` be the vertex of a cocone of a diagram `K ⟶ C^κ ⟶ C` of `κ`-compact objects in a
quasicategory `C`, such that the functors corepresented by the `κ`-compact objects take it to
colimit cocones of spaces. The map `K ⟶ C^κ ×_C C_{/x}` given by the cocone is final. -/
theorem isFinal_lift_compactObjects_of_isWeakHomotopyEquivalence (p : K ⟶ C.compactObjects κ)
    {a : (coslice (p ≫ (C.compactObjects κ).ι)) _⦋0⦌} (ha : ∀ y : C _⦋0⦌, IsCardinalCompact y κ →
      IsWeakHomotopyEquivalence
        (comma.map (b := y) (join.inl K Δ[0]) (coslice.objEquiv a).property))
    {x : C _⦋0⦌} (hx : join.inr _ _ ≫ (coslice.objEquiv a).val = const x) :
    IsFinal (leftComma.lift p (coslice.objEquiv a).val hx (coslice.objEquiv a).property) := by
  have key {S : C.Subcomplex} (hS : S = C.fullEnhancedSubcategory (IsCardinalCompact · κ))
      (p : K ⟶ S) {a : (coslice (p ≫ S.ι)) _⦋0⦌} (ha : ∀ y : C _⦋0⦌, IsCardinalCompact y κ →
        IsWeakHomotopyEquivalence
          (comma.map (b := y) (join.inl K Δ[0]) (coslice.objEquiv a).property))
      (hx : join.inr _ _ ≫ (coslice.objEquiv a).val = const x) :
      IsFinal (leftComma.lift p (coslice.objEquiv a).val hx (coslice.objEquiv a).property) := by
    subst hS
    refine (leftComma.isFinal_iff_of_fullEnhancedSubcategory _).2 fun y hy ↦ ?_
    rw [leftComma.lift_toSlice]
    exact isWeaklyContractible_comma_homEquiv_symm_of_isWeakHomotopyEquivalence hx y (ha _ hy)
  exact key (compactObjects_eq _ _) p ha hx

/-- Let `x` be the vertex of a colimit cocone of a `κ`-filtered diagram `K ⟶ C^κ ⟶ C` of
`κ`-compact objects in a quasicategory `C`. The map `K ⟶ C^κ ×_C C_{/x}` given by the cocone is
final. -/
theorem isFinal_lift_compactObjects [Small.{w} (Σ n : ℕ, K _⦋n⦌)] [K.IsCardinalFiltered κ]
    (p : K ⟶ C.compactObjects κ) {a : (coslice (p ≫ (C.compactObjects κ).ι)) _⦋0⦌}
    (ha : coslice.IsColimit _ a) {x : C _⦋0⦌}
    (hx : join.inr _ _ ≫ (coslice.objEquiv a).val = const x) :
    IsFinal (leftComma.lift p (coslice.objEquiv a).val hx (coslice.objEquiv a).property) :=
  isFinal_lift_compactObjects_of_isWeakHomotopyEquivalence p
    (fun y _ ↦ IsCardinalCompact.isWeakHomotopyEquivalence_map (x := y) κ ha) hx

variable [Quasicategory D]

/-- Let `x` be the vertex of a colimit cocone of a `κ`-filtered diagram of `κ`-compact objects in a
quasicategory `C`. If `G : C ⟶ D` preserves this colimit, then `G x` is the colimit of the canonical
diagram `C^κ ×_C C_{/x} ⟶ C ⟶ D`. -/
theorem isColimit_pointwiseCocone_compactObjects [Small.{w} (Σ n : ℕ, K _⦋n⦌)]
    [K.IsCardinalFiltered κ] {p : K ⟶ C.compactObjects κ}
    {a : (coslice (p ≫ (C.compactObjects κ).ι)) _⦋0⦌} (ha : coslice.IsColimit _ a) {x : C _⦋0⦌}
    (hx : join.inr _ _ ≫ (coslice.objEquiv a).val = const x) {G : C ⟶ D}
    (hG : coslice.IsColimit ((p ≫ (C.compactObjects κ).ι) ≫ G)
      ((coslice.map (𝟙 K) G (Category.id_comp _)).app _ a)) :
    coslice.IsColimit _ (leftComma.pointwiseCocone (C.compactObjects κ).ι x G) := by
  refine (coslice.isColimit_map_iff_of_isFinal (isFinal_lift_compactObjects p ha hx)
    (p := leftComma.π _ x ≫ (C.compactObjects κ).ι ≫ G) (r := (p ≫ (C.compactObjects κ).ι) ≫ G) (by
      rw [Category.comp_id, leftComma.lift_π_assoc, Category.assoc]) _).1 (hG.of_val_eq ?_)
  have hv := leftComma.map_lift_coconeMap p (coslice.objEquiv a).val hx
    (coslice.objEquiv a).property
  rw [coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe,
    leftComma.objEquiv_pointwiseCocone_coe, Category.comp_id, reassoc_of% hv, join.map_id,
    Category.id_comp]

namespace IsCardinalAccessible

variable [IsCardinalAccessible C κ]

/-- In a `κ`-accessible quasicategory, every vertex `x` is the vertex of a colimit cocone of a small
`κ`-filtered diagram of `κ`-compact objects. -/
theorem exists_isColimit_compactObjects (x : C _⦋0⦌) :
    ∃ (K : SSet.{u}) (_ : Small.{w} (Σ n : ℕ, K _⦋n⦌)) (_ : K.IsCardinalFiltered κ)
      (p : K ⟶ C.compactObjects κ) (a : (coslice (p ≫ (C.compactObjects κ).ι)) _⦋0⦌),
      coslice.IsColimit _ a ∧ join.inr _ _ ≫ (coslice.objEquiv a).val = const x := by
  obtain ⟨S, -, hS, hg⟩ := IsCardinalAccessible.exists_generators (C := C) (κ := κ)
  obtain ⟨K, h₁, h₂, p, hp, c, hc, ⟨i⟩⟩ :=
    (generatesUnderCardinalFilteredColimits_iff _ _).1 hg x
  obtain ⟨a, ha, hx⟩ := hc.exists_π_app_eq i.symm
  obtain ⟨p, rfl⟩ : ∃ p' : K ⟶ C.compactObjects κ, p' ≫ (C.compactObjects κ).ι = p :=
    ⟨Subcomplex.lift p (by
      rw [compactObjects_eq]
      exact (range_le_fullEnhancedSubcategory_iff _ _).2 fun k ↦ hS _ (hp k)),
      Subcomplex.lift_ι _ _⟩
  refine ⟨K, h₁, h₂, p, a, ha, ?_⟩
  rw [← hx, coslice.π_app, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

/-- A functor from a `κ`-accessible quasicategory that preserves `κ`-filtered colimits is a left Kan
extension of its restriction to the `κ`-compact objects. -/
theorem isColimit_pointwiseCocone (G : C ⟶ D) [PreservesCardinalFilteredColimits G κ]
    (x : C _⦋0⦌) :
    coslice.IsColimit _ (leftComma.pointwiseCocone (C.compactObjects κ).ι x G) := by
  obtain ⟨K, _, _, p, a, ha, hx⟩ := exists_isColimit_compactObjects (κ := κ) x
  exact isColimit_pointwiseCocone_compactObjects ha hx
    (PreservesCardinalFilteredColimits.isColimit_map (κ := κ) (Category.id_comp _) ha)

/-- Every functor from the `κ`-compact objects of a `κ`-accessible quasicategory `C` to a
quasicategory with `κ`-filtered colimits has a left Kan extension to `C`. -/
theorem exists_isColimit_leftComma [HasCardinalFilteredColimits D κ]
    (F : (C.compactObjects κ : SSet) ⟶ D) (x : C _⦋0⦌) :
    ∃ c, coslice.IsColimit (leftComma.π (C.compactObjects κ).ι x ≫ F) c := by
  obtain ⟨K, _, _, p, a, ha, hx⟩ := exists_isColimit_compactObjects (κ := κ) x
  exact (coslice.exists_isColimit_iff_of_isFinal (isFinal_lift_compactObjects p ha hx)
    (p := leftComma.π _ x ≫ F) rfl).1
    (HasCardinalFilteredColimits.exists_isColimit (κ := κ) _)

/-- **Density of compact objects.** In a `κ`-accessible quasicategory `C`, every vertex `x` is the
colimit of the canonical diagram `C^κ ×_C C_{/x} ⟶ C`. -/
theorem isColimit_pointwiseCocone_id (x : C _⦋0⦌) :
    coslice.IsColimit _ (leftComma.pointwiseCocone (C.compactObjects κ).ι x (𝟙 C)) :=
  isColimit_pointwiseCocone (𝟙 C) x

/-- **Recognition of colimits of compact objects.** In a `κ`-accessible quasicategory, a cocone under
a diagram of `κ`-compact objects is a colimit cocone as soon as the functors corepresented by the
`κ`-compact objects take it to colimit cocones of spaces. The diagram need not be filtered. -/
theorem isColimit_of_isWeakHomotopyEquivalence (p : K ⟶ C.compactObjects κ)
    {a : (coslice (p ≫ (C.compactObjects κ).ι)) _⦋0⦌} (ha : ∀ y : C _⦋0⦌, IsCardinalCompact y κ →
      IsWeakHomotopyEquivalence
        (comma.map (b := y) (join.inl K Δ[0]) (coslice.objEquiv a).property)) :
    coslice.IsColimit _ a := by
  let x := (coslice.π _).app _ a
  have hx : join.inr _ _ ≫ (coslice.objEquiv a).val = const x := by
    change _ = const ((coslice.π _).app _ a)
    rw [coslice.π_app, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  refine ((coslice.isColimit_map_iff_of_isFinal
    (isFinal_lift_compactObjects_of_isWeakHomotopyEquivalence p ha hx)
    (p := leftComma.π _ x ≫ (C.compactObjects κ).ι ≫ 𝟙 C) (r := p ≫ (C.compactObjects κ).ι) (by
      rw [Category.comp_id, leftComma.lift_π_assoc, Category.comp_id]) _).2
      (isColimit_pointwiseCocone_id x)).of_val_eq ?_
  rw [coslice.objEquiv_map_app_coe, leftComma.objEquiv_pointwiseCocone_coe, Category.comp_id,
    Category.comp_id]
  exact leftComma.map_lift_coconeMap p (coslice.objEquiv a).val hx (coslice.objEquiv a).property

/-- A cocone `q : K ⋆ Δ[0] ⟶ C` of `κ`-compact objects in a `κ`-accessible quasicategory is a colimit
cocone as soon as the functors corepresented by the `κ`-compact objects take it to colimit cocones
of spaces. -/
theorem isColimitCocone_of_isWeakHomotopyEquivalence (q : join K Δ[0] ⟶ C)
    (hq : ∀ k : K _⦋0⦌, IsCardinalCompact ((join.inl _ _ ≫ q).app _ k) κ)
    (h : ∀ y : C _⦋0⦌, IsCardinalCompact y κ →
      IsWeakHomotopyEquivalence (comma.map (i := q) (b := y) (join.inl K Δ[0]) rfl)) :
    IsColimitCocone q := by
  obtain ⟨p, hp⟩ : ∃ p : K ⟶ C.compactObjects κ,
      p ≫ (C.compactObjects κ).ι = join.inl _ _ ≫ q :=
    ⟨Subcomplex.lift (join.inl _ _ ≫ q) (by
      rw [compactObjects_eq]
      exact (range_le_fullEnhancedSubcategory_iff _ _).2 hq), Subcomplex.lift_ι _ _⟩
  rw [isColimitCocone_iff_of_eq hp.symm]
  refine isColimit_of_isWeakHomotopyEquivalence p fun y hy ↦ ?_
  have := h y hy
  convert this using 2 <;> simp

/-- A functor from a `κ`-accessible quasicategory to a quasicategory with `κ`-filtered colimits
preserves `κ`-filtered colimits if and only if it is a left Kan extension of its restriction to the
`κ`-compact objects. -/
theorem preservesCardinalFilteredColimits_iff [HasCardinalFilteredColimits D κ] {G : C ⟶ D} :
    PreservesCardinalFilteredColimits G κ ↔ ∀ x,
      coslice.IsColimit _ (leftComma.pointwiseCocone (C.compactObjects κ).ι x G) := by
  refine ⟨fun _ ↦ isColimit_pointwiseCocone G, fun hG ↦ ⟨fun K _ _ p q h c hc ↦ ?_⟩⟩
  obtain rfl : p ≫ G = q := by rw [← h, Category.id_comp]
  have hi (n : ℕ) : HasLiftingProperty ∂Δ[n + 1].ι (C.compactObjects κ).ι := by
    rw [compactObjects_eq]
    exact hasLiftingProperty_fullEnhancedSubcategory_ι _ _ fun y ↦
      ⟨⟨y, by rw [boundary_obj_eq_univ 0 (n + 1)]; trivial⟩, rfl⟩
  refine coslice.isColimit_map_of_isLeftKanExtension _ hi hG (x := (coslice.π p).app _ c) ?_ ?_
    (HasCardinalFilteredColimits.exists_isColimit (κ := κ) _)
  · rw [coslice.π_app, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  · rintro y ⟨z, hz⟩
    have : IsCardinalCompact ((slice.π _).app _ y) κ := by
      rw [← hz]
      exact (mem_compactObjects_obj_zero_iff _).1 z.property
    exact isWeaklyContractible_comma_homEquiv_symm (κ := κ) hc _ y

end IsCardinalAccessible

end SSet
