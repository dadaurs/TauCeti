/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Final
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Comma
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Apex
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.CommaComparison
import TauCeti.AlgebraicTopology.Quasicategory.Slice.IdVertex
import TauCeti.AlgebraicTopology.SimplicialSet.Join.ConeCollapse

/-!
# Density of compact objects

Let `C` be a quasicategory with `κ`-filtered colimits and let `x` be a vertex of `C` that is a
colimit of a `κ`-filtered diagram `p : K ⟶ C` of `κ`-compact objects. The colimit cocone defines a
map from `K` to the full subcategory `C^κ_{/x}` of the slice `C_{/x}` on the objects `y ⟶ x` with
`y` a `κ`-compact object. We show that this map is final
(`SSet.isWeaklyContractible_comma_homEquiv_symm`). It follows that `x` is the colimit of the canonical diagram `C^κ_{/x} ⟶ C`
(`SSet.isColimit_compactOverCocone`).

If `C` is `κ`-accessible, this applies to all vertices `x`
(`SSet.IsCardinalAccessible.isColimit_compactOverCocone`): the `κ`-compact objects are dense in
`C`, that is, the identity of `C` is a left Kan extension of the inclusion `C^κ ⟶ C` along itself.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 5.1.5.3, Proposition 5.3.5.11 and Theorem 4.1.3.1.
-/

public section

open CategoryTheory Limits Simplicial MorphismProperty

universe w u

namespace SSet

variable {C K : SSet.{u}} {κ : Cardinal.{w}}

/-- The full subcategory `C^κ_{/x}` of the slice `C_{/x}` on the edges `y ⟶ x` whose source is
`κ`-compact. -/
abbrev compactOver (x : C _⦋0⦌) (κ : Cardinal.{w}) :
    (slice (const x : Δ[0] ⟶ C)).Subcomplex :=
  (slice (const x : Δ[0] ⟶ C)).fullEnhancedSubcategory
    fun y ↦ IsCardinalCompact ((slice.π _).app _ y) κ

/-- The canonical cocone of vertex `x` under the diagram `C^κ_{/x} ⟶ C`. -/
noncomputable def compactOverCocone (x : C _⦋0⦌) (κ : Cardinal.{w}) :
    (coslice ((compactOver x κ).ι ≫ slice.π _)) _⦋0⦌ :=
  coslice.objEquiv.symm ⟨(slice.homEquiv (compactOver x κ).ι).val, (slice.comp_π _).symm⟩

/-- The canonical cocone is given by the inclusion of `C^κ_{/x}` into the slice. -/
lemma objEquiv_compactOverCocone_coe (x : C _⦋0⦌) (κ : Cardinal.{w}) :
    (coslice.objEquiv (compactOverCocone x κ)).val =
      (slice.homEquiv (compactOver x κ).ι).val := by
  rw [compactOverCocone, Equiv.apply_symm_apply]

variable [Quasicategory C]

/-- Let `r : K ⋆ Δ[0] ⟶ C` be a colimit cocone of a `κ`-filtered diagram, with vertex `x`, and
`q : K ⟶ C_{/x}` the corresponding map. For every vertex `y` of `C_{/x}` whose image in `C` is
`κ`-compact, the simplicial set `K ×_{C_{/x}} (C_{/x})_{y/}` is weakly contractible. -/
theorem isWeaklyContractible_comma_homEquiv_symm [Small.{w} (Σ n : ℕ, K _⦋n⦌)]
    [K.IsCardinalFiltered κ] {p : K ⟶ C} {a : (coslice p) _⦋0⦌} (ha : coslice.IsColimit p a)
    {x : C _⦋0⦌} (hx : join.inr _ _ ≫ (coslice.objEquiv a).val = const x)
    (y : (slice (const x : Δ[0] ⟶ C)) _⦋0⦌) [IsCardinalCompact ((slice.π _).app _ y) κ] :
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
    (coslice.objEquiv a).property hπ ((slice.π _).app _ y)).1
      (IsCardinalCompact.isWeakHomotopyEquivalence_map (x := (slice.π _).app _ y) κ ha) y rfl

/-- A vertex `x` of a quasicategory that is the vertex of a colimit cocone of a `κ`-filtered diagram
of `κ`-compact objects is the colimit of the canonical diagram `C^κ_{/x} ⟶ C`. -/
theorem isColimit_compactOverCocone [Small.{w} (Σ n : ℕ, K _⦋n⦌)] [K.IsCardinalFiltered κ]
    {p : K ⟶ C} (hp : ∀ k : K _⦋0⦌, IsCardinalCompact (p.app _ k) κ) {a : (coslice p) _⦋0⦌}
    (ha : coslice.IsColimit p a) {x : C _⦋0⦌} (hx : (coslice.π p).app _ a = x) :
    coslice.IsColimit _ (compactOverCocone x κ) := by
  let v := (coslice.objEquiv a).val
  have hx' : join.inr _ _ ≫ v = const x := by
    rw [← hx, coslice.π_app, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  let q : K ⟶ slice (const x : Δ[0] ⟶ C) := slice.homEquiv.symm ⟨v, hx'⟩
  have hq : q ≫ slice.π _ = p := by
    rw [slice.comp_π, Equiv.apply_symm_apply]
    exact (coslice.objEquiv a).property
  have hq' (k : K _⦋0⦌) : (slice.π _).app _ (q.app _ k) = p.app _ k := by
    rw [← hq, NatTrans.comp_app, ConcreteCategory.comp_apply]
  let f : K ⟶ compactOver x κ := Subcomplex.lift q
    ((range_le_fullEnhancedSubcategory_iff _ _).2 fun k ↦ by rw [hq' k]; exact hp k)
  have hf : f ≫ (compactOver x κ).ι = q := Subcomplex.lift_ι _ _
  have hfin : IsFinal f := (isFinal_iff_of_fullEnhancedSubcategory _ f).2 fun y hy ↦ by
    rw [hf]
    exact isWeaklyContractible_comma_homEquiv_symm (κ := κ) ha hx' y
  have h : f ≫ ((compactOver x κ).ι ≫ slice.π _) ≫ 𝟙 C = p := by
    rw [Category.comp_id, reassoc_of% hf, hq]
  refine (coslice.isColimit_map_iff_of_isFinal hfin h _).1 ?_
  convert ha using 1
  apply coslice.objEquiv.injective
  apply Subtype.ext
  rw [coslice.objEquiv_map_app_coe, objEquiv_compactOverCocone_coe, Category.comp_id,
    ← slice.homEquiv_comp_coe, hf, Equiv.apply_symm_apply]

/-- **Density of compact objects.** In a `κ`-accessible quasicategory `C`, every vertex `x` is the
colimit of the canonical diagram `C^κ_{/x} ⟶ C`. -/
theorem IsCardinalAccessible.isColimit_compactOverCocone [IsCardinalAccessible C κ] (x : C _⦋0⦌) :
    coslice.IsColimit _ (compactOverCocone x κ) := by
  obtain ⟨S, -, hS, hg⟩ := IsCardinalAccessible.exists_generators (C := C) (κ := κ)
  obtain ⟨K, _, _, p, hp, c, hc, ⟨i⟩⟩ :=
    (generatesUnderCardinalFilteredColimits_iff _ _).1 hg x
  obtain ⟨c', hc', hx⟩ := hc.exists_π_app_eq i.symm
  exact SSet.isColimit_compactOverCocone (fun k ↦ hS _ (hp k)) hc' hx

end SSet
