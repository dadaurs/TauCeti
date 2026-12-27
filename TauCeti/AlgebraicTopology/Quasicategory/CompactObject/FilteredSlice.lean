/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Comma
public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Precomposition
public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.HomotopyPresheaf
import TauCeti.AlgebraicTopology.Quasicategory.Comma.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.CommaMap
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.TransportEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.VertexContraction

/-!
# The slice over a filtered colimit, seen from compact objects

Let `C` be a quasicategory and `t` the colimit of a `κ`-filtered diagram `f : K ⟶ C`. For a
`κ`-compact vertex `x`, mapping out of `x` commutes with this colimit. In terms of fibrations, a
lift `K ⟶ C_{/t}` of the diagram induces a weak homotopy equivalence
`K ×_C C_{x/} ⟶ C_{/t} ×_C C_{x/}`, whose target is a model of `Hom_C(x, t)`.

Suppose that `f` is the composite of a right fibration `p : K ⟶ D` and a functor `j : D ⟶ C` which
is fully faithful, for instance the inclusion of the `κ`-compact objects. Then the source is a model
of the fibre of `p`, so that `p` is the restriction of `C_{/t} ⟶ C` to the vertices with `κ`-compact
image. In particular, `t` is local for an edge between such vertices exactly when transport in `p`
along this edge is a weak homotopy equivalence.

## Main results

* `SSet.coslice.IsColimit.exists_lift_sliceModel`: the lift of a filtered diagram to the slice over
  its colimit.
* `SSet.coslice.IsColimit.exists_commSq_sliceModel`: the comparison of the fibres of a filtered
  right fibration with those of the slice over its colimit.
* `SSet.coslice.IsColimit.isWeakHomotopyEquivalence_precomp_iff_transport`: the criterion for
  locality of a filtered colimit.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.3.5.10 and §5.5.4.
-/

public section

open CategoryTheory Limits MorphismProperty Simplicial

universe w u

namespace SSet

variable {K D C : SSet.{u}} [C.Quasicategory] (κ : Cardinal.{w})

/-- **The slice over a filtered colimit.** Let `c` be a colimit cocone of a `κ`-filtered diagram
`f : K ⟶ C` in a quasicategory, with vertex `t`. The diagram lifts to a map `m : K ⟶ C_{/t}` over
`C` such that `K ×_C C_{x/} ⟶ C_{/t} ×_C C_{x/}` is a weak homotopy equivalence for every
`κ`-compact vertex `x`. -/
theorem coslice.IsColimit.exists_lift_sliceModel [Small.{w} (Σ n : ℕ, K _⦋n⦌)]
    [K.IsCardinalFiltered κ] {f : K ⟶ C} {c : (coslice f) _⦋0⦌} (hc : coslice.IsColimit f c) :
    ∃ (m : K ⟶ (sliceModel C ((coslice.π f).app _ c) : SSet.{u}))
      (hm : m ≫ sliceModelπ C ((coslice.π f).app _ c) = f),
      ∀ (x : C _⦋0⦌) [IsCardinalCompact x κ],
        IsWeakHomotopyEquivalence (comma.map (b := x) m hm) := by
  set t := (coslice.π f).app _ c
  let q : join K Δ[0] ⟶ C := (coslice.objEquiv c).val
  let v : (join K Δ[0]) _⦋0⦌ := yonedaEquiv (join.inr K Δ[0])
  have hv : rightAnodyneExtensions (const v : Δ[0] ⟶ join K Δ[0]) := by
    rw [← eq_const_yonedaEquiv]
    exact join.rightAnodyneExtensions_inr K
  have hqv : q.app _ v = t := coslice.objEquiv_coe_app_inr c
  have sq : CommSq (const (sliceModelVertex t)) (const v : Δ[0] ⟶ join K Δ[0])
      (sliceModelπ C t) q := ⟨by rw [const_comp, const_comp, sliceModelπ_app_sliceModelVertex, hqv]⟩
  have := hv.hasLiftingProperty (sliceModelπ C t)
  have hk : sq.lift.app _ v = sliceModelVertex t := by
    have h := congrArg yonedaEquiv sq.fac_left
    rwa [const_comp, yonedaEquiv_const, yonedaEquiv_const] at h
  refine ⟨join.inl K Δ[0] ≫ sq.lift,
    by rw [Category.assoc, sq.fac_right, (coslice.objEquiv c).property], fun x _ ↦ ?_⟩
  rw [← comma.map_comp sq.lift sq.fac_right (join.inl K Δ[0]) (coslice.objEquiv c).property]
  have h₁ := IsCardinalCompact.isWeakHomotopyEquivalence_map (x := x) κ hc
  have h₂ : leftMappingSpace.toComma q x hqv ≫ comma.map sq.lift sq.fac_right =
      leftMappingSpace.toComma (sliceModelπ C t) x (sliceModelπ_app_sliceModelVertex t) := by
    apply (comma.isPullback _ _).hom_ext
    · simp [hk]
    · simp [leftMappingSpace.toComma_toCoslice]
  have h₃ : IsWeakHomotopyEquivalence (leftMappingSpace.toComma q x hqv) :=
    coslice.isWeakHomotopyEquivalence_toComma c x
  have h₄ : IsWeakHomotopyEquivalence
      (leftMappingSpace.toComma (sliceModelπ C t) x (sliceModelπ_app_sliceModelVertex t)) :=
    (rightAnodyneExtensions_le_anodyneExtensions _
      (leftMappingSpace.rightAnodyneExtensions_toComma _ _ _ (isTerminalVertex_sliceModelVertex
        t).rightAnodyneExtensions_const)).isWeakHomotopyEquivalence
  have : IsWeakHomotopyEquivalence (leftMappingSpace.toComma q x hqv ≫
      comma.map sq.lift sq.fac_right) := h₂ ▸ h₄
  have := IsWeakHomotopyEquivalence.of_precomp (leftMappingSpace.toComma q x hqv)
    (comma.map (b := x) sq.lift sq.fac_right)
  exact IsWeakHomotopyEquivalence.comp _ _

/-- **Compact objects do not see the difference between a filtered right fibration and the slice
over its colimit.** Let `j : D ⟶ C` be a functor of quasicategories, `p : K ⟶ D` a right fibration
with `K` `κ`-filtered, and `c` a colimit cocone of `p ≫ j` with vertex `t`. There is a map
`K ⟶ C_{/t}` over `j` which induces weak homotopy equivalences on the fibres over every vertex `a`
of `D` with `j a` `κ`-compact at which `j` is fully faithful. -/
theorem coslice.IsColimit.exists_commSq_sliceModel [D.Quasicategory] [Small.{w} (Σ n : ℕ, K _⦋n⦌)]
    [K.IsCardinalFiltered κ] {p : K ⟶ D} [RightFibration p] {j : D ⟶ C}
    {c : (coslice (p ≫ j)) _⦋0⦌} (hc : coslice.IsColimit (p ≫ j) c) :
    ∃ (m : K ⟶ (sliceModel C ((coslice.π (p ≫ j)).app _ c) : SSet.{u}))
      (sq : CommSq m p (sliceModelπ C ((coslice.π (p ≫ j)).app _ c)) j),
      ∀ (a : D _⦋0⦌) [IsCardinalCompact (j.app _ a) κ],
        (∀ b, IsWeakHomotopyEquivalence (rightMappingSpace.map a b j)) →
        IsWeakHomotopyEquivalence (fiber.mapOfCommSq sq a) := by
  obtain ⟨m, hm, h⟩ := hc.exists_lift_sliceModel κ
  refine ⟨m, ⟨hm⟩, fun a _ ha ↦ ?_⟩
  have h₁ := h (j.app _ a)
  have h₂ := comma.isWeakHomotopyEquivalence_postcomp p j a fun k ↦ ha _
  have h₃ := comma.isWeakHomotopyEquivalence_ofFiber p a
  have h₄ := comma.isWeakHomotopyEquivalence_ofFiber
    (sliceModelπ C ((coslice.π (p ≫ j)).app _ c)) (j.app _ a)
  have h₅ : fiber.mapOfCommSq ⟨hm⟩ a ≫ comma.ofFiber _ (j.app _ a) =
      comma.ofFiber p a ≫ comma.postcomp p j a ≫ comma.map m hm := by
    apply (comma.isPullback _ _).hom_ext
    · simp
    · simp [coslice.map_app_idVertex]
  have : IsWeakHomotopyEquivalence (fiber.mapOfCommSq ⟨hm⟩ a ≫ comma.ofFiber _ (j.app _ a)) := by
    rw [h₅]; infer_instance
  exact .of_postcomp _ (comma.ofFiber _ (j.app _ a))

/-- **Locality of filtered colimits is detected before taking the colimit.** Let `j : D ⟶ C` be a
fully faithful functor of quasicategories, `p : K ⟶ D` a right fibration with `K` `κ`-filtered, and
`t` a colimit of `p ≫ j`. For an edge `e` of `D` whose image has `κ`-compact endpoints,
precomposition `Hom_C(j b, t) ⟶ Hom_C(j a, t)` with the image of `e` is a weak homotopy equivalence
exactly when transport along `e` is one from the fibre of `p` over `b` to the fibre over `a`. -/
theorem coslice.IsColimit.isWeakHomotopyEquivalence_precomp_iff_transport [D.Quasicategory]
    [Small.{w} (Σ n : ℕ, K _⦋n⦌)] [K.IsCardinalFiltered κ] {p : K ⟶ D} [RightFibration p]
    {j : D ⟶ C} (hj : ∀ a b, IsWeakHomotopyEquivalence (rightMappingSpace.map a b j))
    {c : (coslice (p ≫ j)) _⦋0⦌} (hc : coslice.IsColimit (p ≫ j) c) {a b : D _⦋0⦌} (e : D.Edge a b)
    [IsCardinalCompact (j.app _ a) κ] [IsCardinalCompact (j.app _ b) κ] :
    IsWeakHomotopyEquivalence
        (rightMappingSpace.precomp ((coslice.π (p ≫ j)).app _ c) (e.map j)) ↔
      IsWeakHomotopyEquivalence (RightFibration.transport p e) := by
  obtain ⟨m, sq, h⟩ := hc.exists_commSq_sliceModel κ
  rw [RightFibration.isWeakHomotopyEquivalence_transport_iff_of_commSq e sq (h a (hj a))
    (h b (hj b))]
  exact rightMappingSpace.isWeakHomotopyEquivalence_precomp_iff_transport _ _

end SSet
