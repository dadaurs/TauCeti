/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Comma
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.PullbackCoslice
import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.WeaklyContractible
import TauCeti.AlgebraicTopology.Quasicategory.Comma
import TauCeti.AlgebraicTopology.Quasicategory.Comma.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.Final.RightAnodyne
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
import TauCeti.AlgebraicTopology.Quasicategory.Slice.IdVertex
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.WeaklyContractible
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Testing terminal vertices on a family generating under colimits

Let `z` be a vertex of a quasicategory `E`. For a vertex `y`, the simplicial set
`Δ[0] ×_E E_{y/}` over the vertex `z` is a model of the mapping space `Hom_E(y, z)`. If `y` is the
colimit of a diagram `d : Y ⟶ E` and `Hom_E(d k, z)` is weakly contractible for all vertices `k` of
`Y`, then `Hom_E(y, z)` is weakly contractible
(`SSet.coslice.IsColimit.isWeaklyContractible_comma_const`). Hence `z` is terminal if every vertex
of `E` is a colimit of vertices `y` with `Hom_E(y, z)` weakly contractible
(`SSet.isTerminalVertex_of_isColimit`).

The mapping space from a colimit is the space of cocones with vertex `z`, a limit of the mapping
spaces from the vertices of the diagram. A limit of weakly contractible spaces is weakly
contractible: this is the fact that filtered simplicial sets are closed under limits
(`SSet.isCardinalFiltered_pullback_coslice`), applied to a point.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.2.12.4 and §4.2.4.
-/

public section

open CategoryTheory Limits Simplicial MorphismProperty

universe u

namespace SSet

variable {E K Y : SSet.{u}}

/-- Trivial fibrations over `D` induce weak homotopy equivalences on base changes. -/
private lemma isWeaklyContractible_pullback_iff_of_rlp {A B D : SSet.{u}} {t : A ⟶ B}
    (ht : (monomorphisms SSet.{u}).rlp t) {α : A ⟶ D} {β : B ⟶ D} (h : t ≫ β = α) (q : K ⟶ D) :
    IsWeaklyContractible (pullback q α) ↔ IsWeaklyContractible (pullback q β) := by
  subst h
  have sq := IsPullback.of_right' (IsPullback.of_hasPullback q (t ≫ β))
    (IsPullback.of_hasPullback q β)
  exact @isWeaklyContractible_iff_of_isWeakHomotopyEquivalence _ _ _
    (isWeakHomotopyEquivalence_of_rlp_monomorphisms
      ((monomorphisms SSet.{u}).rlp.of_isPullback sq.flip ht))

/-- For a colimit cocone `c` of a diagram `d : Y ⟶ D` in a quasicategory and a map `q : K ⟶ D`,
the simplicial sets `K ×_D D_{x/}`, where `x` is the vertex of `c`, and `K ×_D D_{d/}` are
simultaneously weakly contractible. -/
theorem coslice.IsColimit.isWeaklyContractible_comma_iff {D : SSet.{u}} [Quasicategory D]
    {d : Y ⟶ D} {c : (coslice d) _⦋0⦌} (hc : coslice.IsColimit d c) (q : K ⟶ D) :
    IsWeaklyContractible (comma q ((coslice.π d).app _ c)) ↔
      IsWeaklyContractible (pullback q (coslice.π d)) := by
  let v := (coslice.objEquiv c).val
  have hx : join.inr Y Δ[0] ≫ v = const ((coslice.π d).app _ c) := by
    rw [coslice.π_app, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  -- Restriction of cocones under `v` to `d` and to the cone point are trivial fibrations.
  have h₁ := (coslice.isColimit_iff_rlp_map_inl c).1 hc
  have h₂ := coslice.rlp_map_of_rightAnodyneExtensions v (join.rightAnodyneExtensions_inr Y)
  have e₁ := isWeaklyContractible_pullback_iff_of_rlp h₁
    ((coslice.map_π _ _ _).trans (Category.comp_id _)) q
  have e₂ := isWeaklyContractible_pullback_iff_of_rlp h₂
    ((coslice.map_π _ _ _).trans (Category.comp_id _)) q
  rw [← e₁, e₂]
  generalize join.inr Y Δ[0] ≫ v = z at hx
  subst hx
  exact ⟨fun _ ↦ .of_iso (comma.isPullback _ _).isoPullback,
    fun _ ↦ .of_iso (comma.isPullback _ _).isoPullback.symm⟩

/-- Let `y` be the colimit of a diagram `d` in a quasicategory. If the mapping spaces from the
vertices of the diagram to `z` are weakly contractible, then so is the mapping space from `y` to
`z`. -/
theorem coslice.IsColimit.isWeaklyContractible_comma_const [Quasicategory E] {d : Y ⟶ E}
    {b : (coslice d) _⦋0⦌} (hb : coslice.IsColimit d b) (z : E _⦋0⦌)
    (h : ∀ k : Y _⦋0⦌, IsWeaklyContractible (comma (const z : Δ[0] ⟶ E) (d.app _ k))) :
    IsWeaklyContractible (comma (const z : Δ[0] ⟶ E) ((coslice.π d).app _ b)) := by
  rw [hb.isWeaklyContractible_comma_iff]
  let κ : Cardinal.{u} := Order.succ (Cardinal.mk Y.N ⊔ Cardinal.aleph0)
  have hκ : Cardinal.aleph0 ≤ κ := le_sup_right.trans (Order.le_succ _)
  have : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ le_sup_right⟩
  have : Fact Cardinal.aleph0.{u}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  have hY : HasCardinalLT Y.N κ :=
    (hasCardinalLT_iff_cardinal_mk_lt _ _).2 (Order.lt_succ_of_le le_sup_left)
  have := isCardinalFiltered_pullback_coslice hκ (𝟙 Δ[0]) (const z : Δ[0] ⟶ E) hY d fun k ↦ by
    have := h k
    exact LeftFibration.isCardinalFiltered_aleph0 (comma.π _ _)
  exact IsCardinalFiltered.isWeaklyContractible (κ := Cardinal.aleph0.{u}) le_rfl

/-- The two models `Δ[0] ×_E E_{y/}`, over `z`, and `E_{/z} ×_E Δ[0]`, over `y`, of the mapping
space from `y` to `z` are simultaneously weakly contractible. -/
theorem isWeaklyContractible_comma_const_iff [Quasicategory E] (y z : E _⦋0⦌) :
    IsWeaklyContractible (comma (const z : Δ[0] ⟶ E) y) ↔
      IsWeaklyContractible (fiber (slice.π (const z : Δ[0] ⟶ E)) y : SSet) := by
  have h := (slice.isTerminalVertex_idVertex z).rightAnodyneExtensions_const
  have hz : (const (slice.idVertex z) : Δ[0] ⟶ _) ≫ slice.π (const z : Δ[0] ⟶ E) = const z := by
    rw [const_comp, slice.π_app_idVertex]
  have := (rightAnodyneExtensions_le_anodyneExtensions _
    (comma.rightAnodyneExtensions_map (i := slice.π (const z : Δ[0] ⟶ E)) y h
      hz)).isWeakHomotopyEquivalence
  have := comma.isWeakHomotopyEquivalence_ofFiber (slice.π (const z : Δ[0] ⟶ E)) y
  rw [isWeaklyContractible_iff_of_isWeakHomotopyEquivalence (comma.map (b := y) _ hz),
    ← isWeaklyContractible_iff_of_isWeakHomotopyEquivalence (comma.ofFiber _ y)]

/-- A vertex `z` of a quasicategory is terminal if every vertex is the colimit of a diagram of
vertices `y` such that the mapping space from `y` to `z` is weakly contractible. -/
theorem isTerminalVertex_of_isColimit [Quasicategory E] {z : E _⦋0⦌}
    (h : ∀ y : E _⦋0⦌, ∃ (Y : SSet.{u}) (d : Y ⟶ E) (b : (coslice d) _⦋0⦌),
      coslice.IsColimit d b ∧ (coslice.π d).app _ b = y ∧
        ∀ k, IsWeaklyContractible (fiber (slice.π (const z : Δ[0] ⟶ E)) (d.app _ k) : SSet)) :
    E.IsTerminalVertex z := by
  rw [isTerminalVertex_iff_rlp_monomorphisms_π,
    RightFibration.rlp_monomorphisms_iff_isWeaklyContractible_fiber]
  rw [yonedaEquiv_symm_zero]
  intro y
  obtain ⟨Y, d, b, hb, rfl, hd⟩ := h y
  exact (isWeaklyContractible_comma_const_iff _ _).1
    (hb.isWeaklyContractible_comma_const z fun k ↦
      (isWeaklyContractible_comma_const_iff _ _).2 (hd k))

end SSet
