/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject
import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.PullbackCoslice
import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.WeaklyContractible
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Slice
import TauCeti.AlgebraicTopology.Quasicategory.Limit.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.CommaComparison
import TauCeti.AlgebraicTopology.Quasicategory.Slice.IdVertex
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.WeaklyContractible
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Small colimits of compact objects

Let `C` be a quasicategory with `κ`-filtered colimits, for a regular cardinal `κ`. We show that
the vertex of a colimit cocone of a `κ`-small diagram of `κ`-compact objects of `C` is `κ`-compact
(`SSet.IsCardinalCompact.of_isColimit`, HTT Corollary 5.3.4.15). In particular initial objects are
`κ`-compact.

The proof uses the following description of compactness
(`SSet.isCardinalCompact_iff_isWeaklyContractible_comma`). Let `q : K ⋆ Δ[0] ⟶ C` be a colimit
cocone of a `κ`-filtered diagram, with vertex `c`. It lifts to a cocone in the slice `C_{/c}` whose
vertex is the identity of `c`; let `p' : K ⟶ C_{/c}` be the lift of the diagram. Then `Map_C(x, -)`
preserves this colimit exactly when `K ×_{C_{/c}} (C_{/c})_{x'/}` is weakly contractible for all
`x'` in `C_{/c}` over `x`: these are the homotopy fibres of the map from the colimit of
`Map_C(x, q k)` to `Map_C(x, c)`.

Now let `d : Y ⟶ C` be a `κ`-small diagram of `κ`-compact objects with a colimit cocone of vertex
`x`, and let `x'` lie over `x`. The cocone lifts to a colimit cocone in `C_{/c}` with vertex `x'`,
under a diagram `d'`, so `K ×_{C_{/c}} (C_{/c})_{x'/}` is equivalent to
`K ×_{C_{/c}} (C_{/c})_{d'/}`. This is `ℵ₀`-filtered by
`SSet.isCardinalFiltered_pullback_coslice`, since the simplicial sets
`K ×_{C_{/c}} (C_{/c})_{d' y/}` are weakly contractible, and hence `ℵ₀`-filtered.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 5.3.4.15.
-/

public section

open CategoryTheory Limits Simplicial HomotopicalAlgebra MorphismProperty

universe w u

namespace SSet

variable {C K Y : SSet.{u}} {κ : Cardinal.{w}}

/-- A cocone in a quasicategory `C` with vertex `c` lifts to a cocone in `C_{/c}` whose vertex is
terminal. -/
private lemma exists_lift_slice [Quasicategory C] (q : join K Δ[0] ⟶ C) {c : C _⦋0⦌}
    (hc : join.inr _ _ ≫ q = const c) :
    ∃ (q' : join K Δ[0] ⟶ slice (const c : Δ[0] ⟶ C)) (t : (slice (const c : Δ[0] ⟶ C)) _⦋0⦌),
      q' ≫ slice.π _ = q ∧ IsTerminalVertex t ∧ join.inr _ _ ≫ q' = const t := by
  have := (join.rightAnodyneExtensions_inr K).hasLiftingProperty
    (slice.π (const c : Δ[0] ⟶ C))
  have sq : CommSq (const (slice.idVertex c)) (join.inr K Δ[0]) (slice.π (const c : Δ[0] ⟶ C)) q :=
    ⟨by rw [hc, const_comp, slice.π_app_idVertex]⟩
  exact ⟨sq.lift, _, sq.fac_right, slice.isTerminalVertex_idVertex c, sq.fac_left⟩

/-- A vertex `x` of a quasicategory with `κ`-filtered colimits is `κ`-compact if and only if, for
every cocone `q : K ⋆ Δ[0] ⟶ C_{/c}` over a `κ`-filtered diagram with terminal vertex whose image in
`C` is a colimit cocone, the simplicial set `K ×_{C_{/c}} (C_{/c})_{x'/}` is weakly contractible for
all vertices `x'` of `C_{/c}` over `x`. -/
theorem isCardinalCompact_iff_isWeaklyContractible_comma [Quasicategory C]
    [C.HasCardinalFilteredColimits κ] {x : C _⦋0⦌} :
    IsCardinalCompact x κ ↔
      ∀ ⦃K : SSet.{u}⦄ [Small.{w} (Σ n : ℕ, K _⦋n⦌)] [K.IsCardinalFiltered κ] ⦃p : K ⟶ C⦄
        ⦃a : (coslice p) _⦋0⦌⦄ (_ : coslice.IsColimit p a) ⦃c : C _⦋0⦌⦄
        ⦃q : join K Δ[0] ⟶ slice (const c : Δ[0] ⟶ C)⦄
        (_ : q ≫ slice.π _ = (coslice.objEquiv a).val)
        ⦃t : (slice (const c : Δ[0] ⟶ C)) _⦋0⦌⦄ (_ : IsTerminalVertex t)
        (_ : join.inr _ _ ≫ q = const t) (x' : (slice (const c : Δ[0] ⟶ C)) _⦋0⦌),
          (slice.π _).app _ x' = x → IsWeaklyContractible (comma (join.inl _ _ ≫ q) x') := by
  refine ⟨fun _ K _ _ p a ha c q hq t ht hqt ↦ ?_, fun h ↦ ⟨‹_›, fun K _ _ p a ha ↦ ?_⟩⟩
  · exact (comma.isWeakHomotopyEquivalence_map_inl_iff ht q hqt (coslice.objEquiv a).property
      hq x).1 (IsCardinalCompact.isWeakHomotopyEquivalence_map κ ha)
  · obtain ⟨q, t, hq, ht, hqt⟩ := exists_lift_slice (coslice.objEquiv a).val
      (c := yonedaEquiv (join.inr _ _ ≫ (coslice.objEquiv a).val))
      ((Equiv.symm_apply_apply yonedaEquiv _).symm.trans (yonedaEquiv_symm_zero _))
    exact (comma.isWeakHomotopyEquivalence_map_inl_iff ht q hqt (coslice.objEquiv a).property
      hq x).2 (h ha hq ht hqt)

/-- Let `q : K ⋆ Δ[0] ⟶ C` be a cocone over a `κ`-filtered diagram in a quasicategory. If the
mapping spaces out of the values of a `κ`-small diagram `d` commute with the cocone `q`, so do the
mapping spaces out of the vertex of any colimit cocone of `d`. -/
theorem isWeakHomotopyEquivalence_comma_map_of_isColimit [Quasicategory C] [Fact κ.IsRegular]
    [Small.{w} (Σ n : ℕ, K _⦋n⦌)] [K.IsCardinalFiltered κ] {q : join K Δ[0] ⟶ C}
    {p : K ⟶ C} (hp : join.inl _ _ ≫ q = p) (hY : HasCardinalLT Y.N κ) {d : Y ⟶ C}
    (hd : ∀ y : Y _⦋0⦌, IsWeakHomotopyEquivalence
      (comma.map (i := q) (b := d.app _ y) (join.inl _ Δ[0]) hp))
    {b : (coslice d) _⦋0⦌} (hb : coslice.IsColimit d b) : IsWeakHomotopyEquivalence
      (comma.map (i := q) (b := (coslice.π d).app _ b) (join.inl _ Δ[0]) hp) := by
  obtain ⟨q', t, hq, ht, hqt⟩ := exists_lift_slice q (c := yonedaEquiv (join.inr _ _ ≫ q))
    ((Equiv.symm_apply_apply yonedaEquiv _).symm.trans (yonedaEquiv_symm_zero _))
  refine (comma.isWeakHomotopyEquivalence_map_inl_iff ht q' hqt hp hq _).2 fun x hx ↦ ?_
  -- Lift the colimit cocone to `C_{/c}`, with vertex `x`.
  obtain ⟨d', b', rfl, hb', rfl⟩ := slice.exists_isColimit_of_π_app_eq hb x hx
  rw [coslice.IsColimit.isWeaklyContractible_comma_iff hb']
  have hκ : Cardinal.aleph0 ≤ κ := (Fact.out : κ.IsRegular).aleph0_le
  have : Fact Cardinal.aleph0.{w}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  have := IsCardinalFiltered.of_le K hκ
  have := isCardinalFiltered_pullback_coslice hκ (𝟙 K) (join.inl K Δ[0] ≫ q') hY d' fun y ↦ by
    have := (comma.isWeakHomotopyEquivalence_map_inl_iff ht q' hqt hp hq _).1 (hd y)
      (d'.app _ y) rfl
    exact LeftFibration.isCardinalFiltered_aleph0 (comma.π _ _)
  exact IsCardinalFiltered.isWeaklyContractible (κ := Cardinal.aleph0.{w}) le_rfl

/-- **`κ`-small colimits of `κ`-compact objects are `κ`-compact.** Let `C` be a quasicategory with
`κ`-filtered colimits, for a regular cardinal `κ`, and let `d : Y ⟶ C` be a `κ`-small diagram whose
values on vertices are `κ`-compact. Then the vertex of any colimit cocone of `d` is `κ`-compact. -/
theorem IsCardinalCompact.of_isColimit [Quasicategory C] [Fact κ.IsRegular]
    [C.HasCardinalFilteredColimits κ] (hY : HasCardinalLT Y.N κ) {d : Y ⟶ C}
    (hd : ∀ y : Y _⦋0⦌, IsCardinalCompact (d.app _ y) κ) {b : (coslice d) _⦋0⦌}
    (hb : coslice.IsColimit d b) : IsCardinalCompact ((coslice.π d).app _ b) κ := by
  exact ⟨‹_›, fun K _ _ p a ha ↦ isWeakHomotopyEquivalence_comma_map_of_isColimit _ hY
    (fun y ↦ have := hd y; IsCardinalCompact.isWeakHomotopyEquivalence_map κ ha) hb⟩

end SSet
