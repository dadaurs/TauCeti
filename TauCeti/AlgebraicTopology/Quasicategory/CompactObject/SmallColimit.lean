/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject
import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.PullbackCoslice
import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.WeaklyContractible
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Slice
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.CommaComparison
import TauCeti.AlgebraicTopology.Quasicategory.Slice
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

/-- The slice of a quasicategory over `x` has a terminal vertex over `x`, given by the identity
of `x`. -/
private lemma exists_isTerminalVertex_π_app_eq [Quasicategory C] (x : C _⦋0⦌) :
    ∃ t : (slice (const x : Δ[0] ⟶ C)) _⦋0⦌, IsTerminalVertex t ∧ (slice.π _).app _ t = x := by
  let t : (slice (const x : Δ[0] ⟶ C)) _⦋0⦌ := slice.objEquiv.symm ⟨const x, comp_const ..⟩
  have ht : (slice.objEquiv t).val = const x := by rw [Equiv.apply_symm_apply]
  refine ⟨t, ?_, ?_⟩
  · rw [← slice.isLimit_iff, slice.isLimit_iff_isEquivalence_edge _ (stdSimplex.obj₀Equiv.symm 0)]
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id x)
    rw [slice.edge_edge, ht, comp_const, comp_const, Edge.id_edge, σ_zero_eq_yonedaEquiv_const]
  · rw [slice.π_app, ht, comp_const, yonedaEquiv_const]

/-- A cocone in a quasicategory `C` with vertex `c` lifts to a cocone in `C_{/c}` whose vertex is
terminal. -/
private lemma exists_lift_slice [Quasicategory C] (q : join K Δ[0] ⟶ C) {c : C _⦋0⦌}
    (hc : join.inr _ _ ≫ q = const c) :
    ∃ (q' : join K Δ[0] ⟶ slice (const c : Δ[0] ⟶ C)) (t : (slice (const c : Δ[0] ⟶ C)) _⦋0⦌),
      q' ≫ slice.π _ = q ∧ IsTerminalVertex t ∧ join.inr _ _ ≫ q' = const t := by
  obtain ⟨t, ht, ht'⟩ := exists_isTerminalVertex_π_app_eq c
  have := (join.rightAnodyneExtensions_inr K).hasLiftingProperty
    (slice.π (const c : Δ[0] ⟶ C))
  have sq : CommSq (const t) (join.inr K Δ[0]) (slice.π (const c : Δ[0] ⟶ C)) q :=
    ⟨by rw [hc, const_comp, ht']⟩
  exact ⟨sq.lift, t, sq.fac_right, ht, sq.fac_left⟩

/-- A vertex `x` of a quasicategory with `κ`-filtered colimits is `κ`-compact if and only if, for
every cocone `q : K ⋆ Δ[0] ⟶ C_{/c}` over a `κ`-filtered diagram with terminal vertex whose image in
`C` is a colimit cocone, the simplicial set `K ×_{C_{/c}} (C_{/c})_{x'/}` is weakly contractible for
all vertices `x'` of `C_{/c}` over `x`. -/
theorem isCardinalCompact_iff_isWeaklyContractible_comma [Quasicategory C]
    [C.HasCardinalFilteredColimits κ] {x : C _⦋0⦌} :
    IsCardinalCompact x κ ↔
      ∀ ⦃K : SSet.{u}⦄ [Small.{w} (Σ n : ℕ, K _⦋n⦌)] [K.IsCardinalFiltered κ] ⦃p : K ⟶ C⦄
        ⦃a : (coslice p) _⦋0⦌⦄ (_ : coslice.IsColimit p a) ⦃c : C _⦋0⦌⦄
        ⦃q : join K Δ[0] ⟶ slice (const c : Δ[0] ⟶ C)⦄ (_ : q ≫ slice.π _ = (coslice.objEquiv a).val)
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
private lemma isWeaklyContractible_comma_iff_of_isColimit {D : SSet.{u}} [Quasicategory D]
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

/-- **`κ`-small colimits of `κ`-compact objects are `κ`-compact.** Let `C` be a quasicategory with
`κ`-filtered colimits, for a regular cardinal `κ`, and let `d : Y ⟶ C` be a `κ`-small diagram whose
values on vertices are `κ`-compact. Then the vertex of any colimit cocone of `d` is `κ`-compact. -/
theorem IsCardinalCompact.of_isColimit [Quasicategory C] [Fact κ.IsRegular]
    [C.HasCardinalFilteredColimits κ] (hY : HasCardinalLT Y.N κ) {d : Y ⟶ C}
    (hd : ∀ y : Y _⦋0⦌, IsCardinalCompact (d.app _ y) κ) {b : (coslice d) _⦋0⦌}
    (hb : coslice.IsColimit d b) : IsCardinalCompact ((coslice.π d).app _ b) κ := by
  refine isCardinalCompact_iff_isWeaklyContractible_comma.2
    fun K _ _ p a ha c q hq t ht hqt x hx ↦ ?_
  -- Lift the colimit cocone to `C_{/c}`, with vertex `x`.
  obtain ⟨d', b', rfl, hb', rfl⟩ := slice.exists_isColimit_of_π_app_eq hb x hx
  rw [isWeaklyContractible_comma_iff_of_isColimit hb']
  have hκ : Cardinal.aleph0 ≤ κ := (Fact.out : κ.IsRegular).aleph0_le
  have : Fact Cardinal.aleph0.{w}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  have := IsCardinalFiltered.of_le K hκ
  have := isCardinalFiltered_pullback_coslice hκ (𝟙 K) (join.inl K Δ[0] ≫ q) hY d' fun y ↦ by
    have := isCardinalCompact_iff_isWeaklyContractible_comma.1 (hd y) ha hq ht hqt (d'.app _ y) rfl
    exact LeftFibration.isCardinalFiltered_aleph0 (comma.π _ _)
  exact IsCardinalFiltered.isWeaklyContractible (κ := Cardinal.aleph0.{w}) le_rfl

end SSet
