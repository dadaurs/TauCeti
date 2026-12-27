/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.SmallModel
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.RightFibration
import TauCeti.AlgebraicTopology.Quasicategory.Conservative
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Conservative
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Slice
import TauCeti.AlgebraicTopology.Quasicategory.Limit.TrivialFibration
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.LeftFibration
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
import TauCeti.AlgebraicTopology.Quasicategory.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.WeaklyTerminal

/-!
# Representable right fibrations over a presentable quasicategory

Let `p : E ⟶ C` be a right fibration with small fibres over a presentable quasicategory. It is
representable, which means that `E` has a terminal vertex, if and only if `E` has small colimits and
`p` preserves them (`SSet.exists_isTerminalVertex_iff_of_rightFibration`).

The right fibration `p` classifies a presheaf on `C`, and the condition on colimits says that this
presheaf takes colimits in `C` to limits of spaces. It is stated here without straightening.

If `E` has a terminal vertex `e`, then `E` is connected to the slice `C_{/p(e)}` by trivial
fibrations over `C`, and the projection from a slice creates colimits. Conversely, every vertex of
`C` is a small colimit of vertices in a small set `S`, so every vertex of `E` is a small colimit of
vertices lying over `S`. These form an essentially small full subcategory, because the fibres of `p`
are small. So `E` has a terminal vertex.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.5.2.2.
-/

public section

universe w u

open CategoryTheory MorphismProperty Simplicial Opposite TauCeti

namespace SSet

section RightFibration

variable {E C : SSet.{max w u}} (p : E ⟶ C) [RightFibration p]

variable [E.Quasicategory] [C.Quasicategory] [HasColimitsOfSize.{w, u} E]
  [PreservesColimitsOfSize.{w, u} p] {L : SSet.{max w u}} [Small.{w} (Σ n : ℕ, L _⦋n⦌)]

/-- A right fibration whose total space has small colimits preserved by the projection reflects
small colimits. -/
theorem coslice.isColimit_of_rightFibration {q : L ⟶ E} {r : L ⟶ C} (h : 𝟙 L ≫ q ≫ p = r)
    {d : (coslice q) _⦋0⦌} (hd : IsColimit r ((map (𝟙 L) p h).app _ d)) : IsColimit q d := by
  obtain ⟨c, hc⟩ := HasColimitsOfSize.exists_isColimit_of_small.{w, u} q
  have : (mapHomotopyCategory p).ReflectsIsomorphisms :=
    (reflectsIsomorphisms_mapHomotopyCategory_iff p).2 fun _ _ e he ↦
      (Edge.isEquivalence_map_iff_of_rightFibration p e).1 he
  exact .of_map (𝟙 L) p h hc (PreservesColimitsOfSize.isColimit_map_of_small.{w, u} p h hc) hd

/-- Let `p : E ⟶ C` be a right fibration such that `E` has small colimits and `p` preserves them.
Every vertex of `E` over the apex of a small colimit cocone is the apex of a colimit cocone under a
lift of the diagram. -/
theorem coslice.exists_isColimit_of_rightFibration {r : L ⟶ C} {c : (coslice r) _⦋0⦌}
    (hc : IsColimit r c) (x : E _⦋0⦌) (hx : p.app _ x = (π r).app _ c) :
    ∃ (q : L ⟶ E) (d : (coslice q) _⦋0⦌), q ≫ p = r ∧ IsColimit q d ∧ (π q).app _ d = x := by
  have := (join.rightAnodyneExtensions_inr L).hasLiftingProperty p
  have sq : CommSq (const x) (join.inr L Δ[0]) p (objEquiv c).val := ⟨by
    apply yonedaEquiv.injective
    rw [const_comp, hx, yonedaEquiv_const, π_app]⟩
  have hq : (join.inl _ _ ≫ sq.lift) ≫ p = r := by
    rw [Category.assoc, sq.fac_right, (objEquiv c).property]
  refine ⟨_, objEquiv.symm ⟨sq.lift, rfl⟩, hq,
    isColimit_of_rightFibration.{w, u} p (h := (Category.id_comp _).trans hq) ?_, ?_⟩
  · refine (isColimit_iff_of_val_eq ?_).1 hc
    rw [objEquiv_map_app_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp, sq.fac_right]
  · rw [π_app, Equiv.apply_symm_apply, sq.fac_left, yonedaEquiv_const]

end RightFibration

variable {E C : SSet.{max w u}} (p : E ⟶ C) [RightFibration p]

/-- A right fibration over a presentable quasicategory has a terminal vertex in its total space if
its fibres are small, the total space has small colimits, and the projection preserves them. -/
theorem exists_isTerminalVertex_of_rightFibration [C.Quasicategory] [IsPresentable.{w, u} C]
    (h : ∀ c, HasSmallSpaceModel.{w} (fiber p c : SSet.{max w u}))
    [HasColimitsOfSize.{w, u} E] [PreservesColimitsOfSize.{w, u} p] :
    ∃ x, E.IsTerminalVertex x := by
  have : E.Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨κ, _⟩ := IsAccessible.exists_cardinal.{w} (C := C)
  obtain ⟨S, _, -, hg⟩ := IsCardinalAccessible.exists_generators (C := C) (κ := κ)
  have := IsAccessible.isLocallySmall.{w} C
  have := IsLocallySmall.of_rightFibration.{w} p h
  let I := Σ s : S, π₀ (fiber p s.val : SSet.{max w u})
  have (s : S) : Small.{w} (π₀ (fiber p s.val : SSet.{max w u})) := (h s.val).small_π₀
  choose v hv using fun s : S ↦ π₀.mk_surjective (X := (fiber p s.val : SSet.{max w u}))
  refine exists_isTerminalVertex_of_generators.{w, u} _ (fun x ↦ p.app _ x ∈ S)
    (Set.range fun i : I ↦ (v i.1 i.2).val) (fun x hx ↦ ?_) fun x ↦ ?_
  · -- Vertices over the same member of `S` in the same component of the fibre are equivalent.
    let s : S := ⟨_, hx⟩
    let x' : (fiber p s.val : SSet.{max w u}) _⦋0⦌ := ⟨x, by simp [s, SimplexCategory.const_eq_id]⟩
    let y := v s (π₀.mk x')
    obtain ⟨e⟩ := (π₀.mk_eq_mk_iff_nonempty_edge x' y).1 (hv s _).symm
    refine ⟨y.val, ⟨⟨s, π₀.mk x'⟩, rfl⟩, ?_, e.map (fiber p _).ι,
      (Edge.isEquivalence_of_kanComplex e).map _⟩
    rw [fiber.app_coe_obj₀]
    exact hx
  · obtain ⟨L, _, -, q, hq, c, hc, ⟨j⟩⟩ :=
      (generatesUnderCardinalFilteredColimits_iff _ _).1 hg (p.app _ x)
    -- Transport `x` along the equivalence from the apex of the colimit cocone to its image.
    obtain ⟨g, hg⟩ := HomotopyCategory.nonempty_iso_mk_iff.1 ⟨j.symm⟩
    obtain ⟨y, l, -, hl⟩ := CartesianFibration.exists_isCartesian_lift (p := p) g
    have hy : p.app _ y = (coslice.π q).app _ c := by
      rw [← (l.map p).src_eq, hl, g.src_eq]
    have hle : l.IsEquivalence := by
      rw [← Edge.isEquivalence_map_iff_of_rightFibration p l, Edge.isEquivalence_iff_of_edge_eq hl]
      exact hg
    obtain ⟨r, t, hr, ht, hty⟩ := coslice.exists_isColimit_of_rightFibration.{w, u} p hc y hy
    refine ⟨_, r, t, fun k ↦ ?_, ht, ⟨hle.invStruct.inv.ofEq rfl hty.symm⟩⟩
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hr]
    exact hq k

/-- If the total space of a right fibration `p : E ⟶ C` has a terminal vertex and `C` has small
colimits, then `E` has small colimits and `p` preserves them. -/
theorem IsTerminalVertex.hasColimitsOfSize_and_preservesColimitsOfSize {e : E _⦋0⦌}
    (he : E.IsTerminalVertex e) [C.Quasicategory] [HasColimitsOfSize.{w, u} C] :
    HasColimitsOfSize.{w, u} E ∧ PreservesColimitsOfSize.{w, u} p := by
  have h : 𝟙 Δ[0] ≫ yonedaEquiv.symm e ≫ p = yonedaEquiv.symm (p.app _ e) := by
    apply yonedaEquiv.injective
    simp
  have hf := (isTerminalVertex_iff_rlp_monomorphisms_π e).1 he
  have hg := slice.rlp_map_of_rightFibration p _ h
  refine ⟨(hasColimitsOfSize_iff_of_rlp.{w, u} hf).1
    ((hasColimitsOfSize_iff_of_rlp.{w, u} hg).2 inferInstance), ?_⟩
  rw [← preservesColimitsOfSize_comp_iff_of_rlp.{w, u} hf, ← slice.map_π _ _ h,
    preservesColimitsOfSize_comp_iff_of_rlp.{w, u} hg]
  infer_instance

/-- **Representability over a presentable quasicategory.** A right fibration with small fibres over
a presentable quasicategory has a terminal vertex in its total space if and only if the total space
has small colimits and the projection preserves them. -/
theorem exists_isTerminalVertex_iff_of_rightFibration [C.Quasicategory] [IsPresentable.{w, u} C]
    (h : ∀ c, HasSmallSpaceModel.{w} (fiber p c : SSet.{max w u})) :
    (∃ x, E.IsTerminalVertex x) ↔
      HasColimitsOfSize.{w, u} E ∧ PreservesColimitsOfSize.{w, u} p :=
  ⟨fun ⟨_, hx⟩ ↦ hx.hasColimitsOfSize_and_preservesColimitsOfSize.{w, u} p,
    fun ⟨_, _⟩ ↦ exists_isTerminalVertex_of_rightFibration.{w, u} p h⟩

end SSet
