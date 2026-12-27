/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.RightFibration
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Slice
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Slice
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
import TauCeti.AlgebraicTopology.Quasicategory.WeaklyTerminal

/-!
# Limits in presentable quasicategories

A presentable quasicategory is defined by the existence of small colimits and of generators. We show
that it also has small limits (`SSet.IsPresentable.hasLimitsOfSize`).

Let `p : K ⟶ C` be a small diagram. A limit cone is a terminal vertex of the slice `C_{/p}`, which
is a locally small quasicategory with small colimits. Every vertex of `C` is a small colimit of
vertices in a small set `S`; since the projection `C_{/p} ⟶ C` is a right fibration, every cone over
`p` is a colimit of cones with apex in `S`. These form an essentially small full subcategory,
because the space of cones with a given apex has a small model. So `C_{/p}` has a terminal vertex.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 5.5.2.4.
-/

public section

universe w u

open CategoryTheory Simplicial Opposite

namespace SSet

variable (C : SSet.{max w u}) [C.Quasicategory]

/-- **A presentable quasicategory has small limits.** -/
instance IsPresentable.hasLimitsOfSize [IsPresentable.{w, u} C] : HasLimitsOfSize.{w, u} C where
  exists_isLimit K p := by
    obtain ⟨κ, _⟩ := IsAccessible.exists_cardinal.{w} (C := C)
    obtain ⟨S, _, -, hg⟩ := IsCardinalAccessible.exists_generators (C := C) (κ := κ)
    have := IsAccessible.isLocallySmall.{w} C
    have : Small.{w} (Σ n : ℕ, (uliftFunctor.{u}.obj K) _⦋n⦌) :=
      small_of_injective (β := Σ n : ℕ, K _⦋n⦌)
        (f := Sigma.map id fun n ↦ (uliftFunctorObjEquiv K (op ⦋n⦌)).symm)
        (Function.injective_id.sigma_map fun _ ↦ Equiv.injective _)
    let π := slice.π p
    let I := Σ s : S, π₀ (fiber π s.val : SSet.{max w u})
    have (s : S) : Small.{w} (π₀ (fiber π s.val : SSet.{max w u})) :=
      (slice.hasSmallSpaceModel_fiber p s.val).small_π₀
    choose v hv using fun s : S ↦ π₀.mk_surjective (X := (fiber π s.val : SSet.{max w u}))
    simp_rw [slice.isLimit_iff]
    refine exists_isTerminalVertex_of_generators.{w, u} _ (fun x ↦ π.app _ x ∈ S)
      (Set.range fun i : I ↦ (v i.1 i.2).val) (fun x hx ↦ ?_) fun x ↦ ?_
    · -- Cones with the same apex in the same component of the space of cones are equivalent.
      let s : S := ⟨_, hx⟩
      let x' : (fiber π s.val : SSet.{max w u}) _⦋0⦌ := ⟨x, by simp [s, SimplexCategory.const_eq_id]⟩
      let y := v s (π₀.mk x')
      obtain ⟨e⟩ := (π₀.mk_eq_mk_iff_nonempty_edge x' y).1 (hv s _).symm
      refine ⟨y.val, ⟨⟨s, π₀.mk x'⟩, rfl⟩, ?_, e.map (fiber π _).ι,
        (Edge.isEquivalence_of_kanComplex e).map _⟩
      rw [fiber.app_coe_obj₀]
      exact hx
    · obtain ⟨L, _, -, q, hq, c, hc, ⟨j⟩⟩ :=
        (generatesUnderCardinalFilteredColimits_iff _ _).1 hg (π.app _ x)
      -- Transport the cone along the equivalence from the apex of the colimit cocone to its apex.
      obtain ⟨g, hg⟩ := HomotopyCategory.nonempty_iso_mk_iff.1 ⟨j.symm⟩
      obtain ⟨y, l, -, hl⟩ := CartesianFibration.exists_isCartesian_lift (p := π) g
      have hy : π.app _ y = (coslice.π q).app _ c := by
        rw [← (l.map π).src_eq, hl, g.src_eq]
      have hle : l.IsEquivalence := by
        rw [← Edge.isEquivalence_map_iff_of_rightFibration π l, Edge.isEquivalence_iff_of_edge_eq hl]
        exact hg
      obtain ⟨r, t, hr, ht, hty⟩ := slice.exists_isColimit_of_π_app_eq hc y hy
      refine ⟨_, r, t, fun k ↦ ?_, ht, ⟨hle.invStruct.inv.ofEq rfl hty.symm⟩⟩
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hr]
      exact hq k

end SSet
