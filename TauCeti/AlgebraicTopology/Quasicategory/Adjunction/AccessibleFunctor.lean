/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Functors
public import TauCeti.AlgebraicTopology.SimplicialSet.Comma
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Criterion
import TauCeti.AlgebraicTopology.Quasicategory.Comma
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Comma
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.LeftFibration
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Limits
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
import TauCeti.AlgebraicTopology.Quasicategory.WeaklyTerminal

/-!
# Left adjoints of accessible functors

Let `G : D ⟶ C` be a functor from a presentable quasicategory to a locally small quasicategory which
preserves small limits. For the existence of a left adjoint it suffices that for every vertex `c` of
`C` there is a cardinal `κ` such that `D` is `κ`-accessible, `G` preserves `κ`-filtered colimits and
`c` is `κ`-compact (`SSet.QCat.exists_adjunction_of_preservesLimitsOfSize`). The cardinal may depend
on `c`.

By the pointwise criterion for adjoints it suffices to find an initial vertex in the comma
quasicategory `E = D ×_C C_{c/}`, which is a locally small quasicategory with small limits. Every
vertex `d` of `D` is a `κ`-filtered colimit of vertices `s_k` in a small set `S`, and an edge
`c ⟶ G d` factors up to homotopy through some `G s_k`, since `c` is `κ`-compact. So the vertices of
`E` lying over `S` form a weakly initial family. It can be made small, because the fibres of the
projection `E ⟶ D` are mapping spaces of `C`. So `E` has an initial vertex.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 5.5.2.9 (2).
-/

public section

universe w u

open CategoryTheory Simplicial Opposite

namespace SSet

open HomotopyCategory

variable {C D : SSet.{max w u}} [C.Quasicategory] [D.Quasicategory]

/-- Let `G : D ⟶ C` be a functor of quasicategories and `c` a `κ`-compact vertex of `C`. If `D` is
`κ`-accessible, `C` is locally small and `G` preserves `κ`-filtered colimits, then the comma
quasicategory `D ×_C C_{c/}` has a small weakly initial family of vertices. -/
theorem comma.exists_small_weaklyInitial (κ : Cardinal.{w}) [IsCardinalAccessible D κ]
    [IsLocallySmall.{w} C] (G : D ⟶ C) [PreservesCardinalFilteredColimits G κ] (c : C _⦋0⦌)
    [IsCardinalCompact c κ] :
    ∃ T : Set ((comma G c) _⦋0⦌), Small.{w} T ∧
      ∀ x, ∃ t ∈ T, Nonempty ((comma G c).Edge t x) := by
  obtain ⟨S, _, -, hg⟩ := IsCardinalAccessible.exists_generators (C := D) (κ := κ)
  let I := Σ s : S, π₀ (fiber (π G c) s.val : SSet.{max w u})
  have (s : S) : Small.{w} (π₀ (fiber (π G c) s.val : SSet.{max w u})) :=
    (hasSmallSpaceModel_fiber G c _).small_π₀
  choose v hv using fun s : S ↦ π₀.mk_surjective (X := (fiber (π G c) s.val : SSet.{max w u}))
  refine ⟨Set.range fun i : I ↦ (v i.1 i.2).val, inferInstance, fun x ↦ ?_⟩
  obtain ⟨L, _, _, q, hq, t, ht, ⟨j⟩⟩ :=
    (generatesUnderCardinalFilteredColimits_iff _ _).1 hg ((π G c).app _ x)
  let t' := (coslice.map (𝟙 L) G (Category.id_comp (q ≫ G))).app _ t
  have hapex : G.app _ ((coslice.π q).app _ t) = (coslice.π (q ≫ G)).app _ t' := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      ← NatTrans.comp_app, coslice.map_π]
  -- Factor the leg of `x` through a term of the diagram.
  obtain ⟨g, hg⟩ := homMk_surjective j.inv
  obtain ⟨g', hg'⟩ := homMk_surjective j.hom
  obtain ⟨e, he⟩ := homMk_surjective (homMk (leg x) ≫ homMk (g'.map G))
  obtain ⟨k, u, hu⟩ := IsCardinalCompact.exists_homMk_comp_homMk_leg_eq κ
    (PreservesCardinalFilteredColimits.isColimit_map (κ := κ) (Category.id_comp (q ≫ G)) ht)
    (e.ofEq rfl hapex)
  have hu' : homMk u ≫ homMk ((coslice.leg t k).map G) = homMk e :=
    homMk_comp_homMk_eq_of_edge_eq rfl (coslice.leg_map_edge _ _ _ _) rfl hu
  obtain ⟨f, hf⟩ := homMk_surjective (homMk (coslice.leg t k) ≫ homMk g)
  obtain ⟨y, hy, hyu⟩ := exists_leg_edge_eq (q.app _ k) u
  obtain ⟨a⟩ : Nonempty ((comma G c).Edge y x) := by
    refine nonempty_edge_of_leg_edge_eq hy hyu f ?_
    obtain ⟨σ⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hf.symm
    obtain ⟨τ⟩ := (homMk_comp_homMk_eq_iff g' g (.id _)).1
      (by rw [hg, hg', Iso.hom_inv_id, homMk_id])
    have hτ : homMk (g'.map G) ≫ homMk (g.map G) = 𝟙 _ := by
      rw [homMk_comp_homMk (τ.map G), Edge.map_id, homMk_id]
    rw [← homMk_comp_homMk (σ.map G), reassoc_of% hu', he, Category.assoc, hτ, Category.comp_id]
  -- Replace the vertex over the term by the chosen vertex in its component of the fibre.
  let s : S := ⟨_, hq k⟩
  let y' : (fiber (π G c) s.val : SSet.{max w u}) _⦋0⦌ :=
    ⟨y, by simp [s, SimplexCategory.const_eq_id, hy]⟩
  obtain ⟨b⟩ := (π₀.mk_eq_mk_iff_nonempty_edge _ y').1 (hv s (π₀.mk y'))
  obtain ⟨r, -⟩ := Edge.exists_compStruct (b.map (fiber (π G c) _).ι) a
  exact ⟨_, ⟨⟨s, π₀.mk y'⟩, rfl⟩, ⟨r⟩⟩

/-- Let `G : D ⟶ C` be a functor from a presentable quasicategory to a locally small quasicategory
which preserves small limits. If `D` is `κ`-accessible and `G` preserves `κ`-filtered colimits, the
comma quasicategory `D ×_C C_{c/}` has an initial vertex for every `κ`-compact vertex `c`. -/
theorem comma.exists_isInitialVertex_of_isCardinalCompact (κ : Cardinal.{w})
    [IsPresentable.{w, u} D] [IsCardinalAccessible D κ] [IsLocallySmall.{w} C] (G : D ⟶ C)
    [PreservesLimitsOfSize.{w, u} G] [PreservesCardinalFilteredColimits G κ] (c : C _⦋0⦌)
    [IsCardinalCompact c κ] : ∃ z, (comma G c).IsInitialVertex z := by
  have := IsAccessible.isLocallySmall.{w} D
  have := comma.hasLimitsOfSize.{w, u} G c
  obtain ⟨T, _, hT⟩ := comma.exists_small_weaklyInitial κ G c
  exact exists_isInitialVertex_of_weaklyInitial.{w, u} _ T hT

/-- **The adjoint functor theorem for accessible functors.** Let `G : D ⟶ C` be a functor from a
presentable quasicategory to a locally small quasicategory which preserves small limits. Then `G`
has a left adjoint if for every vertex `c` of `C` there is a cardinal `κ` such that `D` is
`κ`-accessible, `G` preserves `κ`-filtered colimits and `c` is `κ`-compact. -/
theorem QCat.exists_adjunction_of_preservesLimitsOfSize {C D : QCat.{max w u}}
    [IsPresentable.{w, u} D.obj] [IsLocallySmall.{w} C.obj] (G : D ⟶ C)
    [PreservesLimitsOfSize.{w, u} G.hom]
    (h : ∀ c : C.obj _⦋0⦌, ∃ κ : Cardinal.{w}, SSet.IsCardinalAccessible D.obj κ ∧
      PreservesCardinalFilteredColimits G.hom κ ∧ IsCardinalCompact c κ) :
    ∃ F : C ⟶ D, Nonempty (Bicategory.Adjunction F G) :=
  exists_adjunction_of_forall_isInitialVertex G fun c ↦ by
    obtain ⟨κ, _, _, _⟩ := h c
    exact comma.exists_isInitialVertex_of_isCardinalCompact.{w, u} κ G.hom c

end SSet
