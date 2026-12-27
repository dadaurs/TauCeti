/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Functors
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Criterion
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Limit
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Op
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.RightFibration
import TauCeti.AlgebraicTopology.Quasicategory.Comma
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Comma
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.LeftFibration
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Op
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
import TauCeti.AlgebraicTopology.Quasicategory.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.WeaklyTerminal

/-!
# The adjoint functor theorem

Let `C` be a presentable quasicategory and `D` a locally small quasicategory. A functor `F : C ⟶ D`
has a right adjoint if and only if it preserves small colimits
(`SSet.QCat.exists_adjunction_iff_preservesColimitsOfSize`).

By the pointwise criterion for adjoints it suffices to find an initial vertex in the comma
quasicategory `E` of `Fᵒᵖ` under each vertex of `Dᵒᵖ`. This is a locally small quasicategory with
small limits. Every vertex of `C` is a small colimit of vertices in a small set `S`; since the
projection `E ⟶ Cᵒᵖ` is a left fibration and `F` preserves colimits, every vertex of `E` is a limit
of vertices lying over `S`. These form an essentially small full subcategory, because the fibres of
the projection are mapping spaces of `D`. So `E` has an initial vertex.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 5.5.2.9 (1) and Remark 5.5.2.10.
-/

public section

universe w u

open CategoryTheory Simplicial Opposite

namespace SSet

/-- The apex of the cone in `Cᵒᵖ` opposite to a cocone in `C`. -/
private lemma π_app_opSliceIso {C K : SSet.{u}} {p : K ⟶ C} (c : (coslice p) _⦋0⦌) :
    (slice.π (opFunctor.map p)).app _
      ((slice (opFunctor.map p)).opObjEquiv ((coslice.opSliceIso p).hom.app _ c)) =
        C.opObjEquiv.symm ((coslice.π p).app _ c) := by
  have := ConcreteCategory.congr_hom (NatTrans.congr_app (coslice.opSliceIso_inv_comp_π p) (op ⦋0⦌))
    ((coslice.opSliceIso p).hom.app _ c)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, Iso.hom_inv_id_app_apply] at this
  rw [this]
  rfl

variable {C D : SSet.{max w u}} [C.Quasicategory] [D.Quasicategory]

/-- The comma quasicategory of the opposite of a colimit-preserving functor from a presentable
quasicategory has an initial vertex. -/
private lemma exists_isInitialVertex_comma_op [IsPresentable.{w, u} C] [IsLocallySmall.{w} D]
    (F : C ⟶ D) [PreservesColimitsOfSize.{w, u} F] (d : D.op _⦋0⦌) :
    ∃ z, (comma (opFunctor.map F) d).IsInitialVertex z := by
  obtain ⟨κ, _⟩ := IsAccessible.exists_cardinal.{w} (C := C)
  obtain ⟨S, _, -, hg⟩ := IsCardinalAccessible.exists_generators (C := C) (κ := κ)
  have := IsAccessible.isLocallySmall.{w} C
  have : PreservesLimitsOfSize.{w, u} (opFunctor.map F) :=
    (preservesLimitsOfSize_op_iff F).2 inferInstance
  have := comma.hasLimitsOfSize.{w, u} (opFunctor.map F) d
  let π := comma.π (opFunctor.map F) d
  let I := Σ s : S, π₀ (fiber π (C.opObjEquiv.symm s.val) : SSet.{max w u})
  have (s : S) : Small.{w} (π₀ (fiber π (C.opObjEquiv.symm s.val) : SSet.{max w u})) :=
    (comma.hasSmallSpaceModel_fiber (opFunctor.map F) d _).small_π₀
  choose v hv using fun s : S ↦
    π₀.mk_surjective (X := (fiber π (C.opObjEquiv.symm s.val) : SSet.{max w u}))
  refine exists_isInitialVertex_of_generators.{w, u} _ (fun x ↦ C.opObjEquiv (π.app _ x) ∈ S)
    (Set.range fun i : I ↦ (v i.1 i.2).val) (fun x hx ↦ ?_) fun x ↦ ?_
  · -- Vertices over the same member of `S` in the same component of the fibre are equivalent.
    let s : S := ⟨_, hx⟩
    let x' : (fiber π (C.opObjEquiv.symm s.val) : SSet.{max w u}) _⦋0⦌ :=
      ⟨x, by simp [s, SimplexCategory.const_eq_id]⟩
    let y := v s (π₀.mk x')
    obtain ⟨e⟩ := (π₀.mk_eq_mk_iff_nonempty_edge x' y).1 (hv s _).symm
    refine ⟨y.val, ⟨⟨s, π₀.mk x'⟩, rfl⟩, ?_, e.map (fiber π _).ι,
      (Edge.isEquivalence_of_kanComplex e).map _⟩
    rw [fiber.app_coe_obj₀, Equiv.apply_symm_apply]
    exact hx
  · obtain ⟨K, _, -, p, hp, c, hc, ⟨j⟩⟩ :=
      (generatesUnderCardinalFilteredColimits_iff _ _).1 hg (C.opObjEquiv (π.app _ x))
    obtain ⟨g, hg⟩ := HomotopyCategory.nonempty_iso_mk_iff.1 ⟨j.symm⟩
    let c' := (slice (opFunctor.map p)).opObjEquiv ((coslice.opSliceIso p).hom.app _ c)
    have hc' : (slice.π (opFunctor.map p)).app _ c' =
      C.opObjEquiv.symm ((coslice.π p).app _ c) := π_app_opSliceIso c
    -- Transport `x` along the equivalence from its image to the apex of the limit cone.
    let g' : C.op.Edge (π.app _ x) ((slice.π (opFunctor.map p)).app _ c') :=
      (Edge.opEquiv g).ofEq (by simp) hc'.symm
    obtain ⟨y, l, -, hl⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := π) g'
    have hy : π.app _ y = (slice.π (opFunctor.map p)).app _ c' := by
      rw [← (l.map π).tgt_eq, hl, g'.tgt_eq]
    have hle : l.IsEquivalence := by
      rw [← Edge.isEquivalence_map_iff_of_leftFibration π l, Edge.isEquivalence_iff_of_edge_eq hl,
        Edge.isEquivalence_ofEq_iff, Edge.isEquivalence_opEquiv_iff]
      exact hg
    obtain ⟨q, t, hq, ht, hty⟩ := comma.exists_isLimit_of_π_app_eq (i := opFunctor.map F) (b := d)
      (r := opFunctor.map (p ≫ F)) (by simp) ((coslice.isColimit_iff_isLimit_op c).1 hc)
      ((coslice.isColimit_map_iff_isLimit_op (𝟙 K) F (by simp) (opFunctor.map_id K) rfl c).1
        (PreservesColimitsOfSize.isColimit_map_of_small.{w, u} F (by simp) hc)) y hy
    refine ⟨_, q, t, fun k ↦ ?_, ht, ⟨hle.invStruct.inv.ofEq hty.symm rfl⟩⟩
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hq]
    exact hp (K.opObjEquiv k)

namespace QCat

variable {C D : QCat.{max w u}} [IsPresentable.{w, u} C.obj] [IsLocallySmall.{w} D.obj]

/-- **The adjoint functor theorem.** A functor from a presentable quasicategory to a locally small
quasicategory which preserves small colimits has a right adjoint. -/
theorem exists_adjunction_of_preservesColimitsOfSize (F : C ⟶ D)
    [PreservesColimitsOfSize.{w, u} F.hom] :
    ∃ G : D ⟶ C, Nonempty (Bicategory.Adjunction F G) := by
  obtain ⟨L, ⟨adj⟩⟩ := exists_adjunction_of_forall_isInitialVertex (opMap F)
    (exists_isInitialVertex_comma_op.{w, u} F.hom)
  exact exists_adjunction_of_op adj

/-- **The adjoint functor theorem.** A functor from a presentable quasicategory to a locally small
quasicategory has a right adjoint if and only if it preserves small colimits. -/
theorem exists_adjunction_iff_preservesColimitsOfSize (F : C ⟶ D) :
    (∃ G : D ⟶ C, Nonempty (Bicategory.Adjunction F G)) ↔ PreservesColimitsOfSize.{w, u} F.hom :=
  ⟨fun ⟨_, ⟨adj⟩⟩ ↦ adj.leftAdjoint_preservesColimits,
    fun _ ↦ exists_adjunction_of_preservesColimitsOfSize.{w, u} F⟩

/-- The left functors of presentable quasicategories are the left adjoints. -/
theorem preservesSmallColimits_iff_isLeftAdjoint (F : C ⟶ D) :
    preservesSmallColimits.{w} F ↔ Bicategory.IsLeftAdjoint F := by
  rw [preservesSmallColimits_iff.{w, u}, ← exists_adjunction_iff_preservesColimitsOfSize.{w, u}]
  exact ⟨fun ⟨_, ⟨adj⟩⟩ ↦ .mk adj, fun _ ↦ ⟨_, ⟨Bicategory.Adjunction.ofIsLeftAdjoint F⟩⟩⟩

end QCat

end SSet
