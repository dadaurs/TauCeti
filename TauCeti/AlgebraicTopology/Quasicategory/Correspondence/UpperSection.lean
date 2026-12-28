/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.HorizontalEdges
public import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence

/-!
# A horizontal deformation of the interval shape

For each ordinal the upper projection admits a section taking an
endpoint j to the interval [0,j]. The deformation from this section
of the projection to the identity consists of horizontal arrows.
Thus a diagram inverting horizontal edges is equivalent, through an
explicit natural transformation, to one induced by the projection.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet.corr

variable (n : SimplexCategory)

/-- Choose the largest interval with the given upper endpoint. -/
def upperSection : stdSimplex.{u}.obj n ⟶ shape.obj n where
  app _ := ↾fun s ↦ (show Monotone (fun i ↦ interval (n := n)
      0 (s.down.toOrderHom i).rev (Fin.zero_le _)) from
    fun _ _ e ↦ ⟨le_rfl, Fin.rev_le_rev.mpr (s.down.toOrderHom.monotone e)⟩).functor
  naturality _ _ _ := rfl

@[reassoc (attr := simp)]
lemma upperSection_upper : upperSection.{u} n ≫ upper n = 𝟙 _ := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
  apply stdSimplex.objEquiv.injective
  ext i : 3
  exact Fin.rev_rev _

namespace upperSection

/-- Expand an interval to the left at time zero. -/
def expand (t : Fin 2) (v : Index.{u} n) : Index.{u} n :=
  if t = 0 then interval (n := n) 0 (OrderDual.ofDual v.down).snd (Fin.zero_le _)
  else v

lemma expand_mono {s t : Fin 2} {v w : Index.{u} n} (h : s ≤ t) (e : v ≤ w) :
    expand n s v ≤ expand n t w := by
  fin_cases s <;> fin_cases t
  · exact ⟨le_rfl, e.2⟩
  · exact ⟨Fin.zero_le _, e.2⟩
  · exact False.elim (by revert h; decide)
  · exact e

/-- The expansion as a simplicial family of maps. -/
def slide : shape.{u}.obj n ⊗ Δ[1] ⟶ shape.obj n where
  app _ := ↾fun s ↦ (show Monotone (fun i ↦ expand n (s.2.down.toOrderHom i) (s.1.obj i))
    from fun _ _ e ↦ expand_mono n (s.2.down.toOrderHom.monotone e) (s.1.monotone e)).functor
  naturality _ _ _ := rfl

lemma slide_zero : ι₀ ≫ slide.{u} n = upper n ≫ upperSection n := by
  apply nerve.hom_ext_of_preorder
  intro z
  apply ULift.ext
  apply OrderDual.ofDual.injective
  apply NonemptyInterval.toProd_injective
  exact Prod.ext rfl (Fin.rev_rev _).symm

/-- The deformation of interval diagrams towards their upper endpoints. -/
noncomputable def deformation : Homotopy (upper.{u} n ≫ upperSection n) (𝟙 _) :=
  .mk' (slide n) (slide_zero n) rfl

lemma component (z : (shape.{u}.obj n) _⦋0⦌) :
    ∃ (a : ⦋1⦌ ⟶ n) (j : Fin (n.len + 1)) (h : a.toOrderHom 1 ≤ j),
      (deformation n).h.app _ (verticalEdge z) = yonedaEquiv (horizontal a j h) := by
  let v := OrderDual.ofDual (z.obj 0).down
  let a : ⦋1⦌ ⟶ n := SimplexCategory.mkOfLe 0 v.fst (Fin.zero_le _)
  refine ⟨a, v.snd, v.fst_le_snd, ?_⟩
  erw [deformation, Homotopy.mk'_h, ← yonedaEquiv_lift_const_id, ← yonedaEquiv_comp]
  apply congrArg yonedaEquiv
  apply nerve.hom_ext_of_preorder
  intro x
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases k <;> rfl

variable {C : SSet.{u}} [Quasicategory C]

/-- Inverting just the horizontal edges turns the deformation into a natural equivalence. -/
theorem isEquivalence {f : shape.obj n ⟶ C}
    (h : IsSimplex (C.core.obj (op ⦋1⦌)) f) :
    ((ihomEdgeEquiv _ _).symm ((deformation n).postcomp f)).IsEquivalence := by
  rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  intro z
  obtain ⟨a, j, ha, hw⟩ := component n z
  rw [← Edge.edge_mem_core_iff, ihomEdgeEquiv_symm_map_evalAt_edge, Homotopy.postcomp_h,
    yonedaEquiv_comp, yonedaEquiv_lift_const_id, NatTrans.comp_app_apply, hw,
    ← yonedaEquiv_comp]
  exact h.mem a j ha

end upperSection

end SSet.corr
