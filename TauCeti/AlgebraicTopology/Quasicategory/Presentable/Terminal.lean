/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Category
public import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.Terminal
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Pointwise

/-!
# Empty limits of presentable quasicategories

The point is terminal in both PrL and PrR. In the right adjoint case we use existence
of initial objects in the source to construct a left adjoint to the unique functor.
Both forgetful maps to Cat∞ preserve every limit cone of empty shape.
-/

public section

open CategoryTheory Limits Simplicial

universe w u

namespace SSet

/-- A functor taking one terminal vertex to a terminal vertex preserves all empty limits. -/
theorem IsTerminalVertex.isLimit_map_of_not_nonempty {C D K : SSet.{u}} [Quasicategory D]
    {x : C _⦋0⦌} (hx : C.IsTerminalVertex x) {F : C ⟶ D}
    (hf : D.IsTerminalVertex (F.app _ x)) (hk : ¬ K.Nonempty) {p : K ⟶ C} {q : K ⟶ D}
    (h : 𝟙 K ≫ p ≫ F = q) {c : (slice p) _⦋0⦌} (hc : slice.IsLimit p c) :
    slice.IsLimit q ((slice.map (𝟙 K) F h).app _ c) := by
  have ht := (slice.isLimit_iff_isTerminalVertex_π p hk c).1 hc
  obtain ⟨e⟩ := ht.nonempty_edge x
  obtain ⟨i⟩ := hx.nonempty_invStruct ht e
  rw [slice.isLimit_iff_isTerminalVertex_π q hk, ← NatTrans.comp_app_apply,
    slice.map_π, NatTrans.comp_app_apply]
  exact (isTerminalVertex_iff_of_isEquivalence _ (i.isEquivalence.map F)).1 hf

namespace PrL

/-- The one-object terminal quasicategory as an object of PrL. -/
noncomputable abbrev point : PrL.{w, max w u} _⦋0⦌ :=
  vertex.{w, u} ⟨Δ[0], inferInstance⟩

/-- The point is terminal in PrL. -/
theorem isTerminalVertex_point : PrL.IsTerminalVertex point.{w, u} := by
  refine CatInftyΔ.isTerminalVertex_subcategory _ stdSimplex.isTerminalObj₀ fun X _ F ↦ ?_
  exact (QCat.preservesSmallColimits_iff.{w, u} F).2
    (PreservesColimitsOfSize.of_isTerminal F.hom stdSimplex.isTerminalObj₀)

theorem isTerminalVertex_ι_point : catInfty.IsTerminalVertex (ι.app _ point.{w, u}) := by
  rw [point, ι_app_vertex]
  exact CatInftyΔ.isTerminalVertex _ stdSimplex.isTerminalObj₀

variable {K : SSet.{max w u + 1}} (p : K ⟶ PrL.{w, max w u})

/-- PrL admits limits of empty shape. -/
theorem exists_isLimit_of_not_nonempty (hk : ¬ K.Nonempty) :
    ∃ c, slice.IsLimit p c :=
  (slice.exists_isLimit_iff_exists_isTerminalVertex p hk).2 ⟨_, isTerminalVertex_point.{w, u}⟩

/-- The inclusion of PrL in Cat∞ preserves the empty limit. -/
theorem isLimit_map_ι_of_not_nonempty (hk : ¬ K.Nonempty)
    {c : (slice p) _⦋0⦌} (hc : slice.IsLimit p c) :
    slice.IsLimit (p ≫ ι) ((slice.map (𝟙 K) ι (Category.id_comp _)).app _ c) :=
  isTerminalVertex_point.{w, u}.isLimit_map_of_not_nonempty isTerminalVertex_ι_point hk _ hc

end PrL

namespace PrR

/-- The one-object terminal quasicategory as an object of PrR. -/
noncomputable abbrev point : PrR.{w, max w u} _⦋0⦌ :=
  vertex.{w, u} ⟨Δ[0], inferInstance⟩

/-- The point is terminal in PrR. -/
theorem isTerminalVertex_point : PrR.IsTerminalVertex point.{w, u} := by
  refine CatInftyΔ.isTerminalVertex_subcategory _ stdSimplex.isTerminalObj₀ fun X hX F ↦ ?_
  have := (presentableObjects_iff.{w, u} X).1 hX
  obtain ⟨x, hx⟩ := HasColimitsOfSize.exists_isInitialVertex.{w, u} (C := X.obj)
  exact ⟨IsAccessibleFunctor.of_isTerminal F.hom stdSimplex.isTerminalObj₀,
    QCat.isRightAdjoint_to_isTerminal F stdSimplex.isTerminalObj₀ hx⟩

theorem isTerminalVertex_ι_point : catInfty.IsTerminalVertex (ι.app _ point.{w, u}) := by
  rw [point, ι_app_vertex]
  exact CatInftyΔ.isTerminalVertex _ stdSimplex.isTerminalObj₀

variable {K : SSet.{max w u + 1}} (p : K ⟶ PrR.{w, max w u})

/-- PrR admits limits of empty shape. -/
theorem exists_isLimit_of_not_nonempty (hk : ¬ K.Nonempty) :
    ∃ c, slice.IsLimit p c :=
  (slice.exists_isLimit_iff_exists_isTerminalVertex p hk).2 ⟨_, isTerminalVertex_point.{w, u}⟩

/-- The inclusion of PrR in Cat∞ preserves the empty limit. -/
theorem isLimit_map_ι_of_not_nonempty (hk : ¬ K.Nonempty)
    {c : (slice p) _⦋0⦌} (hc : slice.IsLimit p c) :
    slice.IsLimit (p ≫ ι) ((slice.map (𝟙 K) ι (Category.id_comp _)).app _ c) :=
  isTerminalVertex_point.{w, u}.isLimit_map_of_not_nonempty isTerminalVertex_ι_point hk _ hc

end PrR

end SSet
