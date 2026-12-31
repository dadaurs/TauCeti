/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.SmallLimits
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.SelfAlgebra
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidFamily
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberHom
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Sections
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Op
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer

/-!
# The underlying functor of a functor to commutative algebras

Let `q : C^⊗ ⟶ N(Fin_*)` be a symmetric monoidal quasicategory, and let `Φ` be a functor from the
nerve of a category `T` to the commutative algebras of `C`. The underlying functor `N(T) ⟶ C` is
the restriction of the diagram `N(Fin_* × T) ⟶ C^⊗` of `Φ` to `{⟨1⟩} × T`. Since `⟨1⟩` has no
nontrivial automorphism, equivalences of functors to `C` can be tested in `C^⊗`.

## Main results

* `SSet.EquivalentFunctors.of_comp_fiber_ι`: equivalences of functors to the fibre over a vertex
  without nontrivial automorphisms.
* `SSet.edge_eq_id_of_isEquivalence_mk_one`: this applies to `⟨1⟩`.
* `SSet.nerveMap_sectR_toDiagram`: the restriction to `{⟨1⟩} × T`.

## References

* J. Lurie, *Higher Algebra*, §2.1.3.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti

namespace SSet

/-- **Equivalences of functors to a fibre.** Let `p : X ⟶ N(B)` be an inner fibration to the nerve
of a category, and `y` a vertex of the nerve without nontrivial automorphisms. Two functors to the
fibre over `y` are equivalent if they are so as functors to `X`. -/
theorem EquivalentFunctors.of_comp_fiber_ι {B : Type u} [SmallCategory B] {X W : SSet.{u}}
    {p : X ⟶ nerve B} [InnerFibration p] {y : (nerve B) _⦋0⦌}
    (hy : ∀ e : Edge y y, e.IsEquivalence → e.edge = (Edge.id y).edge)
    {g g' : W ⟶ (fiber p y : SSet)}
    (h : EquivalentFunctors (g ≫ (fiber p y).ι) (g' ≫ (fiber p y).ι)) :
    EquivalentFunctors g g' := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨H, hH⟩ := h.exists_homotopy
  have h₀ (g : W ⟶ (fiber p y : SSet)) : (g ≫ (fiber p y).ι) ≫ p = const y := by
    rw [Category.assoc, fiber.ι_comp, comp_const]
  let H' : Homotopy (const y : W ⟶ nerve B) (const y) :=
    .mk' (H.h ≫ p) (by rw [H.h₀_assoc, h₀]) (by rw [H.h₁_assoc, h₀])
  have hH' : H.h ≫ p = const y := by
    refine (Homotopy.h_eq_of_component H' fun w ↦ ?_).trans (comp_const _ _)
    have hw : (H'.component w).IsEquivalence := by
      refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 ((hH w).map p)
      rw [Edge.map_edge, Homotopy.component_edge, Homotopy.component_edge, ← yonedaEquiv_comp]
      rfl
    have hy₀ : (const y : W ⟶ nerve B).app (Opposite.op ⦋0⦌) w = y := by simp
    refine (Edge.ofEq_edge (H'.component w) hy₀ hy₀).symm.trans
      ((hy _ ((Edge.isEquivalence_ofEq_iff _ _).2 hw)).trans ?_)
    exact congrArg (fun z ↦ (Edge.id z).edge) hy₀.symm
  have hG : fiber.lift H.h p _ hH' ≫ (fiber p y).ι = H.h := fiber.lift_ι _ _ _ _
  let H'' : Homotopy g g' := .mk' (fiber.lift H.h p _ hH')
    (by rw [← cancel_mono (fiber p y).ι, Category.assoc, hG, H.h₀])
    (by rw [← cancel_mono (fiber p y).ι, Category.assoc, hG, H.h₁])
  refine .of_homotopy H'' fun w ↦ fiber.isEquivalence_of_map_ι _ ?_
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (hH w)
  rw [Edge.map_edge, Homotopy.component_edge, Homotopy.component_edge, ← yonedaEquiv_comp,
    Category.assoc]
  exact congrArg (fun k ↦ yonedaEquiv (_ ≫ k)) hG.symm

/-- The object `⟨1⟩` has no nontrivial automorphism. -/
lemma edge_eq_id_of_isEquivalence_mk_one
    (e : Edge (FinPointed.mk.{u} 1).vertex (FinPointed.mk 1).vertex) (he : e.IsEquivalence) :
    e.edge = (Edge.id (FinPointed.mk.{u} 1).vertex).edge := by
  obtain ⟨β, rfl⟩ := nerve.edgeMk_surjective (x := FinPointed.mk.{u} 1) (y := FinPointed.mk 1) e
  have : IsIso β := (nerve.isEquivalence_edgeMk_iff _).1 he
  have hβ : β = 𝟙 _ := by
    have h' := congrArg (fun f : FinPointed.mk 1 ⟶ FinPointed.mk 1 ↦ f.toFun 1) (IsIso.hom_inv_id β)
    refine FinPointed.hom_ext fun i ↦ ?_
    fin_cases i
    · exact FinPointed.Hom.map_zero _
    · refine (Fin.eq_one_of_ne_zero _ fun h₀ ↦ ?_)
      change (inv β).toFun (β.toFun 1) = 1 at h'
      have h₀' : β.toFun 1 = 0 := h₀
      rw [h₀', FinPointed.Hom.map_zero] at h'
      exact zero_ne_one h'
  rw [hβ]
  exact congrArg Edge.edge (nerve.edgeMk_id _)

open InfinityOperad

/-- The restriction of the diagram of `Φ` to `{⟨1⟩} × T` is the underlying functor of `Φ`. -/
lemma nerveMap_sectR_toDiagram {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}}
    {T : Type u} [SmallCategory T] (Φ : nerve T ⟶ commAlgebras q) :
    nerveMap (CategoryTheory.Prod.sectR (FinPointed.mk.{u} 1) T) ≫ commAlgebras.toDiagram Φ =
      (Φ ≫ (commAlgebrasIso q).hom ≫ algebraFunctors.forget q) ≫ (fiber q _).ι := by
  have h : nerveMap (CategoryTheory.Prod.sectR (FinPointed.mk.{u} 1) T) ≫
      (nerve.prodIso _ _).hom = lift (const (FinPointed.mk 1).vertex) (𝟙 _) := by
    ext1
    · rw [Category.assoc, nerve.prodIso_hom_fst, lift_fst]
      ext n x
      rfl
    · rw [Category.assoc, nerve.prodIso_hom_snd, lift_snd]
      rfl
  rw [Category.assoc, Category.assoc, algebraFunctors.forget_ι, commAlgebras.toDiagram_def,
    ihomOver.homEquiv_comp_coe]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  change lift _ _ ≫ nerve FinPointed.{u} ◁ Φ ≫ moduleFamily.univAlgebra q =
    Φ ≫ toAlgebraFunctors q ≫ _
  rw [← whiskerLeft_toAlgebraFunctors_ev, ← Category.assoc (toAlgebraFunctors q),
      ← Category.assoc Φ, ihomFamily.comp_evalAt, ← whiskerLeft_comp_assoc,
      lift_whiskerLeft_assoc, Category.id_comp]

end SSet

end
