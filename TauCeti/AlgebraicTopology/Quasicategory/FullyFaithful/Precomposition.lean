/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FullyFaithful
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FunctorCategory
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Invariance
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Pointwise
import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Precomposition with projections

Let `B` be a quasicategory with an initial object. We show that the inclusion of the constant
functors `E ⟶ Fun(B, E)` is fully faithful, and hence that precomposition with the projection
`A × B ⟶ A` is a fully faithful functor `Fun(A, E) ⟶ Fun(A × B, E)`. If each `A i` has an initial
object, the same holds for the projections from the product of the `A i` to its partial products.

## Main results

* `SSet.isWeakHomotopyEquivalence_map_constMaps`
* `SSet.isWeakHomotopyEquivalence_map_pre_fst`
* `SSet.isWeakHomotopyEquivalence_map_pre_reindex`

## References

* J. Lurie, *Higher Topos Theory*, §5.2.7.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

variable {A B E : SSet.{u}}

/-- An elementwise product of initial vertices is an initial vertex. -/
lemma piObj.isInitialVertex {J : Type} {A : J → SSet.{u}} {a : ∀ j, A j _⦋0⦌}
    (ha : ∀ j, (A j).IsInitialVertex (a j)) : (piObj A).IsInitialVertex a := by
  refine (isInitialVertex_iff _).2 fun n σ₀ hσ₀ ↦ ?_
  choose σ hσ using fun j ↦ (isInitialVertex_iff _).1 (ha j) (σ₀ ≫ proj A j) (congrFun hσ₀ j)
  exact ⟨lift σ, piObj.hom_ext hσ⟩

lemma constMaps_eq_curry (b : B _⦋0⦌) (E : SSet.{u}) : constMaps B E = curry (snd B E) := by
  have h : constMaps B E = constMaps B E ≫ evalAt b E ≫ constMaps B E := by
    rw [reassoc_of% constMaps_evalAt]
  rw [h, evalAt_constMaps, ← curry_natural_left, whiskerLeft_snd_assoc, constMaps_evalAt,
    Category.comp_id]

/-- **Constant functors.** If `B` has an initial object, the inclusion of the constant functors
`E ⟶ Fun(B, E)` is fully faithful. -/
theorem isWeakHomotopyEquivalence_map_constMaps [Quasicategory B] [Quasicategory E] {b : B _⦋0⦌}
    (hb : B.IsInitialVertex b) (x y : E _⦋0⦌) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map x y (constMaps B E)) := by
  let B' : QCat := ⟨B, inferInstance⟩
  let E' : QCat := ⟨E, inferInstance⟩
  let P : QCat := ⟨Δ[0], inferInstance⟩
  let F : P ⟶ B' := ObjectProperty.homMk (const b)
  let G : B' ⟶ P := ObjectProperty.homMk (stdSimplex.isTerminalObj₀.from B)
  let adj : Bicategory.Adjunction F G := QCat.adjunctionOfPointwise
    (fun _ ↦ by simpa [F] using hb)
    fun _ ↦ isTerminalVertex_of_isTerminal stdSimplex.isTerminalObj₀ _
  let adj' := adj.precompose E'
  have h : (QCat.precomposition E' G).hom ≫ (QCat.precomposition E' F).hom = 𝟙 _ := by
    refine (NatTrans.congr_app (pre_map F.hom G.hom) E).symm.trans ?_
    rw [stdSimplex.isTerminalObj₀.hom_ext (F.hom ≫ G.hom) (𝟙 _), pre_id]
    rfl
  have hu : IsIso adj'.unit := adj'.isIso_unit_iff.2 (adj'.mapHomotopyCategory.isIso_unit_of_iso
    (eqToIso ((mapHomotopyCategory_comp _ _).symm.trans
      ((congrArg mapHomotopyCategory h).trans (mapHomotopyCategory_id _)))))
  let i : E ⟶ (ihom Δ[0]).obj E := constMaps _ E
  have : IsIso i := by
    have hi : i = (sHomObj₀Iso E).inv :=
      (constMaps_eq_curry (stdSimplex.const 0 0 _) E).trans (sHomObj₀Iso_inv E).symm
    rw [hi]
    exact inferInstanceAs (IsIso (sHomObj₀Iso E).inv)
  have h₁ : IsWeakHomotopyEquivalence (rightMappingSpace.map (i.app _ x) (i.app _ y)
      ((pre G.hom).app E)) := adj'.isWeakHomotopyEquivalence_map_left_of_isIso_unit hu _ _
  rw [← constMaps_pre B G.hom E, rightMappingSpace.map_comp]
  exact .comp (rightMappingSpace.map x y i) _

/-- **Precomposition with a projection.** If `B` has an initial object, precomposition with the
projection `A ⊗ B ⟶ A` is fully faithful. -/
theorem isWeakHomotopyEquivalence_map_pre_fst [Quasicategory B] [Quasicategory E] {b : B _⦋0⦌}
    (hb : B.IsInitialVertex b) (x y : ((ihom A).obj E) _⦋0⦌) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map x y ((pre (fst A B)).app E)) := by
  have h : (pre (fst A B)).app E ≫ (ihomCurryIso A B E).hom = constMaps B ((ihom A).obj E) := by
    apply uncurry_injective
    apply uncurry_injective
    rw [uncurry_uncurry_comp_ihomCurryIso_hom, uncurry_pre, constMaps_eq_curry b, uncurry_curry,
      uncurry_eq,
      ← Category.assoc]
    congr 1
  have h' := isWeakHomotopyEquivalence_map_constMaps (E := (ihom A).obj E) hb x y
  rw [← h, rightMappingSpace.map_comp] at h'
  exact .of_postcomp _ (rightMappingSpace.map _ _ (ihomCurryIso A B E).hom)

/-- **Precomposition with a partial product.** If the members of a family have initial objects,
precomposition with the projection from its product to the product indexed by a subset is fully
faithful. -/
theorem isWeakHomotopyEquivalence_map_pre_reindex {J : Type} {A : J → SSet.{u}}
    [∀ j, Quasicategory (A j)] [Quasicategory E] {a : ∀ j, A j _⦋0⦌}
    (ha : ∀ j, (A j).IsInitialVertex (a j)) (p : J → Prop)
    (x y : ((ihom (piObj fun j : {j // p j} ↦ A j.val)).obj E) _⦋0⦌) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map x y
      ((pre (piObj.reindex (Subtype.val (p := p)) A)).app E)) := by
  classical
  let e : piObj A ≅ (piObj fun j : {j // p j} ↦ A j.val) ⊗
      piObj fun j : {j // ¬ p j} ↦ A j.val :=
    { hom := CartesianMonoidalCategory.lift (piObj.reindex Subtype.val A)
        (piObj.reindex Subtype.val A)
      inv := piObj.lift fun j ↦ if h : p j then
          fst _ _ ≫ piObj.proj (fun j : {j // p j} ↦ A j.val) ⟨j, h⟩
        else snd _ _ ≫ piObj.proj (fun j : {j // ¬ p j} ↦ A j.val) ⟨j, h⟩
      hom_inv_id := piObj.hom_ext fun j ↦ by
        by_cases h : p j <;> simp [h]
      inv_hom_id := by
        ext1
        · exact piObj.hom_ext fun j ↦ dite_eq_left j.property
        · exact piObj.hom_ext fun j ↦ dite_eq_right j.property }
  have h : (pre (piObj.reindex (Subtype.val (p := p)) A)).app E =
      (pre (fst _ _)).app E ≫ (pre e.hom).app E :=
    NatTrans.congr_app (pre_map e.hom (fst _ (piObj fun j : {j // ¬ p j} ↦ A j.val))) E
  have := isWeakHomotopyEquivalence_map_pre_fst (E := E) 
    (A := piObj fun j : {j // p j} ↦ A j.val)
    (piObj.isInitialVertex (J := {j // ¬ p j}) (A := fun j ↦ A j.val) fun j ↦ ha j.val) x y
  have : IsIso ((pre e.hom).app E) :=
    ⟨(pre e.inv).app E, by rw [← NatTrans.comp_app, ← pre_map, e.inv_hom_id, pre_id]; rfl,
      by rw [← NatTrans.comp_app, ← pre_map, e.hom_inv_id, pre_id]; rfl⟩
  rw [h, rightMappingSpace.map_comp]
  infer_instance

end SSet

end
