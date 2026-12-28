/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexStrictColimit
public import TauCeti.AlgebraicTopology.SimplicialNerve.StrictFamily
public import TauCeti.CategoryTheory.WithTerminal.Cocone
import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsColimit

/-!
# Mapping spaces out of small presentations and strict filtered colimits

Let `κ` be an uncountable regular cardinal. A `κ`-filtered diagram of saturated simplicial sets with
marked cocones with a colimit cocone gives a diagram in the quasicategory `SSet.RexCardinal κ` with
a cocone. We show that the mapping spaces from an object with a `κ`-small presentation commute with
this colimit, in the form used in the recognition theorem for `κ`-accessible quasicategories.

## Main results

* `SSet.isWeakHomotopyEquivalence_comma_map_liftDiagram`.

## References

* J. Lurie, *Higher Topos Theory*, §5.4.7.
-/

public section

open CategoryTheory Limits SimplicialCategory SimplicialNerve Simplicial Opposite

universe w u

namespace SSet

variable {κ : Cardinal.{w}} [Fact κ.IsRegular] {ι : Type w} {K : ι → SSet.{max w u}}
  {T : ι → SSet.{w}} (e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{u}.obj (T i))
  (hκ : Cardinal.aleph0 < κ) (hK : IsCardinalShapeFamily κ K)
  {D : Type w} [SmallCategory D] [CategoryTheory.IsCardinalFiltered D κ]

/-- **Mapping spaces out of small presentations commute with strict filtered colimits.** Let `G` be
a `κ`-filtered diagram of saturated simplicial sets with marked cocones, with a cocone that is a
colimit cocone of the underlying simplicial sets. Let `B` be an object of `RexCardinal κ` presented
by a `κ`-small simplicial set with marked cocones. Then the objects of the diagram under `B` are
weakly equivalent to the objects of the cocone under `B`. -/
theorem isWeakHomotopyEquivalence_comma_map_liftDiagram
    (G : WithTerminal D ⥤ (saturated e).FullSubcategory)
    (hG : IsColimit (((saturated e).ι ⋙ Comma.snd _ _).mapCocone (WithTerminal.toCocone G)))
    (A : ShapeMarked fun i ↦ join (K i) Δ[0]) [Small.{w} (Σ n : ℕ, A.right _⦋n⦌)]
    (hA : HasCardinalLT A.right.N κ) (hA' : HasCardinalLT (Σ i, A.Label i) κ)
    {B : QCat.{max w u}} (hB : IsRexObject.{w, max w u} κ B) {k : A.right ⟶ B.obj}
    (hk : IsColimitPresentation K A.relations k) :
    IsWeakHomotopyEquivalence (comma.map
      (i := nerve.joinWithTerminal (AsSmall.{max w u + 1} D) ≫
        nerveToSimplicialNerve (liftDiagram e hκ hK G))
      (b := (vertexEquiv _).symm (rexMk B hB)) (join.inl _ Δ[0]) rfl) := by
  have := isFiltered_of_isCardinalFiltered D κ
  have : IsFiltered (AsSmall.{max w u + 1} D) := .of_equivalence AsSmall.equiv
  have : EssentiallySmall.{max w u} (AsSmall.{max w u + 1} D) :=
    .mk' (AsSmall.equiv.symm.trans (AsSmall.equiv : D ≌ AsSmall.{max w u} D))
  obtain ⟨v, hv, hv'⟩ := hk.exists_isInitialVertex_elements_relationMaps hK hB
  have := hk.leftFibration_elementsπ_relationMaps hK hB
  obtain ⟨h⟩ := nonempty_isColimit_relationMaps e hκ hK _ hG A hA hA'
  rw [← hv']
  exact SimplicialCopresheaf.isWeakHomotopyEquivalence_comma_map _ (liftDiagram e hκ hK G) hv
    (h.whiskerEquivalence AsSmall.equiv.symm) nerve.inl_joinWithTerminal nerve.inr_joinWithTerminal

end SSet
