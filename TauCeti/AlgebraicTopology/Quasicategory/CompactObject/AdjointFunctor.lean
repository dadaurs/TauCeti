/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
public import TauCeti.AlgebraicTopology.SimplicialSet.LeftComma
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Criterion
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Op
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.RightAdjoint
import TauCeti.AlgebraicTopology.Quasicategory.Final.Adjunction
import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.PreservesColimit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.LeftComma
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Functors

/-!
# Left adjoints detected on compact objects

Let `C` be a `κ`-accessible quasicategory with `κ`-small colimits, let `C^κ` be its full subcategory
of `κ`-compact objects, and let `G : C ⟶ D` be a functor to a locally small quasicategory that
preserves `κ`-filtered colimits. If the restriction of `G` to `C^κ` preserves `κ`-small colimits,
then `G` has a right adjoint (`SSet.QCat.exists_adjunction_of_preservesCardinalSmallColimits`). In
particular `G` preserves all colimits which exist in `C`
(`SSet.QCat.preservesColimitsOfSize_of_preservesCardinalSmallColimits`).

By the pointwise criterion for adjoints one has to find a terminal vertex in `C ×_D D_{/d}` for
every vertex `d` of `D`. The quasicategory `C^κ ×_D D_{/d}` has `κ`-small colimits, and hence is
`κ`-filtered, because `C^κ` has `κ`-small colimits and `G` preserves them. It is essentially small,
because `C^κ` is and the mapping spaces of `D` are small. So the claim follows from
`SSet.IsCardinalAccessible.exists_isTerminalVertex_leftComma`.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.3.5.10 and 5.5.1.9.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe w u

namespace SSet

/-- The comma quasicategory `A ×_B B_{/b}` of a map preserving `κ`-small colimits has `κ`-small
colimits. -/
instance leftComma.hasCardinalSmallColimits {A B : SSet.{u}} {κ : Cardinal.{w}} (i : A ⟶ B)
    (b : B _⦋0⦌) [A.HasCardinalSmallColimits κ] [PreservesCardinalSmallColimits i κ] :
    (leftComma i b).HasCardinalSmallColimits κ where
  exists_isColimit K hK p := by
    obtain ⟨c, hc⟩ := HasCardinalSmallColimits.exists_isColimit κ hK (p ≫ leftComma.π i b)
    obtain ⟨c', hc', -⟩ := leftComma.exists_isColimit p c hc
      (PreservesCardinalSmallColimits.isColimit_map κ hK _ hc)
    exact ⟨c', hc'⟩

namespace QCat

variable {C D : QCat.{max w u}} {κ : Cardinal.{w}} [IsCardinalAccessible C.obj κ]
  [C.obj.HasCardinalSmallColimits κ] [IsLocallySmall.{w} D.obj] (G : C ⟶ D)
  [PreservesCardinalFilteredColimits G.hom κ]
  [PreservesCardinalSmallColimits ((C.obj.compactObjects κ).ι ≫ G.hom) κ]

include κ in
/-- **Left adjoints are detected on compact objects.** A functor from a `κ`-accessible quasicategory
with `κ`-small colimits to a locally small quasicategory has a right adjoint if it preserves
`κ`-filtered colimits and its restriction to `κ`-compact objects preserves `κ`-small colimits. -/
theorem exists_adjunction_of_preservesCardinalSmallColimits :
    ∃ R : D ⟶ C, Nonempty (Bicategory.Adjunction G R) := by
  have := IsCardinalAccessible.isLocallySmall (C := C.obj) (κ := κ)
  have := IsCardinalAccessible.essentiallySmall_compactObjects C.obj κ
  have : IsLocallySmall.{w} (C.obj.compactObjects κ : SSet) := by
    rw [compactObjects_eq]
    infer_instance
  suffices h : ∀ d : D.obj.op _⦋0⦌, ∃ z, (comma (opMap G).hom d).IsInitialVertex z by
    obtain ⟨L, ⟨adj⟩⟩ := exists_adjunction_of_forall_isInitialVertex (opMap G) h
    exact exists_adjunction_of_op adj
  intro d
  obtain ⟨d, rfl⟩ := D.obj.opObjEquiv.symm.surjective d
  let S := leftComma ((C.obj.compactObjects κ).ι ≫ G.hom) d
  obtain ⟨L, _, f, hf⟩ := exists_isCategoricalEquivalence_of_essentiallySmall.{w, u} S
  have : S.HasCardinalSmallColimits κ := inferInstance
  have : (uliftFunctor.{u}.obj L).HasCardinalSmallColimits κ := hf.hasCardinalSmallColimits
  have := HasCardinalSmallColimits.isCardinalFiltered (uliftFunctor.{u}.obj L) κ
  have (n : ℕ) : Small.{w} ((uliftFunctor.{u}.obj L) _⦋n⦌) :=
    inferInstanceAs (Small.{w} (ULift.{u} (L _⦋n⦌)))
  obtain ⟨z, hz, -⟩ := IsCardinalAccessible.exists_isTerminalVertex_leftComma G.hom d
    (K := uliftFunctor.{u}.obj L) (κ := κ) hf.isFinal
  exact ⟨_, (isInitialVertex_iff_of_iso (leftComma.opIso G.hom d) _).2
    ((isInitialVertex_op_iff z).2 hz)⟩

include κ in
/-- A functor from a `κ`-accessible quasicategory with `κ`-small colimits to a locally small
quasicategory preserves small colimits if it preserves `κ`-filtered colimits and its restriction to
`κ`-compact objects preserves `κ`-small colimits. -/
theorem preservesColimitsOfSize_of_preservesCardinalSmallColimits :
    PreservesColimitsOfSize.{w, u} G.hom := by
  obtain ⟨R, ⟨adj⟩⟩ := exists_adjunction_of_preservesCardinalSmallColimits (κ := κ) G
  exact adj.leftAdjoint_preservesColimits

end QCat

end SSet
