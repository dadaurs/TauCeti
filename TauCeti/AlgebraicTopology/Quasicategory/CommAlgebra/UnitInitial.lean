/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Initial
public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Underlying
public import TauCeti.CategoryTheory.Category.Pointed.SegalUnit
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Nerve
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalBase
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalHom

/-!
# Unit algebras are initial

Let `C` be a symmetric monoidal quasicategory. A commutative algebra `S` in `C` is initial if its
unit map `S(⟨0⟩) ⟶ S(⟨1⟩)` is coCartesian, that is, if its unit map `1 ⟶ S` is an equivalence.

## Main results

* `SSet.algebraFunctors.isInitialVertex_of_isCoCartesian_ofPoint`

## References

* J. Lurie, *Higher Algebra*, Corollary 3.2.1.9.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed

namespace SSet.algebraFunctors

open HomotopyCategory

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} [SymmetricMonoidal q]

/-- **A commutative algebra whose unit map is an equivalence is initial.** -/
theorem isInitialVertex_of_isCoCartesian_ofPoint (S : (algebraFunctors q) _⦋0⦌)
    (hS : (ihomFamily.mapEdge q algebraShape ((markedFamily.ι q _ _).app _ S)
      (nerve.edgeMk ofPoint.{u})).IsCoCartesian q) :
    (algebraFunctors q).IsInitialVertex S := by
  have hq : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have hqS : IsSegal q := SymmetricMonoidal.isSegal
  have hi : InnerFibration q := hq.toInnerFibration
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have : (algebraFunctors q).Quasicategory := inferInstance
  obtain ⟨I, hI, hIm⟩ := algebraFunctors.exists_isInitialVertex q
  obtain ⟨e⟩ := hI.nonempty_edge S
  refine (Edge.IsEquivalence.isInitialVertex_iff (e := e) ?_).1 hI
  refine algebraFunctors.isEquivalence_of_evalAt_one e ?_
  let ψ := e.map (markedFamily.ι q _ _)
  let f := nerve.edgeMk ofPoint.{u}
  have hG : (ihomFamily.mapEdge q algebraShape ((markedFamily.ι q _ _).app _ I)
      f).IsCoCartesian q :=
    (ihomFamily.preservesMarked_iff.1 hIm f (Set.mem_univ _)).of_edge_eq
      (ihomFamily.mapEdge_edge _ _).symm
  have hψ (n : FinPointed.{u}) :
      ((ψ.map (ihomFamily.evalAt q algebraShape n.vertex)).map q).edge =
        (nerve FinPointed.{u}).σ 0 n.vertex :=
    (ihomFamily.map_map_evalAt_edge ψ _).trans rfl
  have h₀ := hqS.isEquivalence_of_map_eq_id _ (hψ (.mk 0))
  have hsq := ihomFamily.homMk_map_evalAt_comp_mapEdge ψ f
  obtain ⟨m, hm⟩ := homMk_surjective (homMk (ψ.map (ihomFamily.evalAt q algebraShape
    (FinPointed.mk 0).vertex)) ≫ homMk (ihomFamily.mapEdge q algebraShape _ f))
  obtain ⟨d⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hm.symm
  obtain ⟨d'⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 (hm.trans hsq).symm
  have h₁ := (hG.right_of_compStruct ((h₀.isCoCartesian q).of_compStruct hS d)
    d').isStronglyCocartesian_homMk ((hψ (.mk 1)).trans (nerve.σ_zero_nerveEquiv_symm _))
  exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2
    (Functor.IsStronglyCocartesian.isIso_of_base_isIso (toBase q)
      (𝟙 (FinPointed.mk.{u} 1)) (homMk (ψ.map (ihomFamily.evalAt q algebraShape
        (FinPointed.mk 1).vertex))))

end SSet.algebraFunctors
