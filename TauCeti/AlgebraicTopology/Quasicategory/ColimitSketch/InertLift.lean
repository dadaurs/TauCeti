/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.CoCartesian
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Unary
import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory

/-!
# CoCartesian lifts of inert maps in the simplicial category of multilinear functors

The projection from the simplicial nerve of `MultilinearOperators K P` to the nerve of the category
of finite pointed sets has coCartesian lifts of all inert maps: the lift of an inert map omits the
terms of a sequence that are sent to the base point, and permutes the others. This holds for each
class `P` of quasicategories, also if the tensor products of its members do not exist. In
particular the projection is a categorical fibration.

## Main results

* `SSet.MultilinearOperators.exists_isUniversal_of_isInert`: universal morphisms over inert maps.
* `SSet.MultilinearOperators.exists_isCoCartesian_of_isInert`: coCartesian lifts of inert maps.
* `SSet.MultilinearOperators.categoricalFibration_projection`.

## References

* J. Lurie, *Higher Algebra*, Definition 2.1.1.10 and Notation 4.8.1.2.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  TauCeti SimplicialCategory SimplicialNerve

namespace TauCeti.FinPointed.Hom.IsInert

variable {m n : FinPointed.{u}} {β : m ⟶ n}

/-- Isomorphisms are inert. -/
lemma of_isIso (β : m ⟶ n) [IsIso β] : β.IsInert := by
  have h (x) : (inv β).toFun (β.toFun x) = x := by
    rw [← FinPointed.comp_toFun, IsIso.hom_inv_id, FinPointed.id_toFun]
  have h' (x) : β.toFun ((inv β).toFun x) = x := by
    rw [← FinPointed.comp_toFun, IsIso.inv_hom_id, FinPointed.id_toFun]
  exact (FinPointed.Hom.isInert_iff _).2 fun j _ ↦
    ⟨(inv β).toFun j, h' j, fun i hi ↦ (h i).symm.trans (congrArg _ hi)⟩

/-- The fibres of an inert map have at most one element. -/
lemma subsingleton_over (hβ : β.IsInert) (l : Fin n.len) :
    Subsingleton (FinPointed.Hom.Over β l) :=
  ⟨fun i j ↦ Subtype.ext (hβ.eq_of_toFun_succ_eq i.property j.property)⟩

/-- The fibres of an inert map are nonempty. -/
lemma nonempty_over (hβ : β.IsInert) (l : Fin n.len) : Nonempty (FinPointed.Hom.Over β l) := by
  obtain ⟨i, hi, -⟩ := hβ.existsUnique (Fin.succ_ne_zero l)
  obtain ⟨j, rfl⟩ := FinPointed.exists_eq_succ_of_toFun_ne_zero (g := β)
    (hi ▸ Fin.succ_ne_zero l)
  exact ⟨⟨j, hi⟩⟩

end TauCeti.FinPointed.Hom.IsInert

namespace SSet.MultilinearOperators

variable {ι : Type w'} {K : ι → SSet.{u}} {P : SSet.{u} → Prop}

/-- **Universal morphisms over inert maps.** -/
theorem exists_isUniversal_of_isInert (X : MultilinearOperators K P) {n : FinPointed.{u}}
    {β : X.idx ⟶ n} (hβ : β.IsInert) :
    ∃ (A : Fin n.len → SSet.{u}) (hA : ∀ l, P (A l)) (f : X ⟶ ⟨n, A, hA⟩), f.1 = β ∧
      IsUniversal f := by
  let i l := (hβ.nonempty_over l).some
  have := hβ.subsingleton_over
  refine ⟨fun l ↦ X.fam (i l).val, fun l ↦ X.prop _,
    ⟨β, fun l ↦ ⟨projSimplex (fun j : FinPointed.Hom.Over β l ↦ X.fam j.val) (i l) _,
      @projSimplex_mem _ _ (FinPointed.Hom.Over β l) (this l) _ _ _⟩⟩, rfl, fun l ↦ ?_⟩
  have := this l
  exact (congrArg (fun F ↦ ColimitSketch.IsLocalEquivalence F) (ihomObj₀Equiv_projSimplex _ _)).mpr
    (isLocalEquivalence_proj (fun j : FinPointed.Hom.Over β l ↦ X.fam j.val) (i l) K)

/-- **CoCartesian lifts of inert maps.** -/
theorem exists_isCoCartesian_of_isInert [IsColimitClass K P] (X : MultilinearOperators K P)
    {n : FinPointed.{u + 1}}
    {β : (toFinPointed K P).obj X ⟶ n} (hβ : β.IsInert) :
    ∃ (y : (SimplicialNerve (MultilinearOperators K P)) _⦋0⦌) (g : Edge ((vertexEquiv _).symm X) y),
      g.IsCoCartesian (projection (toFinPointed K P)) ∧
        (projection (toFinPointed K P)).app _ g.edge = (nerve.edgeMk β).edge := by
  obtain ⟨A, hA, f, hf, hf'⟩ := exists_isUniversal_of_isInert X (n := .mk n.len)
    (β := .mk β.toFun β.map_zero)
    ((FinPointed.Hom.isInert_iff _).2 ((FinPointed.Hom.isInert_iff β).1 hβ))
  refine ⟨_, edgeMk f, isCoCartesian_edgeMk f hf', (projection_app_edgeMk_edge _ f).trans ?_⟩
  have h : (toFinPointed K P).map f = (β : _ ⟶ FinPointed.mk.{u + 1} n.len) := by
    ext x
    exact congrArg (fun γ : X.idx ⟶ FinPointed.mk n.len ↦ (γ.toFun x).val) hf
  exact congrArg (fun γ : (toFinPointed K P).obj X ⟶ FinPointed.mk.{u + 1} n.len ↦
    (nerve.edgeMk γ).edge) h

/-- **The projection is a categorical fibration.** -/
instance categoricalFibration_projection [IsColimitClass K P] :
    CategoricalFibration (projection (toFinPointed K P)) where
  mem := mem_innerFibrations _
  exists_isEquivalence_lift x y e he := by
    obtain ⟨X, rfl⟩ := (vertexEquiv _).symm.surjective x
    obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective y
    have h := projection_app_vertexEquiv_symm (toFinPointed K P) X
    obtain ⟨β, hβ⟩ := nerve.edgeMk_surjective (e.ofEq h rfl)
    have hβ' : (nerve.edgeMk β).edge = e.edge :=
      (congrArg Edge.edge hβ).trans (Edge.ofEq_edge e h rfl)
    have : IsIso β := (nerve.isEquivalence_edgeMk_iff β).1
      ((Edge.isEquivalence_iff_of_edge_eq hβ').2 he)
    obtain ⟨y, g, hg, hg'⟩ := exists_isCoCartesian_of_isInert X (β := β)
      (FinPointed.Hom.IsInert.of_isIso β)
    refine ⟨y, g, ?_, hg'.trans hβ'⟩
    exact (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map g _).2
      ⟨hg, (Edge.isEquivalence_iff_of_edge_eq ((Edge.map_edge _ _).trans (hg'.trans hβ'))).2 he⟩

end SSet.MultilinearOperators

end
