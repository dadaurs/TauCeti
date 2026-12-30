/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.CoCartesian
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Algebras
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Fiber
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Unary

/-!
# Lifts of inert maps to the category of multilinear functors

Let `X = (X 1, …, X m)` be an object of the simplicial category `MultilinearOperators K P`. An inert
map `α : ⟨m⟩ ⟶ ⟨n⟩` of finite pointed sets has a universal lift with source `X`, whose target is the
sequence of the `X i` such that `α i` is not the base point. This does not require that tensor
products exist in the class `P`. In particular the projection to finite pointed sets is a
categorical fibration.

## Main results

* `SSet.MultilinearOperators.exists_isUniversal_of_isInert`
* `SSet.MultilinearOperators.hasInertCoCartesianLifts_projection`
* `SSet.MultilinearOperators.categoricalFibration_projection`

## References

* J. Lurie, *Higher Algebra*, Definition 2.1.1.10 and Proposition 4.8.1.3.
-/

public section

universe w' u

open CategoryTheory Opposite Simplicial TauCeti SimplicialCategory SimplicialNerve

/-- Isomorphisms of finite pointed sets are inert. -/
lemma TauCeti.FinPointed.inert_of_isIso {m n : FinPointed.{u}} (f : m ⟶ n) [IsIso f] :
    FinPointed.inert f := by
  have h₁ (i) : (inv f).toFun (f.toFun i) = i :=
    congrFun (congrArg FinPointed.Hom.toFun (IsIso.hom_inv_id f)) i
  have h₂ (j) : f.toFun ((inv f).toFun j) = j :=
    congrFun (congrArg FinPointed.Hom.toFun (IsIso.inv_hom_id f)) j
  exact (FinPointed.inert_iff _).2 ((FinPointed.Hom.isInert_iff _).2
    fun j _ ↦ ⟨_, h₂ j, fun i hi ↦ hi ▸ (h₁ i).symm⟩)

namespace SSet.MultilinearOperators

/-- Over an inert map there is one element in each fibre. -/
lemma subsingleton_over_of_isInert {m n : FinPointed.{u}} {α : m ⟶ n} (hα : α.IsInert)
    (j : Fin n.len) : Subsingleton (FinPointed.Hom.Over α j) :=
  ⟨fun i i' ↦ Subtype.ext (hα.eq_of_toFun_succ_eq i.property i'.property)⟩

lemma nonempty_over_of_isInert {m n : FinPointed.{u}} {α : m ⟶ n} (hα : α.IsInert)
    (j : Fin n.len) : Nonempty (FinPointed.Hom.Over α j) := by
  obtain ⟨i, hi, -⟩ := hα.existsUnique (Fin.succ_ne_zero j)
  obtain ⟨i, rfl⟩ := FinPointed.exists_eq_succ_of_toFun_ne_zero (g := α)
    (hi ▸ Fin.succ_ne_zero j)
  exact ⟨⟨i, hi⟩⟩

variable {ι : Type w'} {K : ι → SSet.{u}} {P : SSet.{u} → Prop}

/-- **Universal lifts of inert maps.** -/
theorem exists_isUniversal_of_isInert (X : MultilinearOperators K P) {n : FinPointed.{u}}
    (α : X.idx ⟶ n) (hα : α.IsInert) :
    ∃ (T : Fin n.len → SSet.{u}) (hT : ∀ l, P (T l)) (f : X ⟶ ⟨n, T, hT⟩), f.1 = α ∧
      IsUniversal f := by
  let i l := (nonempty_over_of_isInert hα l).some
  have := subsingleton_over_of_isInert hα
  refine ⟨fun l ↦ X.fam (i l).val, fun l ↦ X.prop _, ⟨α, fun l ↦
    ⟨projSimplex (fun j : FinPointed.Hom.Over α l ↦ X.fam j.val) (i l) _,
      projSimplex_mem _ _ _⟩⟩, rfl, fun l ↦ ?_⟩
  exact (congrArg (fun F ↦ ColimitSketch.IsLocalEquivalence F)
    (ihomObj₀Equiv_projSimplex _ _)).mpr
      (isLocalEquivalence_proj (fun j : FinPointed.Hom.Over α l ↦ X.fam j.val) (i l) K)

variable [IsColimitClass K P]

variable (K P) in
/-- Inert maps have coCartesian lifts to the category of multilinear functors. -/
instance hasInertCoCartesianLifts_projection :
    HasInertCoCartesianLifts (projection (toFinPointed K P)) where
  exists_isCoCartesian_lift_of_inert {x t} e he := by
    obtain ⟨X, rfl⟩ := (vertexEquiv _).symm.surjective x
    obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective t
    obtain ⟨β, hβ⟩ := nerve.edgeMk_surjective
      (e.ofEq (projection_app_vertexEquiv_symm (toFinPointed K P) X) rfl)
    have hβe : (nerve.edgeMk β).edge = e.edge :=
      (congrArg Edge.edge hβ).trans (Edge.ofEq_edge _ _ _)
    have he' : β.IsInert := by
      rw [← hβe] at he
      exact (FinPointed.inert_iff _).1 he
    obtain ⟨T, hT, f, hf, hf'⟩ := exists_isUniversal_of_isInert X (n := .mk n.len)
      (.mk β.toFun β.map_zero) ((FinPointed.Hom.isInert_iff _).2
        ((FinPointed.Hom.isInert_iff β).1 he'))
    refine ⟨_, SimplicialNerve.edgeMk f, isCoCartesian_edgeMk f hf', ?_⟩
    refine (Edge.map_edge _ _).trans ((projection_app_edgeMk_edge _ f).trans ?_)
    have hβ' : (toFinPointed K P).map f = β :=
      FinPointed.Hom.ext (congrArg (fun α : X.idx ⟶ .mk n.len ↦ α.toFun) hf)
    rw [hβ']
    exact hβe

variable (K P) in
/-- **The projection to finite pointed sets is a categorical fibration.** -/
instance categoricalFibration_projection :
    CategoricalFibration (projection (toFinPointed K P)) where
  toInnerFibration := inferInstance
  exists_isEquivalence_lift x t e he := by
    obtain ⟨y, f, hf, h⟩ := HasInertCoCartesianLifts.exists_isCoCartesian_lift_of_inert
      (p := projection (toFinPointed K P)) e (by
        generalize (projection (toFinPointed K P)).app _ x = s at e he
        obtain ⟨m, rfl⟩ := nerveEquiv.symm.surjective s
        obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective t
        obtain ⟨β, rfl⟩ := nerve.edgeMk_surjective e
        have := (nerve.isEquivalence_edgeMk_iff β).1 he
        exact FinPointed.inert_of_isIso β)
    exact ⟨y, f, (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map f _).2
      ⟨hf, (Edge.isEquivalence_iff_of_edge_eq h).2 he⟩, h⟩

end SSet.MultilinearOperators

end
