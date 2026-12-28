/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Segal

/-!
# Tensor products and the symmetric monoidal structure

Let `P` be a class of quasicategories with colimits of the shapes `K`. We assume that all finite
products of simplicial sets in `P` admit a local equivalence to a simplicial set in `P`, the
_tensor product_: a functor which preserves colimits in each variable and is universal with this
property. We show that the simplicial nerve of `MultilinearOperators K P` is then a symmetric
monoidal quasicategory, whose underlying quasicategory consists of the quasicategories in `P` and
of the functors preserving colimits of the shapes `K`.

## Main definitions

* `SSet.HasTensors K P`: the existence of tensor products.

## Main results

* `SSet.MultilinearOperators.symmetricMonoidal`.

## References

* J. Lurie, *Higher Algebra*, Proposition 4.8.1.3.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SimplicialCategory SimplicialNerve

namespace SSet

variable {ι : Type w'} (K : ι → SSet.{u}) (P : SSet.{u} → Prop)

/-- Finite products of simplicial sets in `P` have universal multilinear functors to simplicial
sets in `P`. -/
class HasTensors : Prop where
  exists_isLocalEquivalence {J : Type} [Finite J] (A : J → SSet.{u}) (hA : ∀ j, P (A j)) :
    ∃ (T : SSet.{u}) (_ : P T) (k : piObj A ⟶ T), ColimitSketch.IsLocalEquivalence
      (X := .pi fun j ↦ .ofSSet K (A j)) (Y := .ofSSet K T) k

namespace MultilinearOperators

variable {K P} [IsColimitClass K P] [HasTensors K P]

/-- Every map of finite pointed sets from the index of a sequence is the image of a universal
morphism. -/
lemma exists_isUniversal (X : MultilinearOperators K P) {n : FinPointed.{u}} (α : X.idx ⟶ n) :
    ∃ (T : Fin n.len → SSet.{u}) (hT : ∀ l, P (T l)) (f : X ⟶ ⟨n, T, hT⟩), f.1 = α ∧
      IsUniversal f := by
  choose T hT k hk using fun l ↦ HasTensors.exists_isLocalEquivalence (K := K) (P := P)
    (fun i : FinPointed.Hom.Over α l ↦ X.fam i.val) fun i ↦ X.prop i.val
  have hk' (l) : (ColimitSketch.pi fun i : FinPointed.Hom.Over α l ↦
      .ofSSet K (X.fam i.val)).IsContinuous (k l) := by
    have := IsColimitClass.quasicategory K (hT l)
    exact (hk l).isContinuous_comp (IsColimitClass.hasColimitsOfShapes (hT l)) (f := 𝟙 _)
      fun _ _ hφ ↦ hφ
  refine ⟨T, hT, ⟨α, fun l ↦ ⟨(ihomObj₀Equiv _ _).symm (k l),
    (mem_multilinear_obj_zero_iff _).2 ?_⟩⟩, rfl, fun l ↦ ?_⟩
  · exact (congrArg (ColimitSketch.IsContinuous _) (Equiv.apply_symm_apply _ _)).mpr (hk' l)
  · refine (congrArg (ColimitSketch.IsLocalEquivalence
      (X := .pi fun i : FinPointed.Hom.Over α l ↦ .ofSSet K (X.fam i.val))
      (Y := .ofSSet K (T l))) ?_).mpr (hk l)
    exact Equiv.apply_symm_apply _ _

variable (K P) in
/-- **The projection is a coCartesian fibration.** -/
instance coCartesianFibration : CoCartesianFibration (proj K P) where
  toInnerFibration := inferInstance
  exists_isCoCartesian_lift {x t} e := by
    obtain ⟨X, rfl⟩ := (vertexEquiv _).symm.surjective x
    obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective t
    obtain ⟨β, hβ⟩ := nerve.edgeMk_surjective
      (e.ofEq (projection_app_vertexEquiv_symm (toFinPointed K P) X) rfl)
    obtain ⟨T, hT, f, hf, hf'⟩ := exists_isUniversal X (n := .mk n.len) (.mk β.toFun β.map_zero)
    refine ⟨_, SimplicialNerve.edgeMk f, isCoCartesian_edgeMk f hf', ?_⟩
    refine (Edge.map_edge _ _).trans ((projection_app_edgeMk_edge _ f).trans ?_)
    have hβ' : (toFinPointed K P).map f = β :=
      FinPointed.Hom.ext (congrArg (fun α : X.idx ⟶ .mk n.len ↦ α.toFun) hf)
    rw [hβ']
    exact (congrArg Edge.edge hβ).trans (Edge.ofEq_edge _ _ _)

variable (K P) in
/-- **The tensor product.** -/
theorem symmetricMonoidal (PQ : ObjectProperty QCat.{u}) (W : QCat.FunctorProperty.{u})
    [W.IsMultiplicative] [IsLinearPart K P PQ W] : SymmetricMonoidal (proj K P) where
  toCoCartesianFibration := coCartesianFibration K P
  isSegal := isSegal K P PQ W

end MultilinearOperators

end SSet

end
