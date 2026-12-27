/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.LimitCone
public import TauCeti.AlgebraicTopology.Quasicategory.Localization.SmallLocalClass
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Postcomposition
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.LimitCone
import TauCeti.AlgebraicTopology.SimplicialSet.Join.SmallSimplices

/-!
# Presentability of quasicategories of functors that preserve limit cones

Let `K` be an essentially small quasicategory, `D` a presentable quasicategory and `W` a class of
cones in `K` whose shapes are small quasicategories and range over a set up to isomorphism. We show
that the quasicategory `Fun^W(K, D)` of functors `K ⟶ D` which send the cones in `W` to limit cones
is presentable and that its inclusion in `Fun(K, D)` is accessible and has a left adjoint.

For a cone `e : Δ[0] ⋆ J ⟶ K`, restriction along `e` is a functor
`Fun(K, D) ⟶ Fun(Δ[0] ⋆ J, D)` with a left adjoint, and the limit cones in `Fun(Δ[0] ⋆ J, D)` form a
small local class. So the functors which send `e` to a limit cone form a small local class of
`Fun(K, D)`. This property of `e` is invariant under equivalences in `Fun(Δ[0] ⋆ J, K)`, and there
is only a set of equivalence classes of cones of a given shape, since `K` is essentially small.

## Main results

* `SSet.conePreserving.isSmallLocalClass`: the functors that preserve the cones in `W` form a small
  local class of `Fun(K, D)`.
* `SSet.conePreserving.isPresentable`: `Fun^W(K, D)` is presentable.
* `SSet.conePreserving.isAccessibleFunctor_ι` and `SSet.conePreserving.exists_adjunction`: its
  inclusion in `Fun(K, D)` is accessible and has a left adjoint.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.5.4.19 and Section 6.2.2.
-/

public section

open CategoryTheory MonoidalClosed Opposite Simplicial

universe w v

namespace SSet

open QCat

/-- The functors which send a small family of cones with small shapes to limit cones form a small
local class. -/
theorem isSmallLocalClass_forall_isLimitCone {K D : SSet.{w + 1}} [K.Quasicategory]
    [D.Quasicategory] [IsPresentable.{w, w + 1} D] [IsPresentable.{w, w + 1} ((ihom K).obj D)]
    {ι : Type v} [Small.{w} ι] (J : ι → SSet.{w + 1}) [∀ i, (J i).Quasicategory]
    [∀ i, Small.{w} (Σ n : ℕ, (J i) _⦋n⦌)] (e : ∀ i, join Δ[0] (J i) ⟶ K) :
    IsSmallLocalClass.{w} fun F : ((ihom K).obj D) _⦋0⦌ ↦
      ∀ i, IsLimitCone (e i ≫ ihomObj₀Equiv K D F) := by
  refine .forall fun i ↦ ?_
  have := small_sigma_stdSimplex.{w, w + 1} 0
  let A : QCat.{w + 1} := ⟨join Δ[0] (J i), inferInstance⟩
  let B : QCat.{w + 1} := ⟨K, inferInstance⟩
  let E : QCat.{w + 1} := ⟨D, inferInstance⟩
  have : IsPresentable.{w, w + 1} E.obj := ‹_›
  have : IsPresentable.{w, w + 1} (diagrams A.obj E).obj := isPresentable_ihom (join Δ[0] (J i)) D
  have : IsPresentable.{w, w + 1} (diagrams B.obj E).obj := ‹_›
  obtain ⟨L, ⟨adj⟩⟩ := exists_leftAdjoint_precomposition
    (ObjectProperty.homMk (e i) : A ⟶ B) E
  refine Eq.mp (congrArg IsSmallLocalClass.{w} (funext fun F ↦ ?_))
    (IsSmallLocalClass.comap adj (isSmallLocalClass_isLimitCone (J i) D))
  obtain ⟨F, rfl⟩ := (ihomObj₀Equiv _ D).symm.surjective F
  refine congrArg IsLimitCone ?_
  exact (congrArg (ihomObj₀Equiv _ D) (pre_app_app_ihomObj₀Equiv_symm (e i) F)).trans
    ((Equiv.apply_symm_apply _ _).trans (by rw [Equiv.apply_symm_apply]))

namespace conePreserving

variable {K₀ K : QCat.{w + 1}} [Small.{w} (Σ n : ℕ, K₀.obj _⦋n⦌)] {r : K₀ ⟶ K}
  (hr : IsCategoricalEquivalence r) {W : ConeClass K.obj} {ι : Type v} [Small.{w} ι]
  (J : ι → SSet.{w + 1}) [∀ i, (J i).Quasicategory] [∀ i, Small.{w} (Σ n : ℕ, (J i) _⦋n⦌)]
  (hW : ∀ ⦃T : SSet.{w + 1}⦄ (q : T ⟶ K.obj), ∀ e ∈ W q, ∃ i, Nonempty (T ≅ J i))
  (D : SSet.{w + 1}) [D.Quasicategory] [IsPresentable.{w, w + 1} D]

include hr

omit [Small.{w} ι] [∀ i, (J i).Quasicategory] [∀ i, Small.{w} (Σ n : ℕ, (J i) _⦋n⦌)] in
/-- Functors from an essentially small quasicategory to a presentable quasicategory form a
presentable quasicategory. -/
theorem _root_.SSet.isPresentable_ihom_of_isCategoricalEquivalence :
    IsPresentable.{w, w + 1} ((ihom K.obj).obj D) := by
  have : IsPresentable.{w, w + 1} ((ihom K₀.obj).obj D) := isPresentable_ihom K₀.obj D
  exact (hr.pre_app D).isPresentable_iff.2 this

include hW

/-- The functors `K ⟶ D` which send the cones in `W` to limit cones form a small local class of
`Fun(K, D)`. -/
theorem isSmallLocalClass : IsSmallLocalClass.{w} fun F : ((ihom K.obj).obj D) _⦋0⦌ ↦
    PreservesCones W (ihomObj₀Equiv K.obj D F) := by
  have := isPresentable_ihom_of_isCategoricalEquivalence hr D
  have := small_sigma_stdSimplex.{w, w + 1} 0
  have (i : ι) := small_hom.{w} (join Δ[0] (J i)) K₀.obj
  -- The cones in `K₀` whose image in `K` is equivalent to a cone in `W`.
  let P (i : ι) (g : join Δ[0] (J i) ⟶ K₀.obj) : Prop :=
    ∃ (T : SSet.{w + 1}) (q : T ⟶ K.obj) (e : (slice q) _⦋0⦌) (_ : e ∈ W q) (t : J i ≅ T)
      (a : Edge ((ihomObj₀Equiv _ _).symm (g ≫ r.hom))
        ((ihomObj₀Equiv _ _).symm (join.map (𝟙 _) t.hom ≫ (slice.objEquiv e).val))),
      a.IsEquivalence
  let I := Σ i : ι, {g : join Δ[0] (J i) ⟶ K₀.obj // P i g}
  have key := isSmallLocalClass_forall_isLimitCone (K := K.obj) (D := D) (fun x : I ↦ J x.1)
    fun x ↦ x.2.val ≫ r.hom
  refine Eq.mp (congrArg IsSmallLocalClass.{w} (funext fun F ↦ propext ?_)) key
  rw [preservesCones_iff_isLimitCone]
  refine ⟨fun h T q e he ↦ ?_, fun h ⟨i, g, T, q, e, he, t, a, ha⟩ ↦ ?_⟩
  · obtain ⟨i, ⟨t⟩⟩ := hW q e he
    obtain ⟨g, a, ha⟩ := (hr.ihom_map (join Δ[0] (J i))).exists_isEquivalence
      ((ihomObj₀Equiv _ _).symm (join.map (𝟙 _) t.inv ≫ (slice.objEquiv e).val))
    obtain ⟨g, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective g
    have h₀ : ((ihom (join Δ[0] (J i))).map r.hom).app _ ((ihomObj₀Equiv _ _).symm g) =
        (ihomObj₀Equiv _ _).symm (g ≫ r.hom) :=
      (Equiv.eq_symm_apply _).2 (by rw [ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply])
    have ha' := (Edge.isEquivalence_ofEq_iff h₀ rfl).2 ha
    have := h ⟨i, g, T, q, e, he, t.symm, _, ha'⟩
    rw [isLimitCone_comp_iff_of_isEquivalence _ ha', Category.assoc] at this
    exact (isLimitCone_map_comp_iff t.symm _).1 this
  · rw [isLimitCone_comp_iff_of_isEquivalence a ha, Category.assoc]
    exact (isLimitCone_map_comp_iff t _).2 (h q e he)

/-- **The quasicategory `Fun^W(K, D)` is presentable** for `K` essentially small, `D` presentable
and a class `W` of cones with small shapes, of which there is a small set up to isomorphism. -/
theorem isPresentable : IsPresentable.{w, w + 1} (conePreserving W D : SSet) := by
  let C : QCat.{w + 1} := diagrams K.obj ⟨D, inferInstance⟩
  have : IsPresentable.{w, w + 1} C.obj := isPresentable_ihom_of_isCategoricalEquivalence hr D
  exact (isSmallLocalClass hr J hW D).isPresentable (C := C)

/-- The inclusion of `Fun^W(K, D)` in `Fun(K, D)` is accessible. -/
theorem isAccessibleFunctor_ι : IsAccessibleFunctor.{w} (conePreserving W D).ι := by
  let C : QCat.{w + 1} := diagrams K.obj ⟨D, inferInstance⟩
  have : IsPresentable.{w, w + 1} C.obj := isPresentable_ihom_of_isCategoricalEquivalence hr D
  exact (isSmallLocalClass hr J hW D).isAccessibleFunctor_ι (C := C)

/-- The inclusion of `Fun^W(K, D)` in `Fun(K, D)` has a left adjoint, which is the identity on
`Fun^W(K, D)`. -/
theorem exists_adjunction :
    ∃ (L : (⟨(ihom K.obj).obj D, inferInstance⟩ : QCat.{w + 1}) ⟶
        ⟨conePreserving W D, inferInstance⟩)
      (_ : Bicategory.Adjunction L (ObjectProperty.homMk (conePreserving W D).ι)),
      (conePreserving W D).ι ≫ L.hom = 𝟙 _ := by
  let C : QCat.{w + 1} := diagrams K.obj ⟨D, inferInstance⟩
  have : IsPresentable.{w, w + 1} C.obj := isPresentable_ihom_of_isCategoricalEquivalence hr D
  exact (isSmallLocalClass hr J hW D).exists_adjunction (C := C)

end conePreserving

end SSet
