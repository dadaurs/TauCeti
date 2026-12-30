/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.UniversalFamily
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentableMonoidModel
public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.ModelHomotopy
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidUniqueness
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.AssociatedAlgebra

/-!
# The universal family contains all presentably symmetric monoidal quasicategories

Let `κ` be an uncountable regular cardinal. We show that every `κ`-presentably symmetric monoidal
quasicategory `C` is equivalent to a member of the universal strict family over the small model of
`CAlg(Pr^L_κ)`. So the vertices of this model are the `κ`-presentably symmetric monoidal
quasicategories.

The strict model of `C` has an associated commutative algebra in the `∞`-category of presentable
quasicategories and functors of several variables which preserve small colimits. Its operations
preserve `κ`-compact objects. By Gabriel–Ulmer duality it comes from a commutative algebra in
`Rex_κ`.

## Main results

* `SSet.PresentableMonoidModel.exists_commAlgebra_rexTensor`
* `SSet.UniversalPresentableFamily.exists_levelwiseEquivalent_member`

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III.
-/

public section

universe w v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SimplicialCategory SimplicialNerve SSet.InfinityOperad

namespace SSet

open QCat MultilinearOperators IsMultilinearMonoid

variable {κ : Cardinal.{w}} (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)

/-- **Descent of commutative algebras to `Rex_κ`.** A commutative algebra in the `∞`-category of
all functors of several variables whose underlying functor factors through the functors that
preserve `κ`-compact objects is given by a commutative algebra in `Rex_κ`. -/
theorem PresentableTensor.exists_commAlgebra_rexTensor
    {R : (commAlgebras (projection (toFinPointed smallShape.{w, w + 1}
      (PresentableTensor.objects.{w, w + 1} κ))) : SSet) _⦋0⦌}
    {b : nerve FinPointed.{w + 2} ⟶ PresentableTensor.{w, w + 1} κ}
    (hb : b ≫ PresentableTensor.ι κ = (ihomOver.obj₀Equiv R.val).val) :
    ∃ A : (commAlgebras (RexTensor.proj.{w, w + 1} κ) : SSet) _⦋0⦌,
      EquivalentFunctors ((ihomOver.obj₀Equiv A.val).val ≫ (quasiInverse hκ hκ').hom)
        (ihomOver.obj₀Equiv R.val).val := by
  have hb' : b ≫ proj κ = 𝟙 _ := by
    rw [proj, ← Category.assoc, hb]
    exact (ihomOver.obj₀Equiv R.val).property
  obtain ⟨A, hA⟩ := (ihomOver.obj₀Equiv (p := RexTensor.proj.{w, w + 1} κ)
    (f := 𝟙 _)).surjective ⟨b ≫ toRexTensor κ, by rw [Category.assoc, toRexTensor_proj, hb']⟩
  have hA' : (ihomOver.obj₀Equiv A).val = b ≫ toRexTensor κ := congrArg Subtype.val hA
  refine ⟨⟨A, (mem_commAlgebras_obj₀_iff _).2 fun x y e he ↦ ?_⟩, ?_⟩
  · refine Edge.IsCoCartesian.of_edge_eq
      (isCoCartesian_map_toRexTensor (e.map b) ?_ ?_) ?_
    · have h : ((e.map b).map (proj κ)).edge = e.edge := congrArg (fun k ↦ k.app _ e.edge) hb'
      exact cast (congrArg (fun k : (nerve FinPointed.{w + 2}) _⦋1⦌ ↦
        FinPointed.inert (ComposableArrows.hom k)) h.symm) he
    · refine ((mem_commAlgebras_obj₀_iff _).1 R.property e he).of_edge_eq ?_
      exact (congrArg (fun k ↦ k.app _ e.edge) hb).symm
    · exact (congrArg (fun k ↦ k.app _ e.edge) hA').symm
  · obtain ⟨s, hs, hs'⟩ := exists_quasiInverse_hom_eq hκ hκ'
    have h : EquivalentFunctors ((b ≫ toRexTensor κ) ≫ s) b := by
      refine .of_comp_right (isCategoricalEquivalence_toRexTensor hκ hκ') ?_
      exact (hs'.comp_left (b ≫ toRexTensor κ))
    refine (EquivalentFunctors.of_eq ?_).trans ((h.comp_right (ι κ)).trans (.of_eq hb))
    exact (congrArg₂ (· ≫ ·) hA' hs).trans (Category.assoc _ _ _).symm

namespace UniversalPresentableFamily

variable {hκ hκ'} (S : UniversalPresentableFamily hκ hκ')
  {X : SSet.{max (w + 1) v}} {q : X ⟶ nerve FinPointed.{max (w + 1) v}}

/-- **Every presentably symmetric monoidal quasicategory is a member of the universal family.** The
commutative algebra in `CAlg(Pr^L_κ)` that classifies the member is the associated algebra. -/
theorem exists_levelwiseEquivalent_member (hq : IsCardinalPresentablyMonoidal κ q)
    (L : PresentableMonoidModel.{w, v} κ q) :
    ∃ c : S.base _⦋0⦌, LevelwiseEquivalent (S.member c) L.diagram ∧
      ∃ R, L.IsAssociatedAlgebra hq R ∧ EquivalentFunctors
        ((ihomOver.obj₀Equiv (S.comparison.app _ ⟨c⟩).val).val ≫
          (PresentableTensor.quasiInverse hκ hκ').hom) (ihomOver.obj₀Equiv R.val).val := by
  obtain ⟨R, hR⟩ := L.exists_isAssociatedAlgebra hq
  obtain ⟨b, hb⟩ := IsMultilinearMonoid.IsAssociatedAlgebra.exists_comp_ι_eq
    (L.isSegalDiagram hq) (L.preservesCompactProducts hq) hR
  obtain ⟨A, hA⟩ := PresentableTensor.exists_commAlgebra_rexTensor hκ hκ' hb
  obtain ⟨⟨c⟩, e, he⟩ := S.isCategoricalEquivalence_comparison.exists_isEquivalence A
  have h₀ (B : SSet.{w + 1}) (hB : PresentableTensor.objects.{w, w + 1} κ B) :
      ∃ a, B.IsInitialVertex a := by
    obtain ⟨_, hB⟩ := hB
    have := hB.2
    exact HasColimitsOfSize.exists_isInitialVertex.{w}
  have h := IsMultilinearFamily.IsAssociated.isAssociatedAlgebra_member
    (fun t ↦ h₀ _ (S.family.presentable t)) S.family.isSegalDiagram S.isClassifiedBy
      (SimplexIndex.vertex (K := uliftFunctor.{w + 2}.obj S.base) (.up c))
  have h₂ (A : (commAlgebras (RexTensor.proj.{w, w + 1} κ) : SSet) _⦋0⦌) :
      (ihomOver.obj₀Equiv ((functors.map (𝟙 _) (PresentableTensor.quasiInverse hκ hκ')).app _
        A).val).val = (ihomOver.obj₀Equiv A.val).val ≫
          (PresentableTensor.quasiInverse hκ hκ').hom := by
    have h₂ := congrArg Hom.hom (functors.obj₀Equiv_map_app (p := 𝟙 _)
      (PresentableTensor.quasiInverse hκ hκ') A)
    rwa [functors.obj₀Equiv_apply_hom, Hom.comp_hom, functors.obj₀Equiv_apply_hom] at h₂
  have h₁ := equivalentFunctors_of_isEquivalence
    (he.map (functors.map (𝟙 _) (PresentableTensor.quasiInverse hκ hκ')))
  have h₃ := h₁.trans ((EquivalentFunctors.of_eq (h₂ A)).trans hA)
  refine ⟨c, IsMultilinearMonoid.IsAssociatedAlgebra.levelwiseEquivalent
    (h₀ _ (S.family.presentable _)) (h₀ _ (L.presentable hq)) (S.family.isSegalDiagram _)
      (L.isSegalDiagram hq) h hR ?_, R, hR, (EquivalentFunctors.of_eq (h₂ _).symm).trans h₃⟩
  have hc := congrArg ((S.comparison ≫
    functors.map (𝟙 _) (PresentableTensor.quasiInverse hκ hκ')).app (op ⦋0⦌))
      (SimplexIndex.lastVertex_app_vertex (K := uliftFunctor.{w + 2}.obj S.base) (.up c))
  exact (EquivalentFunctors.of_eq (congrArg (fun z ↦ (ihomOver.obj₀Equiv
    (Subtype.val z)).val) hc)).trans h₃

end UniversalPresentableFamily

end SSet

end
