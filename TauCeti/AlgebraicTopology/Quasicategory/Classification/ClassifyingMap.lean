/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.UniversalFamily
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.AssociatedAlgebra
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.DiagramEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Family
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FamilyEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentableTensorInclusion
import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.AssociationTransport
import TauCeti.AlgebraicTopology.Quasicategory.StrictModel.Factorization

/-!
# Classifying maps of strict families

Let `κ` be an uncountable regular cardinal. A strict family of `κ`-presentable symmetric monoidal
quasicategories over the simplices of `K`, whose tensor products and transition functors preserve
`κ`-compact objects, is classified by a functor from `K` to `CAlg(Pr^L_κ)`, and this functor is
unique up to equivalence.

## Main results

* `SSet.PresentableFamily.exists_classifyingMap`: existence.
* `SSet.PresentableFamily.IsClassifiedBy.equivalentFunctors`: uniqueness.

## References

* J. Lurie, *Higher Algebra*, Remark 2.4.2.6 and §4.8.1.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III.
-/

public section

universe w' u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SimplicialCategory SimplicialNerve SSet.InfinityOperad

namespace SSet

open QCat MultilinearOperators CopresheafDiagram TauCeti.SSet

open scoped Prod

/-- Functors out of a simplicial set are determined by their composites with the last vertex map
on the category of simplices. -/
theorem SimplexIndex.equivalentFunctors_of_lastVertex_comp {S D : SSet.{u}} [Quasicategory D]
    {Ψ Ψ' : S ⟶ D} (h : EquivalentFunctors (lastVertex S ≫ Ψ) (lastVertex S ≫ Ψ')) :
    EquivalentFunctors Ψ Ψ' := by
  let U := nerveMapHetero.{0, u, u} (ULiftHom.up : S.Elementsᵒᵖ ⥤ SimplexIndex S)
  have hU' : U ≫ nerveMapHetero.{u, 0, u} (ULiftHom.down : SimplexIndex S ⥤ _) = 𝟙 _ :=
    nerveMapHetero_comp_nerveMapHetero.{0, u, u} _ _
  have hU (Ψ : S ⟶ D) : U ≫ lastVertex S ≫ Ψ = lastVertexMap.app S ≫ Ψ :=
    congrArg (· ≫ lastVertexMap.app S ≫ Ψ) hU'
  have h' := h.comp_left U
  rw [hU, hU] at h'
  exact .of_lastVertexMap_comp h'

section

attribute [local instance] uliftCategory

/-- A functor to commutative algebras is associated with a family if its diagram is equivalent to
that of an associated functor. -/
theorem IsMultilinearFamily.IsAssociated.congr {ι : Type w'} {K : ι → SSet.{u}}
    {P : SSet.{u} → Prop} [IsColimitClass K P] {T : Type u} [SmallCategory T]
    {M : FinPointed.{u} × T ⥤ SSet.{u}} [∀ l, Quasicategory (M.obj l)]
    {T' : Type (u + 1)} [SmallCategory T'] {hM : IsMultilinearFamily K M}
    {hP : ∀ t, P (M.obj (.mk 1, t))} {E : T' ⥤ ULift.{u + 1} T}
    {Φ Φ' : nerve T' ⟶ commAlgebras (projection (toFinPointed K P))} (hΦ : hM.IsAssociated hP E Φ)
    (h : EquivalentFunctors (commAlgebras.toDiagram Φ) (commAlgebras.toDiagram Φ')) :
    hM.IsAssociated hP E Φ' := by
  have := hM.isMultilinear.kanComplex_diagram (P := P)
  unfold IsAssociated MultilinearDiagram.IsMultilinear.IsAssociated at hΦ ⊢
  exact Cograph.Corepresents.congr this hΦ h

end

namespace PresentableFamily

attribute [local instance] uliftCategory

variable {κ : Cardinal.{w}} {K : SSet.{w + 1}} (S : PresentableFamily κ K)

/-- The members of a presentable family have initial objects. -/
lemma exists_isInitialVertex (t : SimplexIndex K) :
    ∃ a, (S.functor.obj (.mk 1, t)).IsInitialVertex a := by
  obtain ⟨_, h⟩ := S.presentable t
  have := h.2
  exact HasColimitsOfSize.exists_isInitialVertex.{w}

/-- The tensor products and the transition functors of the family preserve `κ`-compact objects. -/
@[expose]
def PreservesCompactObjects : Prop :=
  MultilinearDiagram.PreservesCompactTuples.{w, w + 1} κ (monoidFamily S.functor)

variable (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)

/-- The functor on commutative algebras given by Gabriel–Ulmer duality, on diagrams. -/
private lemma toDiagram_comp_map {T : Type (w + 2)} [SmallCategory T]
    (Φ : nerve T ⟶ commAlgebras (RexTensor.proj.{w, w + 1} κ)) :
    commAlgebras.toDiagram (Φ ≫ functors.map (𝟙 _) (PresentableTensor.quasiInverse hκ hκ')) =
      commAlgebras.toDiagram Φ ≫ (PresentableTensor.quasiInverse hκ hκ').hom := by
  rw [commAlgebras.toDiagram_def, commAlgebras.toDiagram_def, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (functors.homEquiv_comp_map_ι_coe _ _ _)

/-- **Strict families have classifying maps.** -/
theorem exists_classifyingMap (hS : S.PreservesCompactObjects) :
    ∃ Ψ : uliftFunctor.{w + 2}.obj K ⟶ commAlgebras (RexTensor.proj.{w, w + 1} κ),
      S.IsClassifiedBy (Ψ ≫ functors.map (𝟙 _) (PresentableTensor.quasiInverse hκ hκ')) := by
  have := RexTensor.symmetricMonoidal.{w, w + 1} hκ'
  let p := projection (toFinPointed smallShape.{w, w + 1} (PresentableTensor.objects.{w, w + 1} κ))
  obtain ⟨Φ, -, -, -, -, hΦ⟩ := S.isMultilinearFamily.exists_isAssociated S.presentable
    S.exists_isInitialVertex S.isSegalDiagram (SimplexIndex.ofULift K)
  have hp : commAlgebras.toDiagram Φ ≫ p = nerveMap.{w + 2, w + 2} (CategoryTheory.Prod.fst _ _) :=
    commAlgebras.toDiagram_comp Φ
  obtain ⟨b, hb⟩ := MultilinearDiagram.IsMultilinear.IsAssociated.exists_comp_ι_eq
    (M := monoidFamily S.functor) (fun l ↦ S.isSegalDiagram l.2 l.1) hS hΦ
  have hb' : (b ≫ PresentableTensor.toRexTensor κ) ≫ RexTensor.proj κ =
      nerveMap.{w + 2, w + 2} (CategoryTheory.Prod.fst _ _) := by
    rw [Category.assoc, PresentableTensor.toRexTensor_proj]
    refine Eq.trans ?_ hp
    rw [← hb, Category.assoc]
  obtain ⟨Φ', hΦ'⟩ := commAlgebras.exists_toDiagram_eq (q := RexTensor.proj.{w, w + 1} κ)
    (s := b ≫ PresentableTensor.toRexTensor κ) hb' fun t x y e he ↦ by
        have hb'' : nerveMap.{w + 2, w + 2} (CategoryTheory.Prod.sectL _ t) ≫
            (b ≫ PresentableTensor.toRexTensor κ) ≫ RexTensor.proj κ = 𝟙 _ := by
          rw [hb']
          rfl
        let e' := e.map (nerveMap (CategoryTheory.Prod.sectL _ t) ≫ b)
        refine PresentableTensor.isCoCartesian_map_toRexTensor e' ?_ ?_
        · have h : (e'.map (PresentableTensor.proj κ)).edge = e.edge := by
            rw [Edge.map_edge, Edge.map_edge]
            refine Eq.trans ?_ (congrArg (fun f ↦ f.app (op ⦋1⦌) e.edge) hb'')
            rw [← PresentableTensor.toRexTensor_proj]
            rfl
          rw [h]
          exact he
        · refine .of_edge_eq ((mem_commAlgebras_obj₀_iff _).1
            (Φ.app (op ⦋0⦌) (nerveEquiv.symm t)).property e he) ?_
          have h := commAlgebras.nerveMap_sectL_toDiagram Φ t
          rw [← hb] at h
          rw [Edge.map_edge, Edge.map_edge, Edge.map_edge]
          exact congrArg (fun f ↦ f.app (op ⦋1⦌) e.edge) h.symm
  have h₁ : EquivalentFunctors
      (commAlgebras.toDiagram Φ' ≫ (PresentableTensor.quasiInverse hκ hκ').hom)
      (commAlgebras.toDiagram Φ) := by
    obtain ⟨s, hs, hs'⟩ := PresentableTensor.exists_quasiInverse_hom_eq hκ hκ'
    have h : EquivalentFunctors (PresentableTensor.toRexTensor κ ≫ s) (𝟙 _) :=
      .of_comp_right (PresentableTensor.isCategoricalEquivalence_toRexTensor hκ hκ')
        (hs'.comp_left (PresentableTensor.toRexTensor κ))
    rw [hΦ', hs, ← hb]
    exact (h.comp_left b).comp_right (PresentableTensor.ι κ)
  obtain ⟨Ψ, hΨ⟩ := SimplexIndex.exists_equivalentFunctors_lastVertex_comp _ Φ' fun {t t'} f hf ↦ by
    refine commAlgebras.isEquivalence_map_of_toDiagram f ?_
    have h := hΦ.isEquivalence_map_toDiagram (cardinalPresentableObjects.{w, w + 1} κ)
      preservesSmallColimits.{w, w + 1} S.exists_isInitialVertex S.isSegalDiagram f
        (S.isCategoricalEquivalence_transition _ hf)
    have h' : ((nerve.edgeMk (𝟙 (FinPointed.mk.{w + 2} 1) ×ₘ f)).map b).IsEquivalence :=
      PresentableTensor.isEquivalence_of_map_ι hκ hκ' (by
        refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 h
        refine (Edge.map_edge _ _).trans (.trans ?_ ((Edge.map_edge _ _).trans
          (congrArg ((PresentableTensor.ι κ).app _) (Edge.map_edge _ _))).symm)
        exact congrArg (fun k ↦ k.app (op ⦋1⦌)
          (nerve.edgeMk (𝟙 (FinPointed.mk.{w + 2} 1) ×ₘ f)).edge) hb.symm)
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (h'.map (PresentableTensor.toRexTensor κ))
    refine ((Edge.map_edge _ _).trans (congrArg ((PresentableTensor.toRexTensor κ).app _)
      (Edge.map_edge _ _))).trans (.trans ?_ (Edge.map_edge _ _).symm)
    exact congrArg (fun k ↦ k.app (op ⦋1⦌)
      (nerve.edgeMk (𝟙 (FinPointed.mk.{w + 2} 1) ×ₘ f)).edge) hΦ'.symm
  have h₂ := (hΨ.symm.comp_right (functors.map (𝟙 _)
    (PresentableTensor.quasiInverse hκ hκ'))).toDiagram
  rw [toDiagram_comp_map] at h₂
  exact ⟨Ψ, hΦ.congr (h₁.symm.trans h₂)⟩

variable {S hκ hκ'}

/-- **Classifying maps are unique.** -/
theorem IsClassifiedBy.equivalentFunctors
    {Ψ Ψ' : uliftFunctor.{w + 2}.obj K ⟶ commAlgebras (RexTensor.proj.{w, w + 1} κ)}
    (h : S.IsClassifiedBy (Ψ ≫ functors.map (𝟙 _) (PresentableTensor.quasiInverse hκ hκ')))
    (h' : S.IsClassifiedBy (Ψ' ≫ functors.map (𝟙 _) (PresentableTensor.quasiInverse hκ hκ'))) :
    EquivalentFunctors Ψ Ψ' := by
  refine SimplexIndex.equivalentFunctors_of_lastVertex_comp
    (commAlgebras.equivalentFunctors_of_toDiagram ?_)
  have h₁ := Cograph.Corepresents.equivalentFunctors
    S.isMultilinearFamily.isMultilinear.kanComplex_diagram (fun n Y ↦
      S.isMultilinearFamily.isMultilinear.isWeakHomotopyEquivalence_corepMap _ n.down
        (fun _ ↦ (S.exists_isInitialVertex n.down.2).choose_spec)
          (S.isSegalDiagram n.down.2 n.down.1) Y) h h'
  obtain ⟨s, hs, hs'⟩ := PresentableTensor.exists_quasiInverse_hom_eq hκ hκ'
  have h₂ (Ψ : uliftFunctor.{w + 2}.obj K ⟶ commAlgebras (RexTensor.proj.{w, w + 1} κ)) :
      commAlgebras.toDiagram (SimplexIndex.lastVertex _ ≫ Ψ ≫
        functors.map (𝟙 _) (PresentableTensor.quasiInverse hκ hκ')) =
      (commAlgebras.toDiagram (SimplexIndex.lastVertex _ ≫ Ψ) ≫ s) ≫ PresentableTensor.ι κ := by
    rw [← Category.assoc, toDiagram_comp_map, hs, Category.assoc]
  rw [h₂, h₂] at h₁
  have h₃ := (PresentableTensor.equivalentFunctors_of_comp_ι hκ hκ' h₁).comp_right
    (PresentableTensor.toRexTensor κ)
  have h₄ {Z : SSet.{w + 2}} (Φ : Z ⟶ RexTensor.{w, w + 1} κ) :
      EquivalentFunctors ((Φ ≫ s) ≫ PresentableTensor.toRexTensor κ) Φ :=
    hs'.comp_left Φ
  exact (h₄ _).symm.trans (h₃.trans (h₄ _))

end PresentableFamily

end SSet

end
