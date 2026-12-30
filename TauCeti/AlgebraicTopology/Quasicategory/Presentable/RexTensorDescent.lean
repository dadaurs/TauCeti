/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.TensorFamily
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensor
public import TauCeti.AlgebraicTopology.SimplicialSet.CategoryOfSimplices
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.HeteroMap
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
import TauCeti.AlgebraicTopology.Quasicategory.Localization.LastVertex
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensorAlgebra
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensorFamily

/-!
# Families of symmetric monoidal `∞`-categories as functors to commutative algebras

Let `S` be an `∞`-category and let `p : X ⟶ N(Fin_*) × S` be a family of symmetric monoidal
`∞`-categories, whose members are essentially small and have `κ`-small colimits, and whose tensor
products and transition functors preserve `κ`-small colimits. We construct a functor from `S` to
the `∞`-category of commutative algebras in `Rex_κ`.

The nerve of the category of simplices of `S` maps to `S` by the last vertex map, and `S` is its
localization at the edges that preserve last vertices. The strict model of the restriction of `p`
to this nerve is a functor to simplicial sets, which has an associated functor to commutative
algebras. The latter inverts the edges that preserve last vertices, so it descends to `S`.

## Main definitions

* `SSet.SimplexIndex S`: the category of simplices of `S`.
* `SSet.SimplexIndex.lastVertex S`: the last vertex map.
* `SSet.IsTensorFamily.IsClassifiedBy`: the functors to commutative algebras that classify `p`.

## Main results

* `SSet.IsTensorFamily.exists_isClassifiedBy`

## References

* J. Lurie, *Higher Topos Theory*, §3.2 and Proposition 4.2.3.14.
* J. Lurie, *Higher Algebra*, Remark 2.4.2.6 and §4.8.1.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III.
-/

public section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SimplicialCategory SimplicialNerve SSet.InfinityOperad

namespace SSet

open QCat TauCeti.SSet

attribute [local instance] uliftCategory

/-- The category of simplices of `S`, with its morphisms in the universe of its objects. -/
abbrev SimplexIndex (S : SSet.{u}) : Type u := ULiftHom.{u} S.Elementsᵒᵖ

namespace SimplexIndex

variable (S : SSet.{u})

/-- The last vertex map on the category of simplices. -/
@[expose]
def lastVertex : nerve (SimplexIndex S) ⟶ S :=
  nerveMapHetero.{u, 0, u} (ULiftHom.down : SimplexIndex S ⥤ S.Elementsᵒᵖ) ≫ lastVertexMap.app S

/-- The comparison of the categories of simplices of `S` and of its universe lift. -/
@[expose]
def ofULift : SimplexIndex (uliftFunctor.{u + 1}.obj S) ⥤ ULift.{u + 1} (SimplexIndex S) where
  obj x := .up (ULiftHom.up.obj (op (S.elementsMk _ x.objDown.unop.val.down)))
  map f := (ULift.up (Quiver.Hom.op ⟨f.down.unop.hom, by
    exact congrArg ULift.down f.down.unop.map_val⟩) :
      ULiftHom.up.obj (op (S.elementsMk _ _)) ⟶ ULiftHom.up.obj (op (S.elementsMk _ _)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The categories of simplices of `S` and of its universe lift are equivalent. -/
@[expose]
def ofULiftEquivalence :
    SimplexIndex (uliftFunctor.{u + 1}.obj S) ≌ ULift.{u + 1} (SimplexIndex S) where
  functor := ofULift S
  inverse :=
    { obj x := ULiftHom.up.obj (op ((uliftFunctor.{u + 1}.obj S).elementsMk _
        (.up x.down.objDown.unop.val)))
      map f := (ULift.up (Quiver.Hom.op ⟨f.down.unop.hom, by
        exact congrArg ULift.up f.down.unop.map_val⟩) :
          ULiftHom.up.obj (op ((uliftFunctor.{u + 1}.obj S).elementsMk _ _)) ⟶
            ULiftHom.up.obj (op ((uliftFunctor.{u + 1}.obj S).elementsMk _ _)))
      map_id _ := rfl
      map_comp _ _ := rfl }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- An edge of the category of simplices that preserves last vertices lies over a degenerate edge.
-/
lemma edgeMk_map_lastVertex_mem_degenerate {x y : SimplexIndex S} (f : x ⟶ y)
    (hf : TauCeti.SimplexCategory.preservesTop f.down.unop.hom.unop) :
    ((nerve.edgeMk f).map (lastVertex S)).edge ∈ S.degenerate 1 := by
  refine Set.mem_of_eq_of_mem ?_ (lastVertexMap_app_mem_degenerate
    ((mk₁_mem_lastVertexEdges_iff (S := S) f.down).2 hf))
  refine (Edge.map_edge _ _).trans (congrArg ((lastVertexMap.app S).app _) ?_)
  exact (Edge.map_edge _ _).symm.trans (nerve.edgeMk_map_nerveMapHetero_edge _ f)

/-- Restrictions along the last vertex map invert the maps that preserve last vertices. -/
lemma isEquivalence_map_lastVertex_comp {D : SSet.{u}} [Quasicategory D] (Φ : S ⟶ D)
    {x y : SimplexIndex S} (f : x ⟶ y)
    (hf : TauCeti.SimplexCategory.preservesTop f.down.unop.hom.unop) :
    ((nerve.edgeMk f).map (lastVertex S ≫ Φ)).IsEquivalence := by
  obtain ⟨v, hv⟩ : ∃ v, S.σ 0 v = ((nerve.edgeMk f).map (lastVertex S)).edge := by
    simpa [SSet.degenerate_eq_iUnion_range_σ] using edgeMk_map_lastVertex_mem_degenerate S f hf
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id (Φ.app _ v))
  exact (SSet.σ_naturality_apply Φ 0 v).symm.trans (congrArg (Φ.app _) hv)

/-- **Descent along the last vertex map.** A functor on the category of simplices of `S` which
inverts the maps that preserve last vertices comes from a functor on `S`. -/
theorem exists_equivalentFunctors_lastVertex_comp {D : SSet.{u}} [Quasicategory D]
    (Φ : nerve (SimplexIndex S) ⟶ D)
    (h : ∀ {x y : SimplexIndex S} (f : x ⟶ y),
      TauCeti.SimplexCategory.preservesTop f.down.unop.hom.unop →
        ((nerve.edgeMk f).map Φ).IsEquivalence) :
    ∃ Ψ : S ⟶ D, EquivalentFunctors (lastVertex S ≫ Ψ) Φ := by
  let U := nerveMapHetero.{0, u, u} (ULiftHom.up : S.Elementsᵒᵖ ⥤ SimplexIndex S)
  obtain ⟨Ψ, e, he⟩ := (isLocalization_lastVertexMap S).exists_factorization_up_to_equivalence
    (U ≫ Φ) fun w hw ↦ by
      obtain ⟨x, y, g, rfl⟩ := ComposableArrows.mk₁_surjective w
      refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
        (h (ULiftHom.up.map g) ((mk₁_mem_lastVertexEdges_iff g).1 hw))
      refine Eq.trans ?_ (Edge.map_edge _ _).symm
      refine (Edge.map_edge _ _).trans (congrArg (Φ.app _) ?_)
      exact (nerve.edgeMk_map_nerveMapHetero_edge _ g).symm.trans (Edge.map_edge _ _)
  refine ⟨Ψ, ?_⟩
  let D := nerveMapHetero.{u, 0, u} (ULiftHom.down : SimplexIndex S ⥤ _)
  have hD : D ≫ U = 𝟙 _ := (nerveMapHetero_comp_nerveMapHetero.{u, 0, u} _ _)
  have h := (EquivalentFunctors.iff_exists_edge.2 ⟨e, he⟩).comp_left D
  exact (EquivalentFunctors.of_eq (Category.assoc _ _ _)).trans (h.trans (.of_eq
    ((Category.assoc D U Φ).symm.trans ((congrArg (· ≫ Φ) hD).trans (Category.id_comp Φ)))))

end SimplexIndex

namespace IsTensorFamily

variable {κ : Cardinal.{w}} {X S : SSet.{max w u}} [Quasicategory S]
  {p : X ⟶ nerve FinPointed.{max w u} ⊗ S} [CoCartesianFibration p]
  (hp : IsTensorFamily (RexTensor.shape.{w, u} κ) p)
  (hC : ∀ s : S _⦋0⦌, IsRexObject κ
    ⟨fiber p ((FinPointed.mk.{max w u} 1).vertex, s), inferInstance⟩)

include hC in
/-- The underlying quasicategories of the strict model are essentially small. -/
lemma isRexObject_familyModel (t : SimplexIndex S) : IsRexObject κ
    ⟨(familyModel p (SimplexIndex.lastVertex S)).obj (.mk 1, t), inferInstance⟩ := by
  have key (x : (nerve FinPointed.{max w u} ⊗ S : SSet) _⦋0⦌)
      (hx : x.1 = (FinPointed.mk 1).vertex) : IsRexObject κ ⟨fiber p x, inferInstance⟩ := by
    obtain ⟨_, s⟩ := x
    obtain rfl := hx
    exact hC s
  let φ := (nerve.prodIso FinPointed.{max w u} (SimplexIndex S)).hom ≫
    nerve FinPointed.{max w u} ◁ SimplexIndex.lastVertex S
  have hφ : φ ≫ fst _ _ = nerveMap (CategoryTheory.Prod.fst _ _) := by
    rw [Category.assoc, whiskerLeft_fst, nerve.prodIso_hom_fst]
  let l : FinPointed.{max w u} × SimplexIndex S := (.mk 1, t)
  have he : IsCategoricalEquivalence (X := ⟨(strictModelAlong p φ).obj l, inferInstance⟩)
      (Y := ⟨fiber p (φ.app _ (nerveEquiv.symm l)), inferInstance⟩)
        (ObjectProperty.homMk (strictModelAlong.eval p φ l)) :=
    .of_rlp_monomorphisms (strictModelAlong.rlp_eval p φ l)
  exact .of_isCategoricalEquivalence he (key _
    ((congrArg (fun k ↦ k.app (op ⦋0⦌) (nerveEquiv.symm l)) hφ).trans
      (nerveMap_app_nerveEquiv_symm _ _)))

/-- A functor from `S` to the `∞`-category of commutative algebras in `Rex_κ` *classifies* the
family `p` if its restriction to the category of simplices of `S` is associated with the strict
model of `p`. -/
def IsClassifiedBy (Ψ : uliftFunctor.{max w u + 1}.obj S ⟶
    commAlgebras (RexTensor.proj.{w, u} κ)) : Prop :=
  ∃ Φ : nerve (SimplexIndex (uliftFunctor.{max w u + 1}.obj S)) ⟶
      commAlgebras (RexTensor.proj.{w, u} κ),
    (hp.isMultilinearFamily (SimplexIndex.lastVertex S)).IsAssociated
      (P := RexTensor.objects.{w, u} κ) (fun t ↦ ⟨inferInstance, isRexObject_familyModel hC t⟩)
        (SimplexIndex.ofULift S) Φ ∧
      EquivalentFunctors (SimplexIndex.lastVertex _ ≫ Ψ) Φ

/-- **Straightening of families of symmetric monoidal `∞`-categories.** -/
theorem exists_isClassifiedBy (hκ : Cardinal.aleph0 < κ) :
    ∃ Ψ, hp.IsClassifiedBy hC Ψ := by
  have := RexTensor.symmetricMonoidal.{w, u} hκ
  have : CoCartesianFibration (RexTensor.proj.{w, u} κ) :=
    SymmetricMonoidal.toCoCartesianFibration
  obtain ⟨Φ, -, -, -, -, hΦ⟩ :=
    (hp.isMultilinearFamily (SimplexIndex.lastVertex S)).exists_isAssociated
      (P := RexTensor.objects.{w, u} κ) (fun t ↦ ⟨inferInstance, isRexObject_familyModel hC t⟩)
      (fun t ↦
        have := (isRexObject_familyModel hC t).hasCardinalSmallColimits
        HasCardinalSmallColimits.exists_isInitialVertex.{u, w}
          ((familyModel p (SimplexIndex.lastVertex S)).obj (.mk 1, t)) hκ.le)
      (hp.isSegalDiagram _) (SimplexIndex.ofULift S)
  obtain ⟨Ψ, hΨ⟩ := SimplexIndex.exists_equivalentFunctors_lastVertex_comp _ Φ fun g hg ↦
    RexTensor.isEquivalence_map_of_isAssociated hκ (hC := isRexObject_familyModel hC)
      (hp.isSegalDiagram _) hΦ g (familyModel.isCategoricalEquivalence_transition _ _ _
        (SimplexIndex.edgeMk_map_lastVertex_mem_degenerate S _ hg))
  exact ⟨Ψ, Φ, hΦ, hΨ⟩

end IsTensorFamily

end SSet

end
