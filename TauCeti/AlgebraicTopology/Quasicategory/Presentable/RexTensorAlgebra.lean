/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidAlgebra
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.TensorColimits
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Algebras
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexPresentation
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensor
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidProduct
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel
import TauCeti.AlgebraicTopology.Quasicategory.SymmetricMonoidal.FullSubcategory

/-!
# Symmetric monoidal quasicategories with colimits as commutative algebras

Let `κ` be an uncountable regular cardinal, and let `q : X ⟶ N(Fin_*)` be a symmetric monoidal
quasicategory whose underlying quasicategory `C` is an object of `RexCardinal κ`. Suppose that the
tensor product of `C` preserves `κ`-small colimits in each variable. We show that `C` underlies a
commutative algebra object of the symmetric monoidal quasicategory `RexTensor κ`, whose operations
are those of `C`.

## Main results

* `SSet.RexTensor.exists_commAlgebra`: the commutative algebra object.

## References

* J. Lurie, *Higher Algebra*, Remark 2.4.2.6 and Proposition 4.8.1.10.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III.
-/

public section

universe u w

open CategoryTheory Opposite Simplicial TauCeti SimplicialCategory SimplicialNerve
  SSet.InfinityOperad

namespace SSet.RexTensor

open HomotopyCategory QCat IsMultilinearMonoid

variable {κ : Cardinal.{w}}

/-- The object of `RexTensor κ` given by an object of `RexCardinal κ`. -/
lemma underlyingIso_hom_app_val {C : QCat.{max w u}} (hC : IsRexObject κ C)
    (hC' : objects.{w, u} κ C.obj) :
    ((underlyingIso.{w, u} κ).hom.app _ ((vertexEquiv _).symm (rexMk C hC))).val =
      (vertexEquiv (MultilinearOperators (shape.{w, u} κ) (objects.{w, u} κ))).symm
        ⟨.mk 1, fun _ ↦ C.obj, fun _ ↦ hC'⟩ := by
  let F := EnrichedFunctor.id SSet (RexSimplicial.{w, max w u} κ)
  have h := MultilinearOperators.simplicialNerveMap_underlyingIso_hom (K := shape.{w, u} κ)
    (P := objects.{w, u} κ) F
  rw [simplicialNerveMap_id, Category.id_comp] at h
  have h' : (underlyingIso.{w, u} κ).hom ≫ (fiber (proj.{w, u} κ) (FinPointed.mk 1).vertex).ι =
      simplicialNerveMap (Power.lift fun _ : Fin 1 ↦ F) ≫
        simplicialNerveMap (MultilinearOperators.embedding (.mk 1)) := by
    refine (congrArg (· ≫ (fiber _ _).ι) h).trans ((Category.assoc _ _ _).trans ?_)
    exact congrArg (_ ≫ ·) (MultilinearOperators.fiberIso_hom_ι (.mk 1))
  refine (congrArg (fun f ↦ f.app _ ((vertexEquiv _).symm (rexMk C hC))) h').trans ?_
  refine (congrArg ((simplicialNerveMap (MultilinearOperators.embedding (.mk 1))).app _)
    (simplicialNerveMap_app_vertexEquiv_symm (Power.lift fun _ : Fin 1 ↦ F) _)).trans ?_
  exact simplicialNerveMap_app_vertexEquiv_symm _ _

/-- **Symmetric monoidal quasicategories with colimits are commutative algebras.** Let `q` be a
symmetric monoidal quasicategory whose underlying quasicategory `C` is an object of `RexCardinal κ`,
and whose tensor product preserves `κ`-small colimits in each variable. There is a commutative
algebra object `R` of `RexTensor κ` with underlying object `C`. The strict model of `q` is a functor
`M` with `M⟨1⟩ ≃ C` and `M⟨n⟩ ≃ M⟨1⟩ⁿ`. The operation of `R` given by a map `β` of finite pointed
sets is represented by `M β`: this holds in particular for the unit and the multiplication. -/
theorem exists_commAlgebra (hκ : Cardinal.aleph0 < κ) {X : SSet.{max w u}}
    (q : X ⟶ nerve FinPointed.{max w u}) [CoCartesianFibration q] (hq : IsSegal q)
    (hC : IsRexObject κ ⟨fiber q (FinPointed.mk 1).vertex, inferInstance⟩)
    (h : PreservesTensorColimits (shape.{w, u} κ) q) :
    ∃ (hM : objects.{w, u} κ ((strictModel q).obj (.mk 1)))
      (R : (commAlgebras (proj.{w, u} κ) : SSet) _⦋0⦌)
      (e : ∀ n : FinPointed.{max w u + 1}, Edge
        ((vertexEquiv _).symm (constantSequence (shape.{w, u} κ) hM (.mk n.len)))
        ((ihomOver.obj₀Equiv R.val).val.app _ n.vertex)),
      Nonempty (mk ((commAlgebras.forget (proj.{w, u} κ)).app _ R) ≅
        mk ((underlyingIso.{w, u} κ).hom.app _ ((vertexEquiv _).symm (rexMk _ hC)))) ∧
      (∀ n, (e n).IsEquivalence) ∧
      ∀ ⦃m n : FinPointed.{max w u + 1}⦄ (β : m ⟶ n)
        (g : constantSequence (shape.{w, u} κ) hM (.mk m.len) ⟶
          constantSequence (shape.{w, u} κ) hM (.mk n.len)),
        Represents (𝟙 ((strictModel q).obj (.mk 1))) hM (.mk β.toFun β.map_zero) g →
          homMk (e m) ≫ homMk ((nerve.edgeMk β).map (ihomOver.obj₀Equiv R.val).val) =
            homMk (edgeMk g) ≫ homMk (e n) := by
  have he := strictModel.isCategoricalEquivalence_eval q (.mk 1)
  have hM : IsRexObject κ ⟨(strictModel q).obj (.mk 1), inferInstance⟩ :=
    .of_isCategoricalEquivalence he hC
  have hM' : objects.{w, u} κ ((strictModel q).obj (.mk 1)) := ⟨inferInstance, hM⟩
  have hS := strictModel.isCategoricalEquivalence_segal q hq
  have := hM.hasCardinalSmallColimits
  -- The initial object.
  obtain ⟨a, ha⟩ : ∃ a, ((strictModel q).obj (.mk 1)).IsInitialVertex a := by
    let Z : SSet.{max w u} := (⊥ : (Δ[0] : SSet.{max w u}).Subcomplex)
    have h₀ : ¬ Z.Nonempty := by simp [Z]
    have : IsEmpty Z.N :=
      ⟨fun x ↦ h₀ ⟨Z.map (SimplexCategory.const ⦋0⦌ _ 0).op x.simplex⟩⟩
    obtain ⟨c, hc⟩ := HasCardinalSmallColimits.exists_isColimit κ
      (hasCardinalLT_of_finite _ κ hκ.le)
        ((isInitialOfNotNonempty h₀).to ((strictModel q).obj (.mk 1)))
    exact ⟨_, (coslice.isColimit_iff_isInitialVertex_π _ h₀ c).1 hc⟩
  have : ((strictModel q).obj (.mk 1)).Quasicategory := inferInstance
  obtain ⟨R, e, he₁, he₂, he₃⟩ :=
    (h.preservesProductColimits.isMultilinearMonoid hS).exists_commAlgebra hM'
      fun m n α l D hD ↦ by
        have := IsColimitClass.quasicategory (shape.{w, u} κ) hD
        exact isWeakHomotopyEquivalence_toMultilinearOver_fiberProjections _ ha (hS n) α l D
  refine ⟨hM', R, e, ?_, he₁, he₃⟩
  -- The underlying object.
  let U := (underlyingIso.{w, u} κ).hom
  let v := (vertexEquiv _).symm (rexMk _ hM)
  let v' := (vertexEquiv _).symm (rexMk _ hC)
  have hq' : IsClosedUnderEquivalences
      (X := (fiber (proj.{w, u} κ) (FinPointed.mk 1).vertex : SSet))
        fun x ↦ Nonempty (mk x ≅ mk (U.app _ v')) :=
    isClosedUnderEquivalences_iff.2 fun x y e he ⟨i⟩ ↦
      ⟨(nonempty_iso_mk_iff.2 ⟨e, he⟩).some.symm ≪≫ i⟩
  have hv := underlyingIso_hom_app_val (κ := κ) hM hM'
  have hy : (proj.{w, u} κ).app _ (U.app _ v).val = (FinPointed.mk 1).vertex :=
    fiber.app_coe_obj₀ _ _
  let f := (e (.mk 1)).ofEq hv.symm rfl
  have hf : f.edge = (e (.mk 1)).edge := Edge.ofEq_edge (e (.mk 1)) hv.symm rfl
  have hz : (proj.{w, u} κ).app _ ((ihomOver.obj₀Equiv R.val).val.app _ (FinPointed.mk 1).vertex) =
      (FinPointed.mk 1).vertex :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (ihomOver.obj₀Equiv R.val).property _) _
  have h₁ : ((Edge.id (U.app _ v).val).map (proj.{w, u} κ)).edge =
      (f.map (proj.{w, u} κ)).edge := by
    refine .trans ?_ ((Edge.map_edge _ _).trans ((congrArg _ hf).trans
      ((Edge.map_edge _ _).symm.trans (he₂ (.mk 1))))).symm
    rw [Edge.map_id, nerve.edgeMk_id]
    exact congrArg (fun x ↦ (Edge.id x).edge) hy
  have key := hq'.prop_of_isCoCartesian ((Edge.isEquivalence_id (U.app _ v).val).isCoCartesian
    (proj.{w, u} κ)) (((he₁ (.mk 1)).isCoCartesian (proj.{w, u} κ)).of_edge_eq hf.symm) h₁ hy hz ?_
  · refine (congrArg (fun x ↦ Nonempty (mk x ≅ mk (U.app _ v'))) (Subtype.ext ?_)).mp key
    exact (fiber.coe_basePoint _ _).trans
      ((commAlgebras.coe_forget_app R).trans
        (congrArg (fun f ↦ f.app _ (FinPointed.mk 1).vertex)
          (functors.obj₀Equiv_apply_hom R))).symm
  · refine (congrArg (fun x ↦ Nonempty (mk x ≅ mk (U.app _ v')))
      (Subtype.ext (fiber.coe_basePoint _ _))).mpr ?_
    exact nonempty_iso_mk_iff.2 ⟨_, (isEquivalence_edgeEquiv_rexCardinal he hM hC).map U⟩

end SSet.RexTensor

end
