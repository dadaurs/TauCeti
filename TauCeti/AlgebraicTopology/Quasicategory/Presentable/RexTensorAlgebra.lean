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

* `SSet.RexTensor.exists_commAlgebra`: the commutative algebra object given by a symmetric monoidal
  quasicategory.
* `SSet.RexTensor.exists_commAlgebra_of_functor`: the commutative algebra object given by a functor
  from finite pointed sets to quasicategories.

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

/-- A quasicategory with `κ`-small colimits has an initial object. -/
lemma _root_.SSet.HasCardinalSmallColimits.exists_isInitialVertex (X : SSet.{max w u})
    [X.HasCardinalSmallColimits κ] (hκ : Cardinal.aleph0 ≤ κ) : ∃ a, X.IsInitialVertex a := by
  let Z : SSet.{max w u} := (⊥ : (Δ[0] : SSet.{max w u}).Subcomplex)
  have h₀ : ¬ Z.Nonempty := by simp [Z]
  have : IsEmpty Z.N :=
    ⟨fun x ↦ h₀ ⟨Z.map (SimplexCategory.const ⦋0⦌ _ 0).op x.simplex⟩⟩
  obtain ⟨c, hc⟩ := HasCardinalSmallColimits.exists_isColimit κ
    (hasCardinalLT_of_finite _ κ hκ) ((isInitialOfNotNonempty h₀).to X)
  exact ⟨_, (coslice.isColimit_iff_isInitialVertex_π _ h₀ c).1 hc⟩

/-- **Homotopy commutative monoids in quasicategories with colimits.** Let `M` be a functor from
finite pointed sets to quasicategories with `M⟨n⟩ ≃ M⟨1⟩ⁿ`. Suppose that `M⟨1⟩` is an object of
`RexCardinal κ` and that multiplication by each object preserves `κ`-small colimits. Then there is a
commutative algebra object `R` of `RexTensor κ` associated with `M`, with underlying object `M⟨1⟩`.
The operation of `R` given by a map `β` of finite pointed sets is represented by `M β`. -/
theorem exists_commAlgebra_of_functor (hκ : Cardinal.aleph0 < κ)
    {M : FinPointed.{max w u} ⥤ SSet.{max w u}} [∀ n, Quasicategory (M.obj n)]
    (hS : ∀ n : FinPointed.{max w u}, IsCategoricalEquivalence (X := ⟨M.obj n, inferInstance⟩)
      (Y := ⟨piObj fun _ : Fin n.len ↦ M.obj (.mk 1), inferInstance⟩)
        (ObjectProperty.homMk (piObj.lift fun i ↦ M.map (FinPointed.ρ i))))
    (hC : IsRexObject κ ⟨M.obj (.mk 1), inferInstance⟩)
    (h : IsMultilinearMonoid (shape.{w, u} κ) M) (hM : objects.{w, u} κ (M.obj (.mk 1))) :
    ∃ (R : (commAlgebras (proj.{w, u} κ) : SSet) _⦋0⦌)
      (e : ∀ n : FinPointed.{max w u + 1}, Edge
        ((vertexEquiv _).symm (constantSequence (shape.{w, u} κ) M hM (.mk n.len)))
        ((ihomOver.obj₀Equiv R.val).val.app _ n.vertex)),
      Nonempty (mk ((commAlgebras.forget (proj.{w, u} κ)).app _ R) ≅
        mk ((underlyingIso.{w, u} κ).hom.app _ ((vertexEquiv _).symm (rexMk _ hC)))) ∧
      (∀ n, (e n).IsEquivalence) ∧
      (∀ ⦃m n : FinPointed.{max w u + 1}⦄ (β : m ⟶ n)
        (g : constantSequence (shape.{w, u} κ) M hM (.mk m.len) ⟶
          constantSequence (shape.{w, u} κ) M hM (.mk n.len)),
        Represents hM (.mk β.toFun β.map_zero) g →
          homMk (e m) ≫ homMk ((nerve.edgeMk β).map (ihomOver.obj₀Equiv R.val).val) =
            homMk (edgeMk g) ≫ homMk (e n)) ∧
      h.IsAssociatedAlgebra hM R := by
  have := hC.hasCardinalSmallColimits
  obtain ⟨a, ha⟩ := HasCardinalSmallColimits.exists_isInitialVertex (M.obj (.mk 1)) hκ.le
  have := hasTensors.{w, u} hκ
  have hcc : CoCartesianFibration (proj.{w, u} κ) :=
    (symmetricMonoidal.{w, u} hκ).toCoCartesianFibration
  obtain ⟨R, e, he₁, he₂, he₃, he₄⟩ := h.exists_commAlgebra hM ha hS
  refine ⟨R, e, ?_, he₁, he₃, he₄⟩
  -- The underlying object.
  let U := (underlyingIso.{w, u} κ).hom
  let v := (vertexEquiv _).symm (rexMk _ hC)
  have hq' : IsClosedUnderEquivalences
      (X := (fiber (proj.{w, u} κ) (FinPointed.mk 1).vertex : SSet))
        fun x ↦ Nonempty (mk x ≅ mk (U.app _ v)) :=
    isClosedUnderEquivalences_iff.2 fun x y e he ⟨i⟩ ↦
      ⟨(nonempty_iso_mk_iff.2 ⟨e, he⟩).some.symm ≪≫ i⟩
  have hv := underlyingIso_hom_app_val (κ := κ) hC hM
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
  · refine (congrArg (fun x ↦ Nonempty (mk x ≅ mk (U.app _ v))) (Subtype.ext ?_)).mp key
    exact (fiber.coe_basePoint _ _).trans
      ((commAlgebras.coe_forget_app R).trans
        (congrArg (fun f ↦ f.app _ (FinPointed.mk 1).vertex)
          (functors.obj₀Equiv_apply_hom R))).symm
  · exact (congrArg (fun x ↦ Nonempty (mk x ≅ mk (U.app _ v)))
      (Subtype.ext (fiber.coe_basePoint _ _))).mpr ⟨Iso.refl _⟩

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
        ((vertexEquiv _).symm (constantSequence (shape.{w, u} κ) (strictModel q) hM (.mk n.len)))
        ((ihomOver.obj₀Equiv R.val).val.app _ n.vertex)),
      Nonempty (mk ((commAlgebras.forget (proj.{w, u} κ)).app _ R) ≅
        mk ((underlyingIso.{w, u} κ).hom.app _ ((vertexEquiv _).symm (rexMk _ hC)))) ∧
      (∀ n, (e n).IsEquivalence) ∧
      ∀ ⦃m n : FinPointed.{max w u + 1}⦄ (β : m ⟶ n)
        (g : constantSequence (shape.{w, u} κ) (strictModel q) hM (.mk m.len) ⟶
          constantSequence (shape.{w, u} κ) (strictModel q) hM (.mk n.len)),
        Represents hM (.mk β.toFun β.map_zero) g →
          homMk (e m) ≫ homMk ((nerve.edgeMk β).map (ihomOver.obj₀Equiv R.val).val) =
            homMk (edgeMk g) ≫ homMk (e n) := by
  have he := strictModel.isCategoricalEquivalence_eval q (.mk 1)
  have hM : IsRexObject κ ⟨(strictModel q).obj (.mk 1), inferInstance⟩ :=
    .of_isCategoricalEquivalence he hC
  have hS := strictModel.isCategoricalEquivalence_segal q hq
  obtain ⟨R, e, ⟨i⟩, he₁, he₂, -⟩ := exists_commAlgebra_of_functor hκ hS hM
    (h.preservesProductColimits.isMultilinearMonoid hS) ⟨inferInstance, hM⟩
  exact ⟨_, R, e, ⟨i ≪≫ (nonempty_iso_mk_iff.2 ⟨_, (isEquivalence_edgeEquiv_rexCardinal he hM
    hC).map (underlyingIso.{w, u} κ).hom⟩).some⟩, he₁, he₂⟩

end SSet.RexTensor

end
