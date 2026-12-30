/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FreeExtension
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.NerveCoreflection
public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Underlying
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.CoCartesianTransformation
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalArrowComma
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.RelativeFullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction

/-!
# Pairs of commutative algebras and the diagonal

Let `q : X ⟶ N(Fin_*)` be a symmetric monoidal quasicategory. We use the description of pairs of
commutative algebras as functors on `Fin_* × Fin_*` over the wedge sum. The pair `(M, M)` is the
restriction of the algebra `M` along the wedge sum, which is left adjoint to the diagonal of
`Fin_*`. Hence `M ↦ (M, M)` has a left adjoint, given by coCartesian transport along the fold maps.
We deduce that a map `(A, B) ⟶ (M, M)` is universal if it exhibits the underlying object of `M` as
the tensor product of the underlying objects of `A` and `B`.

## Main definitions

* `SSet.algebraPairs.ofAlgebra`: the functor `M ↦ (M, M)`.

## Main results

* `SSet.algebraPairs.exists_adjunction_ofAlgebra`: it has a left adjoint.
* `SSet.algebraPairs.isUniversalArrow_ofAlgebra`: the criterion for universal maps.

## References

* J. Lurie, *Higher Algebra*, Proposition 3.2.4.7.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.FinPointed

namespace SSet.algebraPairs

variable {X : SSet.{u}} (q : X ⟶ nerve FinPointed.{u})

lemma wedge_mem {e : (nerve (FinPointed.{u} × FinPointed.{u})) _⦋1⦌} (he : e ∈ pairInertEdges) :
    (nerveMap wedge).app _ e ∈ algebraInertEdges :=
  Hom.IsInert.wedge_map he.1 he.2

/-- The functor which sends a commutative algebra `A` to the pair `(m, n) ↦ A(m ∨ n)`, which
corresponds to the pair `(A, A)`. -/
noncomputable abbrev ofAlgebra : algebraFunctors q ⟶ algebraPairs q :=
  markedFamily.restr q (nerveMap wedge) rfl fun _ h ↦ wedge_mem h

variable {q}

/-- The empty diagram of finite pointed sets. -/
private abbrev empty : Discrete PEmpty.{u + 1} ⥤ FinPointed.{u} × FinPointed.{u} :=
  Functor.empty _

private lemma isConstantOn_wedgeAdjunction :
    wedgeAdjunction.{u}.nerveCoreflection.IsConstantOn (nerveMap empty.{u}) :=
  wedgeAdjunction.isConstantOn_nerveCoreflection empty (Functor.empty_ext' _ _)
    (fun a ↦ a.as.elim) fun a ↦ a.as.elim

/-- The unique functor on the empty quasicategory. -/
private abbrev emptyShape : nerve (Discrete PEmpty.{u + 1}) ⊗ Δ[0] ⟶ nerve FinPointed.{u} :=
  nerveMap empty.{u} ▷ _ ≫ wedgeShape

private lemma emptyShape_eq : emptyShape.{u} =
    (nerveMap empty.{u} ≫ nerveMap wedge) ▷ _ ≫ algebraShape := by
  simp only [emptyShape, wedgeShape, comp_whiskerRight, Category.assoc]

private noncomputable def adjunctionAux (c : UnitalCleavage q) : RelativeAdjunction
    (ihomFamily.restr q (f := wedgeShape) (f' := emptyShape) (nerveMap empty.{u}) rfl)
    (ihomFamily.restr q (f := algebraShape) (f' := emptyShape)
      (nerveMap empty.{u} ≫ nerveMap wedge.{u}) emptyShape_eq) :=
  wedgeAdjunction.nerveCoreflection.relativeAdjunction c algebraShape isConstantOn_wedgeAdjunction

private lemma adjunctionAux_left (c : UnitalCleavage q) : (adjunctionAux c).left =
    wedgeAdjunction.nerveCoreflection.freeFunctor c algebraShape :=
  Coreflection.relativeAdjunction_left _ _ _ _

private lemma adjunctionAux_right (c : UnitalCleavage q) : (adjunctionAux c).right =
    ihomFamily.restr q (nerveMap wedge.{u}) rfl :=
  Coreflection.relativeAdjunction_right _ _ _ _

private lemma preservesMarked_left [CoCartesianFibration q] (c : UnitalCleavage q)
    {G : (ihomFamily q wedgeShape.{u}) _⦋0⦌} (h : ihomFamily.PreservesMarked pairInertEdges G) :
    ihomFamily.PreservesMarked algebraInertEdges ((adjunctionAux c).left.app _ G) := by
  rw [adjunctionAux_left]
  refine wedgeAdjunction.nerveCoreflection.preservesMarked_freeFunctor c _ (fun e he ↦ ?_) h
  rw [Adjunction.nerveCoreflection_right]
  exact ⟨he, he⟩

private lemma preservesMarked_right (c : UnitalCleavage q)
    {M : (ihomFamily q algebraShape.{u}) _⦋0⦌}
    (h : ihomFamily.PreservesMarked algebraInertEdges M) :
    ihomFamily.PreservesMarked pairInertEdges ((adjunctionAux c).right.app _ M) := by
  rw [adjunctionAux_right]
  exact h.restr _ fun _ h ↦ wedge_mem h

private lemma preservesMarked_empty {K Z : SSet.{u}} {f : K ⊗ Z ⟶ nerve FinPointed.{u}}
    (G : (ihomFamily q f) _⦋0⦌) : ihomFamily.PreservesMarked ∅ G :=
  ihomFamily.preservesMarked_iff.2 fun _ _ _ h ↦ h.elim

section

variable [CoCartesianFibration q]

/-- The functor which sends `A` to
`(m, n) ↦ A(m ∨ n)` has a left adjoint, which sends `T` to the pushforward of `n ↦ T(n, n)` along
the fold maps `n ∨ n ⟶ n`. -/
private noncomputable def adjunction (c : UnitalCleavage q) : RelativeAdjunction
    (markedFamily.restr q (f := wedgeShape) (f' := emptyShape) (M := pairInertEdges) (M' := ∅)
      (nerveMap empty.{u}) rfl fun _ h ↦ h.elim)
    (markedFamily.restr q (f := algebraShape) (f' := emptyShape) (M := algebraInertEdges) (M' := ∅)
      (nerveMap empty.{u} ≫ nerveMap wedge.{u}) emptyShape_eq fun _ h ↦ h.elim) :=
  (adjunctionAux c).restrict (R := ihomFamily.PreservesMarked ∅)
      (fun _ _ ↦ preservesMarked_empty _) (fun _ _ ↦ preservesMarked_empty _)
      (fun _ h ↦ preservesMarked_left c h) (fun _ h ↦ preservesMarked_right c h)

private lemma adjunction_right (c : UnitalCleavage q) : (adjunction c).right = ofAlgebra q := by
  rw [← cancel_mono (markedFamily.ι q _ _), adjunction, RelativeAdjunction.restrict_right_ι,
    adjunctionAux_right]
  exact (markedFamily.restr_ι _ _ _).symm

private lemma adjunction_left_ι (c : UnitalCleavage q) :
    (adjunction c).left ≫ markedFamily.ι q _ _ = markedFamily.ι q _ _ ≫
      wedgeAdjunction.nerveCoreflection.freeFunctor c algebraShape := by
  rw [adjunction, RelativeAdjunction.restrict_left_ι, adjunctionAux_left]
  rfl

private lemma isIso_zigzag_adjunction (c : UnitalCleavage q) (T : (algebraPairs q) _⦋0⦌) :
    IsIso ((adjunction c).zigzag T) :=
  RelativeAdjunction.isIso_zigzag_restrict _ _ _ _ _
    (wedgeAdjunction.nerveCoreflection.isIso_zigzag_relativeAdjunction c algebraShape
      isConstantOn_wedgeAdjunction) T

end

/-- The functor `M ↦ (M, M)` has a left adjoint. -/
theorem exists_adjunction_ofAlgebra (q : X ⟶ nerve FinPointed.{u}) [CoCartesianFibration q] :
    ∃ L : (⟨algebraPairs q, inferInstance⟩ : QCat.{u}) ⟶ ⟨algebraFunctors q, inferInstance⟩,
      Nonempty (Bicategory.Adjunction L (ObjectProperty.homMk (ofAlgebra q))) := by
  obtain ⟨c⟩ := CoCartesianFibration.nonempty_unitalCleavage q
  exact ⟨_, ⟨adjunction_right c ▸ (adjunction c).adjunction (isIso_zigzag_adjunction c)⟩⟩

/-- The pair of pointed sets with one element each. -/
abbrev oneOne : (nerve (FinPointed.{u} × FinPointed.{u})) _⦋0⦌ :=
  nerveEquiv.symm (.mk 1, .mk 1)

/-- The fold map `⟨1⟩ ∨ ⟨1⟩ ⟶ ⟨1⟩`, as an edge. -/
abbrev foldEdge : Edge (X := nerve FinPointed.{u}) ((nerveMap wedge).app _ oneOne)
    (FinPointed.mk 1).vertex :=
  Edge.mk (nerve.edgeMk (wedgeAdjunction.counit.app (.mk 1))).edge
    ((nerve.edgeMk _).src_eq.trans (nerveEquiv.injective rfl)) (nerve.edgeMk _).tgt_eq

open HomotopyCategory in
/-- **Universal pairs of maps of algebras.** Let `T` be a pair of algebras `(A, B)` and let `M` be a
commutative algebra. A map `η : T ⟶ (M, M)` is universal if the composite
`(A, B) ⟶ (M, M) ⟶ M` over the fold map `⟨2⟩ ⟶ ⟨1⟩` is coCartesian, that is, if it exhibits the
object `M` as the tensor product `A ⊗ B`. -/
theorem isUniversalArrow_ofAlgebra [SymmetricMonoidal q]
    {T : (algebraPairs q) _⦋0⦌} {M : (algebraFunctors q) _⦋0⦌}
    (η : Edge T ((ofAlgebra q).app _ M))
    {x y z : X _⦋0⦌} {a : Edge x y} {b : Edge y z} {g : Edge x z}
    (ha : a.edge = (((Edge.id oneOne).tensor
      (η.map (markedFamily.ι q wedgeShape pairInertEdges))).map (ihomFamily.ev q wedgeShape)).edge)
    (hb : b.edge = ((foldEdge.tensor (Edge.id
      ((markedFamily.ι q algebraShape algebraInertEdges).app _ M))).map
        (ihomFamily.ev q algebraShape)).edge)
    (hg : homMk a ≫ homMk b = homMk g) (hgc : g.IsCoCartesian q) :
    IsUniversalArrow (ofAlgebra q) η := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have : X.Quasicategory := quasicategory_of_innerFibration q
  obtain ⟨c⟩ := CoCartesianFibration.nonempty_unitalCleavage q
  let T₀ : (ihomFamily q wedgeShape) _⦋0⦌ := T
  let M₀ : (ihomFamily q algebraShape) _⦋0⦌ := M
  have hT : ihomFamily.PreservesMarked pairInertEdges T₀ :=
    (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 T.property
  have hM : ihomFamily.PreservesMarked algebraInertEdges M₀ :=
    (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 M.property
  have w : ofAlgebra q ≫ markedFamily.ι q _ _ = markedFamily.ι q _ _ ≫
      ihomFamily.restr q (nerveMap wedge.{u}) rfl := markedFamily.restr_ι _ _ _
  let ι₁ := markedFamily.ι q wedgeShape pairInertEdges
  obtain ⟨η₀, hη₀⟩ : ∃ η₀ : Edge T₀ ((ihomFamily.restr q (nerveMap wedge.{u}) rfl).app _ M₀),
      η₀.edge = (η.map ι₁).edge :=
    ⟨Edge.mk (η.map ι₁).edge (η.map ι₁).src_eq ((η.map ι₁).tgt_eq.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app w _) M)), rfl⟩
  refine IsUniversalArrow.of_fullyFaithful w (η := η₀) ?_ hη₀.symm
  let R := wedgeAdjunction.{u}.nerveCoreflection
  have hL : ihomFamily.PreservesMarked algebraInertEdges
      ((R.freeFunctor c algebraShape).app _ T₀) := adjunctionAux_left c ▸ preservesMarked_left c hT
  obtain ⟨φ, hφ⟩ : ∃ φ : Edge ((R.freeFunctor c algebraShape).app _ T₀) M₀, homMk φ =
      homMk (η₀.map (R.freeFunctor c algebraShape)) ≫
        homMk ((R.freeCounit c algebraShape).component M₀) := homMk_surjective _
  refine R.isUniversalArrow_restr c algebraShape isConstantOn_wedgeAdjunction η₀ φ hφ
    (hL.isEquivalence_of_evalAt_one hM φ ?_)
  let k : (nerve FinPointed.{u}) _⦋0⦌ := (FinPointed.mk 1).vertex
  let l := lift (fst _ _ ≫ R.right) (snd _ _) ≫ ihomFamily.ev q wedgeShape.{u}
  have hk : (nerveMap (Functor.diag FinPointed.{u})).app _ k = oneOne :=
    nerveMap_app_nerveEquiv_symm _ _
  have hid : R.right.app _ (Edge.id k).edge = (Edge.id oneOne.{u}).edge := by
    have hR : R.right = nerveMap (Functor.diag FinPointed.{u}) :=
      wedgeAdjunction.nerveCoreflection_right
    rw [← hk, hR, Edge.id_edge, Edge.id_edge]
    exact σ_naturality_apply (nerveMap (Functor.diag FinPointed.{u})) 0 k
  have h₁ : (((Edge.id k).tensor η₀).map l).edge = a.edge := by
    rw [ha, Edge.map_edge, Edge.map_edge, Edge.tensor_edge]
    exact congrArg₂ (fun s t ↦ (ihomFamily.ev q wedgeShape.{u}).app _ (s, t)) hid hη₀
  have h₂ : (((R.counit.component k).tensor (Edge.id M₀)).map
      (ihomFamily.ev q algebraShape)).edge = b.edge := by
    have h : (R.counit.component k).edge = foldEdge.edge := by
      refine Eq.trans ?_ (NatTrans.nerveHomotopy_h_app_verticalEdge wedgeAdjunction.counit (.mk 1))
      rw [Homotopy.component_edge, Adjunction.nerveCoreflection_counit_h]
      exact (yonedaEquiv_comp _ _).trans (congrArg _ (yonedaEquiv_lift_const_id _))
    rw [hb, Edge.map_edge, Edge.map_edge, Edge.tensor_edge, Edge.tensor_edge, h]
    rfl
  have hz : z = (ihomFamily.ev q algebraShape).app _ (k, M₀) :=
    b.tgt_eq.symm.trans (h₂ ▸ Edge.tgt_eq _)
  obtain ⟨τ⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hg
  let v : Edge (l.app _ (k, (ihomFamily.restr q (nerveMap wedge.{u}) rfl).app _ M₀))
      ((ihomFamily.ev q algebraShape).app _ (k, M₀)) :=
    Edge.mk b.edge (b.src_eq.trans (a.tgt_eq.symm.trans (h₁ ▸ Edge.tgt_eq _))) (b.tgt_eq.trans hz)
  let g' : Edge (l.app _ (k, T₀)) ((ihomFamily.ev q algebraShape).app _ (k, M₀)) :=
    Edge.mk g.edge (g.src_eq.trans (a.src_eq.symm.trans (h₁ ▸ Edge.src_eq _))) (g.tgt_eq.trans hz)
  have h₃ : homMk (((Edge.id k).tensor η₀).map l) ≫ homMk v = homMk g' :=
    homMk_comp_homMk (.mk τ.simplex (τ.d₂.trans h₁.symm) τ.d₀ τ.d₁)
  obtain ⟨τ'⟩ := (homMk_comp_homMk_eq_iff _ _ _).1
    ((R.homMk_freeHomotopy_component_comp_adjunct c algebraShape η₀ φ hφ k v h₂.symm).trans h₃)
  have h₄ := (R.isCoCartesian_freeHomotopy_component c algebraShape (k, T₀)).right_of_compStruct
    (hgc.of_edge_eq (f' := g') rfl) τ'
  refine (Edge.isEquivalence_iff_of_edge_eq (ihomFamily.tensor_id_map_ev_edge φ _)).1
    ((Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map _ q).2 ⟨h₄, ?_⟩)
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id k)
  exact (congrArg (fun f : _ ⟶ nerve FinPointed.{u} ↦ f.app (op ⦋1⦌) ((Edge.id k).edge, φ.edge))
    (ihomFamily.ev_comp q algebraShape)).symm

end SSet.algebraPairs
