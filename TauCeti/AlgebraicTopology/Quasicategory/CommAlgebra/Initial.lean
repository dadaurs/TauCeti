/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FreeExtension
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.NerveCoreflection
public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Underlying
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Limit
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.RelativeFullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyFiber
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalComposition
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalRestriction

/-!
# The initial commutative algebra

Let `q : X ⟶ N(Fin_*)` be a symmetric monoidal quasicategory. The restriction of the commutative
algebras to the object `⟨0⟩` of `Fin_*` has a left adjoint, given by coCartesian transport along the
maps `⟨0⟩ ⟶ ⟨n⟩`. As the fibre of `q` over `⟨0⟩` is contractible, the image of any of its objects is
an initial commutative algebra. It sends all maps of finite pointed sets to coCartesian edges; in
particular its underlying object is the unit.

## Main results

* `SSet.algebraFunctors.exists_isInitialVertex`: the initial commutative algebra.

## References

* J. Lurie, *Higher Algebra*, Corollary 3.2.1.9.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.FinPointed MorphismProperty

namespace SSet.algebraFunctors

variable {X : SSet.{u}} (q : X ⟶ nerve FinPointed.{u})

private abbrev Pt : Type u := Discrete PUnit.{u + 1}

private abbrev zero : Pt.{u} ⥤ FinPointed.{u} := Functor.fromPUnit (.mk 0)

private lemma zero_hom_ext {n : FinPointed.{u}} (f g : FinPointed.mk 0 ⟶ n) : f = g :=
  FinPointed.hom_ext fun i ↦ by
    rw [Subsingleton.elim (α := Fin 1) i 0]
    exact f.map_zero.trans g.map_zero.symm

private def adj : zero.{u} ⊣ Functor.star FinPointed.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun _ := 𝟙 _
          invFun _ := ⟨fun _ ↦ 0, rfl⟩
          left_inv _ := zero_hom_ext _ _
          right_inv _ := Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm _ _ := zero_hom_ext _ _
      homEquiv_naturality_right _ _ := Subsingleton.elim _ _ }

private abbrev empty : Discrete PEmpty.{u + 1} ⥤ Pt.{u} := Functor.empty _

private lemma isConstantOn_adj : adj.{u}.nerveCoreflection.IsConstantOn (nerveMap empty.{u}) :=
  adj.isConstantOn_nerveCoreflection empty (Functor.empty_ext' _ _)
    (fun a ↦ a.as.elim) fun a ↦ a.as.elim

private abbrev zeroShape : nerve Pt.{u} ⊗ Δ[0] ⟶ nerve FinPointed.{u} :=
  nerveMap zero.{u} ▷ _ ≫ algebraShape

private abbrev emptyShape : nerve (Discrete PEmpty.{u + 1}) ⊗ Δ[0] ⟶ nerve FinPointed.{u} :=
  nerveMap empty.{u} ▷ _ ≫ zeroShape

private lemma emptyShape_eq : emptyShape.{u} =
    (nerveMap empty.{u} ≫ nerveMap zero) ▷ _ ≫ algebraShape := by
  simp only [emptyShape, zeroShape, comp_whiskerRight, Category.assoc]

private noncomputable def adjunctionAux (c : UnitalCleavage q) : RelativeAdjunction
    (ihomFamily.restr q (f := zeroShape) (f' := emptyShape) (nerveMap empty.{u}) rfl)
    (ihomFamily.restr q (f := algebraShape) (f' := emptyShape)
      (nerveMap empty.{u} ≫ nerveMap zero.{u}) emptyShape_eq) :=
  adj.nerveCoreflection.relativeAdjunction c algebraShape isConstantOn_adj

variable {q}

private lemma adjunctionAux_left (c : UnitalCleavage q) : (adjunctionAux q c).left =
    adj.nerveCoreflection.freeFunctor c algebraShape :=
  Coreflection.relativeAdjunction_left _ _ _ _

private lemma adjunctionAux_right (c : UnitalCleavage q) : (adjunctionAux q c).right =
    ihomFamily.restr q (nerveMap zero.{u}) rfl :=
  Coreflection.relativeAdjunction_right _ _ _ _

private lemma isEquivalence_edge {x y : (nerve Pt.{u}) _⦋0⦌} (e : Edge x y) : e.IsEquivalence := by
  have h : Subsingleton (ComposableArrows Pt.{u} 1) := ⟨fun a b ↦
    ComposableArrows.ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  exact (Edge.isEquivalence_iff_of_edge_eq (h.elim _ _)).1 (Edge.isEquivalence_id x)

private lemma preservesMarked_univ [CoCartesianFibration q]
    (G : (ihomFamily q zeroShape.{u}) _⦋0⦌) : ihomFamily.PreservesMarked Set.univ G := by
  refine ihomFamily.preservesMarked_iff.2 fun x y e _ ↦ ?_
  have : X.Quasicategory := quasicategory_of_innerFibration q
  exact (((Edge.isEquivalence_tensor_iff (e.tensor (Edge.id G))).2
    ⟨isEquivalence_edge _,
      (Edge.isEquivalence_iff_of_edge_eq rfl).1 (Edge.isEquivalence_id G)⟩).map _).isCoCartesian q

private lemma preservesMarked_left [CoCartesianFibration q] (c : UnitalCleavage q)
    (G : (ihomFamily q zeroShape.{u}) _⦋0⦌) :
    ihomFamily.PreservesMarked Set.univ ((adjunctionAux q c).left.app _ G) := by
  rw [adjunctionAux_left]
  exact adj.nerveCoreflection.preservesMarked_freeFunctor c _ (fun _ _ ↦ Set.mem_univ _)
    (preservesMarked_univ G)

private noncomputable abbrev zeroFunctors (q : X ⟶ nerve FinPointed.{u}) : SSet.{u} :=
  markedFamily q zeroShape.{u} Set.univ

private noncomputable def adjunction [CoCartesianFibration q] (c : UnitalCleavage q) :
    RelativeAdjunction
      (markedFamily.restr q (f := zeroShape) (f' := emptyShape) (M := Set.univ) (M' := ∅)
        (nerveMap empty.{u}) rfl fun _ h ↦ h.elim)
      (markedFamily.restr q (f := algebraShape) (f' := emptyShape) (M := algebraInertEdges)
        (M' := ∅) (nerveMap empty.{u} ≫ nerveMap zero.{u}) emptyShape_eq fun _ h ↦ h.elim) :=
  (adjunctionAux q c).restrict (R := ihomFamily.PreservesMarked ∅)
      (fun _ _ ↦ ihomFamily.preservesMarked_iff.2 fun _ _ _ h ↦ h.elim)
      (fun _ _ ↦ ihomFamily.preservesMarked_iff.2 fun _ _ _ h ↦ h.elim)
      (fun G _ ↦ ihomFamily.preservesMarked_iff.2 fun _ _ _ _ ↦
        ihomFamily.preservesMarked_iff.1 (preservesMarked_left c G) _ (Set.mem_univ _))
      (fun _ _ ↦ preservesMarked_univ _)

private lemma isIso_zigzag_adjunction [CoCartesianFibration q] (c : UnitalCleavage q)
    (T : (zeroFunctors q) _⦋0⦌) : IsIso ((adjunction c).zigzag T) :=
  RelativeAdjunction.isIso_zigzag_restrict _ _ _ _ _
    (adj.nerveCoreflection.isIso_zigzag_relativeAdjunction c algebraShape isConstantOn_adj) T

/-- The fibre over `⟨0⟩` is contractible. -/
private lemma exists_isInitialVertex_zeroFunctors [SymmetricMonoidal q] :
    ∃ G : (zeroFunctors q) _⦋0⦌, (zeroFunctors q).IsInitialVertex G := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have hq : IsSegal q := SymmetricMonoidal.isSegal
  let v : PEmpty.{u + 1} → (nerve Pt.{u}) _⦋0⦌ := PEmpty.elim
  let v₀ : (nerve Pt.{u}) _⦋0⦌ := nerveEquiv.symm ⟨⟨⟩⟩
  have hT : ∀ {W : SSet.{u}} (f g : W ⟶ nerve Pt.{u}), f = g := fun f g ↦ by ext
  have h := markedFamily.rlp_restr_points (q := q) (f := zeroShape) (v := v) (v₀ := v₀) (fst _ _)
    (hT _ _) (hT _ _) (hT _ _) (fun a ↦ a.elim) (fun a ↦ a.elim) fun z ↦ by
      exact (hq.isSegalAlong_of_isInert (J := PEmpty.{u + 1}) (c := .mk 0)
        (m := fun a ↦ a.elim) (fun a ↦ a.elim) (fun a ↦ a.elim) fun i ↦ i.elim0).congr
        (nerveEquiv.injective rfl) fun a ↦ a.elim
  have hX {W : SSet.{u}} (f g : (Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1} ⊗ W ⟶ X) :
      f = g := by
    ext n x
    exact x.1.elim
  have hE : IsTerminal (markedFamily q (points v ▷ Δ[0] ≫ zeroShape.{u}) ∅) :=
    IsTerminal.ofUniqueHom
      (fun W ↦ markedFamily.lift (stdSimplex.isTerminalObj₀.from W)
        { app _ := ↾fun x ↦ x.1.elim
          naturality _ _ _ := by ext x; exact x.1.elim }
        (by ext n x; exact x.1.elim) fun _ k ↦ k.elim)
      fun W f ↦ by
        rw [← cancel_mono (markedFamily.ι q _ _)]
        exact ihomFamily.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) (hX _ _)
  have := isSplitEpi_of_rlp_monomorphisms h
  let G := (section_ (markedFamily.restr q (f := zeroShape) (points v) rfl (M := Set.univ)
    (M' := ∅) fun _ h ↦ h.elim)).app _ ((hE.from Δ[0]).app _ (stdSimplex.obj₀Equiv.symm 0))
  exact ⟨G, (isInitialVertex_app_iff_of_rlp_monomorphisms h G).1
    (isInitialVertex_of_isTerminal hE _)⟩

/-- **The initial commutative algebra.** It sends all maps of finite pointed sets to coCartesian
edges. -/
theorem exists_isInitialVertex (q : X ⟶ nerve FinPointed.{u}) [SymmetricMonoidal q] :
    ∃ I : (algebraFunctors q) _⦋0⦌, (algebraFunctors q).IsInitialVertex I ∧
      ihomFamily.PreservesMarked Set.univ ((markedFamily.ι q _ _).app _ I) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  obtain ⟨c⟩ := CoCartesianFibration.nonempty_unitalCleavage q
  obtain ⟨G, hG⟩ := exists_isInitialVertex_zeroFunctors (q := q)
  have h := ((adjunction c).adjunction (isIso_zigzag_adjunction c)).leftAdjoint_isInitialVertex_map
    hG
  refine ⟨_, h, ?_⟩
  have h' := preservesMarked_left c ((markedFamily.ι q _ _).app _ G)
  have e : (adjunction c).left ≫ markedFamily.ι q _ _ = markedFamily.ι q _ _ ≫
      (adjunctionAux q c).left := RelativeAdjunction.restrict_left_ι _ _ _ _ _
  exact (congrArg (ihomFamily.PreservesMarked Set.univ)
    (ConcreteCategory.congr_hom (NatTrans.congr_app e _) G)).mpr h'

end SSet.algebraFunctors
