/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.CommAlgebra
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.SelfAlgebra
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FreeExtensionUnit
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalComposition
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalBase

/-!
# Tensor products with the unit algebra

Let `C` be a symmetric monoidal quasicategory and let `A` be a commutative algebra whose unit map
`1 ⟶ A` is an equivalence. We show that `M ⟶ A ⊗ M` is an equivalence for each object `M`, and that
a map `A ⊗ G ⟶ M` of modules is an equivalence if and only if its adjunct `G ⟶ M` is.

## Main results

* `SSet.moduleFamily.isCoCartesian_of_unit`: the map `M ⟶ A ⊗ M` is an equivalence.
* `SSet.moduleFamily.isEquivalence_map_evalMod_iff`: the criterion for maps from free modules.

## References

* J. Lurie, *Higher Algebra*, Proposition 3.4.2.1.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet

open HomotopyCategory

namespace moduleFamily

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}}

section

variable {S : Type u} [Category.{u} S] {J : S ⥤ MarkedFinPointed.{u}}

/-- The value of a family of functors at a morphism. -/
noncomputable abbrev evalHom (N : (moduleFamily q J) _⦋0⦌) {x y : S} (g : x ⟶ y) :
    Edge ((ihomFamily.ev q (moduleShape J)).app _ (nerveEquiv.symm x, N.val))
      ((ihomFamily.ev q (moduleShape J)).app _ (nerveEquiv.symm y, N.val)) :=
  ((nerve.edgeMk g).tensor (Edge.id N.val)).map (ihomFamily.ev q _)

lemma homMk_evalHom_comp (N : (moduleFamily q J) _⦋0⦌) {x y z : S} (g : x ⟶ y) (h : y ⟶ z) :
    homMk (evalHom N g) ≫ homMk (evalHom N h) = homMk (evalHom N (g ≫ h)) :=
  homMk_comp_homMk ((((nerve.nonempty_compStruct_iff _ _ _).2 (rfl : g ≫ h = g ≫ h)).some.tensor
    (.idComp (Edge.id N.val))).map (ihomFamily.ev q _))

lemma app_eval_eq (N : (moduleFamily q J) _⦋0⦌) (x : S) {m : FinPointed.{u}}
    (hm : nerveEquiv.symm m = (ihomFamily.π q (moduleShape J)).app _ N.val) :
    q.app _ ((ihomFamily.ev q (moduleShape J)).app (op ⦋0⦌) (nerveEquiv.symm x, N.val)) =
      (FinPointed.smash.obj ((J.obj x).carrier, m)).vertex := by
  refine (congrArg (fun f ↦ f.app (op ⦋0⦌)
      ((nerveEquiv.symm x, N.val) : (nerve S ⊗ ihomFamily q (moduleShape J) : SSet.{u}) _⦋0⦌))
    (ihomFamily.ev_comp q (moduleShape J))).trans ?_
  refine (congrArg (fun z ↦ (moduleShape J).app (op ⦋0⦌)
    ((nerveEquiv.symm x, z) : (nerve S ⊗ nerve FinPointed.{u} : SSet.{u}) _⦋0⦌)) hm.symm).trans ?_
  exact nerveEquiv.injective rfl

lemma map_evalHom_edge (N : (moduleFamily q J) _⦋0⦌) {x y : S} (g : x ⟶ y) {m : FinPointed.{u}}
    (hm : nerveEquiv.symm m = (ihomFamily.π q (moduleShape J)).app _ N.val) :
    ((evalHom N g).map q).edge = (nerve.edgeMk (FinPointed.smash.map
      (X := ((J.obj x).carrier, m)) (Y := ((J.obj y).carrier, m)) ((J.map g).hom, 𝟙 _))).edge := by
  refine (congrArg (fun f ↦ f.app (op ⦋1⦌) ((nerve.edgeMk g).edge, (Edge.id N.val).edge))
    (ihomFamily.ev_comp q (moduleShape J))).trans ?_
  have h : (ihomFamily.π q (moduleShape J)).app _ (Edge.id N.val).edge =
      (nerve FinPointed.{u}).σ 0 (nerveEquiv.symm m) :=
    (σ_naturality_apply (ihomFamily.π q (moduleShape J)) 0 N.val).trans (congrArg _ hm.symm)
  refine (congrArg (fun z ↦ (moduleShape J).app (op ⦋1⦌) ((nerve.edgeMk g).edge, z)) h).trans ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine .trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  rfl

lemma isCoCartesian_evalHom (N : (moduleFamily q J) _⦋0⦌) {x y : S} (g : x ⟶ y)
    (hg : (J.map g).hom.IsInert) : (evalHom N g).IsCoCartesian q :=
  ihomFamily.preservesMarked_iff.1
    ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 N.property) _
      (mem_inertEdges_iff.2 hg)

end

/-- The map which adds the unit of the algebra. -/
noncomputable abbrev insertUnit : ((.mk 0, .up false) : FinPointed.{u} × ULift.{u} Bool) ⟶
    (.mk 1, .up false) := linearAdjunction.unit.app (.mk 0, .up false)

variable [SymmetricMonoidal q]

/-- **Tensor products with the unit.** If the unit map of the algebra of `N` is coCartesian, then
so is the map from the module object to the pair of the algebra and the module object. -/
theorem isCoCartesian_of_unit (N : (moduleFamily q linear.{u}) _⦋0⦌)
    (h : (evalHom N (nullShape.map (incl (.mk 0) false))).IsCoCartesian q) :
    (evalHom N insertUnit).IsCoCartesian q := by
  have hc : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have hi : InnerFibration q := hc.toInnerFibration
  have hq : IsSegal q := SymmetricMonoidal.isSegal
  have : X.Quasicategory := quasicategory_of_innerFibration q
  obtain ⟨m, hm⟩ := nerveEquiv.symm.surjective ((ihomFamily.π q (moduleShape linear)).app _ N.val)
  let g (i : ULift.{u} Bool) : ((.mk 1, .up false) : FinPointed.{u} × ULift.{u} Bool) ⟶
      square.obj (.mk 1, corner i) :=
    square.map (X := (.mk 1, (.up false, .up false))) (Y := (.mk 1, corner i)) (𝟙 _, toCorner i)
  have hg (i) : (linear.map (g i)).hom.IsInert :=
    (isInert_linear_map_iff _).2 (FinPointed.isInert_collapse_map
      (x := (.mk 1, .up false)) (y := (.mk 1, .up !i.down)) (𝟙 _, (toCorner i).2)
        (.inl ((FinPointed.inert_iff _).1 (FinPointed.inert.id_mem _))))
  refine (hq.isSegalAlong_of_isInert (split (.mk 1) m) (isInert_split _ m)
    (existsUnique_split _ m)).isCoCartesian_of_forall_comp _ (app_eval_eq N _ hm)
      fun i ↦ ⟨_, evalHom N (g i), evalHom N (insertUnit ≫ g i), isCoCartesian_evalHom N _ (hg i),
        ?_, ?_, (homMk_comp_homMk_eq_iff _ _ _).1 (homMk_evalHom_comp N _ _)⟩
  · exact (map_evalHom_edge N (g i) hm).trans
      (congrArg (fun f ↦ (nerve.edgeMk f).edge) (split_eq _ _ _).symm)
  · obtain ⟨_ | _⟩ := i
    · refine isCoCartesian_evalHom N _ ((isInert_linear_map_iff _).2 ?_)
      have h₀ : (insertUnit.{u} ≫ g (.up false)).1 = 𝟙 (FinPointed.mk 0) :=
        FinPointed.hom_ext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
      exact h₀ ▸ (FinPointed.inert_iff _).1 (FinPointed.inert.id_mem _)
    · let t : ((.mk 0, .up false) : FinPointed.{u} × ULift.{u} Bool) ⟶ nullShape.obj (.mk 0) :=
        (𝟙 _, homOfLE (Bool.false_le true))
      have ht : insertUnit.{u} ≫ g (.up true) = t ≫ nullShape.map (incl (.mk 0) false) :=
        Prod.ext (FinPointed.hom_ext fun i ↦ by
          obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
          exact (FinPointed.Hom.map_zero _).trans (FinPointed.Hom.map_zero _).symm)
          (Subsingleton.elim _ _)
      exact (isCoCartesian_evalHom N t ((isInert_linear_map_iff _).2
        ((FinPointed.inert_iff _).1 (FinPointed.inert.id_mem _)))).of_compStruct h
          ((homMk_comp_homMk_eq_iff _ _ _).1
            ((homMk_evalHom_comp N t _).trans (ht ▸ rfl))).some

omit [SymmetricMonoidal q] in
/-- **Free modules over the unit.** Let `φ : F G ⟶ M` be the adjunct of a map `η : G ⟶ U M` of
objects without action, and suppose that the unit of the algebra gives a coCartesian map from the
module object of `G` to the pair. Then `η` is an equivalence on module objects if and only if `φ`
is. -/
theorem isEquivalence_map_evalMod_iff [CoCartesianFibration q] (c : UnitalCleavage q)
    {G : (moduleFamily q linear.{u}) _⦋0⦌} {M : (moduleFamily q (𝟭 MarkedFinPointed.{u})) _⦋0⦌}
    (η : Edge G ((forgetAction q).app _ M)) (φ : Edge ((freeAdjunction c).left.app _ G) M)
    {ε : Edge ((freeAdjunction c).left.app _ ((forgetAction q).app _ M)) M}
    (hε : ε.edge = ((freeAdjunction c).counit.component M).edge)
    (τ : Edge.CompStruct (η.map (freeAdjunction c).left) ε φ)
    (hu : (evalHom G insertUnit).IsCoCartesian q) :
    (η.map (evalMod q)).IsEquivalence ↔ (φ.map (markedFamily.ι q _ _ ≫
      ihomFamily.evalAt q _ ((nerveMap linear).app _ modVertex))).IsEquivalence := by
  let R := linearAdjunction.{u}.nerveCoreflection
  have h₁ : (freeAdjunction c).left ≫ markedFamily.ι q _ _ = markedFamily.ι q _ _ ≫
      R.freeFunctor c (moduleShape (𝟭 _)) := freeAdjunction_left_ι c
  have h₂ : forgetAction q ≫ markedFamily.ι q (moduleShape linear.{u}) (inertEdges linear) =
      markedFamily.ι q _ _ ≫ ihomFamily.restr q (nerveMap linear.{u}) rfl :=
    markedFamily.restr_ι _ _ fun _ h ↦ h
  have h₂' := congrArg (fun f ↦ (f.app (op ⦋0⦌) M)) h₂
  have h₁' := congrArg (fun f ↦ (f.app (op ⦋0⦌) G)) h₁
  let η' : Edge G.val ((ihomFamily.restr q (nerveMap linear.{u}) rfl).app _ M.val) :=
    (η.map (markedFamily.ι q _ _)).ofEq rfl h₂'
  have hη : η'.edge = (η.map (markedFamily.ι q _ _)).edge :=
    Edge.ofEq_edge _ rfl h₂'
  let φ' : Edge ((R.freeFunctor c (moduleShape (𝟭 _))).app _ G.val) M.val :=
    (φ.map (markedFamily.ι q _ _)).ofEq h₁' rfl
  have hφ : φ'.edge = (φ.map (markedFamily.ι q _ _)).edge :=
    Edge.ofEq_edge _ h₁' rfl
  have key := R.isEquivalence_map_evalAt_iff c (moduleShape (𝟭 _)) η' φ' ?_ modVertex ?_
  · refine (Edge.isEquivalence_iff_of_edge_eq ?_).trans
      (key.trans (Edge.isEquivalence_iff_of_edge_eq ?_))
    · exact (congrArg ((ihomFamily.evalAt q (moduleShape linear) modVertex).app (op ⦋1⦌)) hη).symm
    · exact congrArg ((ihomFamily.evalAt q (moduleShape (𝟭 _)) _).app (op ⦋1⦌)) hφ
  · refine (homMk_comp_homMk (.mk (τ.map (markedFamily.ι q _ _)).simplex
      ((Edge.CompStruct.d₂ _).trans ?_) ((Edge.CompStruct.d₀ _).trans ?_)
        ((Edge.CompStruct.d₁ _).trans hφ.symm))).symm
    · refine (congrArg (fun f ↦ (f.app (op ⦋1⦌) η.edge)) h₁).trans ?_
      exact (congrArg ((R.freeFunctor c (moduleShape (𝟭 _))).app (op ⦋1⦌)) hη).symm
    · exact (congrArg ((markedFamily.ι q _ _).app (op ⦋1⦌)) hε).trans
        (freeAdjunction_counit_component_edge c M)
  · refine hu.of_edge_eq ?_
    exact congrArg (fun e ↦ (ihomFamily.ev q (moduleShape linear)).app (op ⦋1⦌)
      ((e, (Edge.id G.val).edge) : (nerve (FinPointed.{u} × ULift.{u} Bool) ⊗
        ihomFamily q (moduleShape linear) : SSet.{u}) _⦋1⦌))
          (linearAdjunction.nerveCoreflection_unit_component_edge (.mk 0, .up false)).symm

end moduleFamily

end SSet
