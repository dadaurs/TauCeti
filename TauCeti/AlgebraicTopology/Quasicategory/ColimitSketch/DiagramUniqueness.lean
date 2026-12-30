/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.StrictModel
public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.ModelHomotopy
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.StrictAssociation
import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory

/-!
# Uniqueness of strict families of multilinear functors

Let `M` be a diagram of quasicategories with colimits of given shapes and of multilinear functors
between them, whose values are products of their factors, and let `s` be an associated homotopy
coherent diagram in the simplicial category of multilinear functors. We show that `M` is levelwise
equivalent to the strict model of `s`. It follows that two diagrams which are associated with
equivalent homotopy coherent diagrams are levelwise equivalent.

## Main results

* `SSet.MultilinearDiagram.IsMultilinear.IsAssociated.levelwiseEquivalent`

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.2.4.4.
* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  SimplicialCategory SimplicialNerve SimplicialCopresheaf CopresheafDiagram TauCeti

namespace SSet.MultilinearDiagram

open MultilinearOperators HomotopyCategory

attribute [local instance] uliftCategory

variable {ι : Type w'} {K : ι → SSet.{u}} {L : Type u} [SmallCategory L]
  {M : MultilinearDiagram L} {P : SSet.{u} → Prop}

variable [IsColimitClass K P]

/-- The value of the functor to the product of a sequence at a point. -/
private lemma pointValue_toCotensor (l : L) (Y : MultilinearOperators K P)
    (x : (values K M P l Y) _⦋0⦌) :
    pointValue ((toCotensor M l).pointsMap.app (op ⦋0⦌) (pointsVertex Y x)) =
      (⟨Y, piObj.lift fun j ↦ ihomObj₀Equiv _ _ (x.2 j).val⟩ :
        Σ Y : MultilinearOperators K P, M.functor.obj l ⟶ (tautological K P).obj Y) := by
  have h : ((toCotensor M l).pointsMap.app (op ⦋0⦌) (pointsVertex Y x)).2.vertex =
      ((toCotensor M l).app Y).app _ x :=
    (CoherentPoint.vertex_postcomp _ _).trans (congrArg _ (CoherentPoint.vertex_ofVertex _))
  refine congrArg (Sigma.mk Y) ((CoherentPoint.value_eq _).trans ((congrArg (fun v :
    (((tautological K P).cotensor _).obj Y) _⦋0⦌ ↦ ihomObj₀Equiv _ _ v.val) h).trans ?_))
  refine (Equiv.eq_symm_apply _).1 (.trans ?_ (piObj.ihomLift_app_symm _))
  refine congrArg ((piObj.ihomLift _ Y.fam).app (op ⦋0⦌)) (funext fun j ↦ ?_)
  exact (Equiv.symm_apply_apply _ _).symm

variable [∀ l i, Quasicategory (M.factor l i)]

/-- The section of coherent points of the products given by a section of multilinear functors. -/
private def productSection {hM : M.IsMultilinear K} {I : Type (u + 1)} [SmallCategory I]
    {E : I ⥤ ULift.{u + 1} L} {s : nerve I ⟶ SimplicialNerve (MultilinearOperators K P)}
    (t : (hM.diagram P).ConeSection E s) :
    (cotensorDiagram (tautological K P) (ULift.downFunctor ⋙ M.functor)).ConeSection E s where
  app l := t.app l ≫ (toCotensor M l.down).pointsMap
  app_π l := (Category.assoc _ _ _).trans
    ((congrArg (t.app l ≫ ·) (pointsMap_π (toCotensor M l.down))).trans (t.app_π l))
  naturality {l l'} f := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (toCotensor M l.down).pointsMap)
      (t.naturality f)).trans ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (t.app l' ≫ ·) (diagram_map_pointsMap_toCotensor (P := P) hM
      (show l.down ⟶ l'.down from f))).trans (Category.assoc _ _ _).symm

namespace IsMultilinear.IsAssociated

variable [∀ l, Quasicategory (M.functor.obj l)] {hM : M.IsMultilinear K}
  {hP : ∀ l i, P (M.factor l i)} {I : Type (u + 1)} [SmallCategory I] [Small.{u} I]
  [LocallySmall.{u} I] {E : I ⥤ ULift.{u + 1} L} [E.IsEquivalence]
  {s : nerve I ⟶ SimplicialNerve (MultilinearOperators K P)}

private instance (A : SSet.{u}) (l) : Small.{u} (CoherentSections (tautological K P) E s A l) :=
  CoherentSections.small A l

/-- A diagram is levelwise equivalent to the strict model of an associated homotopy coherent
diagram. -/
private lemma levelwiseEquivalent_sectionModel (h₀ : ∀ l i, ∃ a, (M.factor l i).IsInitialVertex a)
    (hS : ∀ l, QCat.IsCategoricalEquivalence (X := ⟨M.functor.obj l, inferInstance⟩)
      (Y := ⟨piObj (M.factor l), inferInstance⟩)
        (ObjectProperty.homMk (piObj.lift (M.proj l))))
    (h : hM.IsAssociated hP E s) :
    LevelwiseEquivalent (ULift.downFunctor ⋙ M.functor) (sectionModel (tautological K P) E s) := by
  have hΘ := hM.kanComplex_diagram (P := P)
  have hr (l : ULift.{u + 1} L) (Y : MultilinearOperators K P) : IsWeakHomotopyEquivalence
      (Cograph.corepMap (hM.diagram P) (projections K M hP l.down) Y) :=
    hM.isWeakHomotopyEquivalence_corepMap hP l.down (fun i ↦ (h₀ l.down i).choose_spec) (hS _) Y
  obtain ⟨s', t, ht⟩ := exists_coneSection_isInitial E hΘ hr
  have hs := (ht.corepresents hΘ hr).equivalentFunctors hΘ hr h
  have hT (X) : ((tautological K P).obj X).Quasicategory := quasicategory_tautological X
  refine .trans ?_ (levelwiseEquivalent_sectionModel_of_equivalentFunctors
    (M := tautological K P) (E := E) hs)
  have hN := sectionModel.quasicategory_obj (tautological K P) E s'
  have (l : ULift.{u + 1} L) : Quasicategory
      (((ULift.downFunctor : ULift.{u + 1} L ⥤ L) ⋙ M.functor).obj l) :=
    inferInstanceAs (Quasicategory (M.functor.obj l.down))
  refine IsLevelwiseEquivalence.levelwiseEquivalent ⟨inferInstance, hN,
    ConeSection.isCategoricalEquivalence_toSectionModel_app (t := productSection t) fun i ↦ ?_⟩
  let p := (t.app (E.obj i)).app (op ⦋0⦌) (nerveEquiv.symm (StructuredArrow.mk (𝟙 (E.obj i))))
  have hr' : (points ((hM.diagram P).obj (E.obj i))).IsInitialVertex
      (pointsVertex _ (projections K M hP (E.obj i).down)) :=
    isInitialVertex_pointsVertex (hΘ _) _ fun Y ↦
      (congrArg IsWeakHomotopyEquivalence (Cograph.corepMap_eq _ Y)).mp (hr _ Y)
  have hp : (points ((hM.diagram P).obj (E.obj i))).IsInitialVertex p := ht i
  obtain ⟨e⟩ := hr'.nonempty_edge p
  have he : e.IsEquivalence := (hr'.nonempty_invStruct hp e).some.isEquivalence
  have := isEquivalenceValue_of_isEquivalence (M := tautological K P)
    (A := M.functor.obj (E.obj i).down) (he.map (toCotensor M (E.obj i).down).pointsMap) ?_
  · exact (congrArg (IsEquivalenceValue (M := tautological K P)
      (A := M.functor.obj (E.obj i).down)) (CoherentSections.mk_eval _ _)).mpr this
  · refine (congrArg (IsEquivalenceValue (M := tautological K P)
      (A := M.functor.obj (E.obj i).down)) (.trans (pointValue_toCotensor _ _ _) (congrArg
        (Sigma.mk (sequence K M hP (E.obj i).down)) (congrArg piObj.lift
          (funext fun j ↦ Equiv.apply_symm_apply _ _))))).mpr (hS _)

variable {M' : MultilinearDiagram L} [∀ l i, Quasicategory (M'.factor l i)]
  [∀ l, Quasicategory (M'.functor.obj l)] {hM' : M'.IsMultilinear K}
  {hP' : ∀ l i, P (M'.factor l i)}
  {s' : nerve I ⟶ SimplicialNerve (MultilinearOperators K P)}

/-- **Uniqueness of strict families.** Two multilinear diagrams which are associated with equivalent
homotopy coherent diagrams are levelwise equivalent. -/
theorem levelwiseEquivalent (h₀ : ∀ l i, ∃ a, (M.factor l i).IsInitialVertex a)
    (hS : ∀ l, QCat.IsCategoricalEquivalence (X := ⟨M.functor.obj l, inferInstance⟩)
      (Y := ⟨piObj (M.factor l), inferInstance⟩)
        (ObjectProperty.homMk (piObj.lift (M.proj l))))
    (h₀' : ∀ l i, ∃ a, (M'.factor l i).IsInitialVertex a)
    (hS' : ∀ l, QCat.IsCategoricalEquivalence (X := ⟨M'.functor.obj l, inferInstance⟩)
      (Y := ⟨piObj (M'.factor l), inferInstance⟩)
        (ObjectProperty.homMk (piObj.lift (M'.proj l))))
    (h : hM.IsAssociated hP E s) (h' : hM'.IsAssociated hP' E s')
    (hs : EquivalentFunctors s s') : LevelwiseEquivalent M.functor M'.functor := by
  have hT (X) : ((tautological K P).obj X).Quasicategory := quasicategory_tautological X
  exact ((h.levelwiseEquivalent_sectionModel h₀ hS).trans
    ((levelwiseEquivalent_sectionModel_of_equivalentFunctors (M := tautological K P) (E := E)
      hs).trans (h'.levelwiseEquivalent_sectionModel h₀' hS').symm)).comp ULift.upFunctor

end IsMultilinear.IsAssociated

end SSet.MultilinearDiagram

end
