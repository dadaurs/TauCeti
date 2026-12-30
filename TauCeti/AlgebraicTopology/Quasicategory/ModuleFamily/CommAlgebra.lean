/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyPostcomposition
public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Sections
public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Underlying
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Bare
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Tensor
public import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckLurie
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Comparison
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalArrowComma

/-!
# Commutative algebras in modules

Let `q : X ⟶ N(Fin_*)` be a symmetric monoidal quasicategory with fibrewise realizations and `A` a
commutative algebra. We study the forgetful functor from the commutative algebras in `Mod_A(C)` to
the commutative algebras in `C`. It has a left adjoint, the free `A`-algebra `A ⊗ B` on a
commutative algebra `B`, and satisfies the Barr–Beck condition.

## Main definitions

* `SSet.modulesOver.forgetTensor A`: the forgetful functor `Mod_A(C)^⊗ ⟶ C^⊗`.
* `SSet.modulesOver.algebraForget A`: the forgetful functor of commutative algebras.

## Main results

* `SSet.modulesOver.isCoCartesian_map_forgetTensor`: the forgetful functor is lax symmetric
  monoidal.
* `SSet.modulesOver.exists_isUniversalArrow_algebraForget`: free `A`-algebras.
* `SSet.modulesOver.exists_adjunction_algebraForget`: the free algebra functor.
* `SSet.modulesOver.isBarrBeck_algebraForget`.

## References

* J. Lurie, *Higher Algebra*, Corollary 3.4.1.7.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite TauCeti TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet

namespace modulesOver

open moduleFamily

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} (A : (commAlgebras q : SSet) _⦋0⦌)

/-- The functor `Mod_A(C)^⊗ ⟶ moduleFamily q (𝟭 _)`. -/
noncomputable abbrev toModuleFamily : modulesOver A ⟶ moduleFamily q (𝟭 MarkedFinPointed.{u}) :=
  ι A ≫ modules.toFamily q

private lemma toBare_aux : (toModuleFamily A ≫ forgetAction q) ≫ restr q nullShape linear =
    π A ≫ base A := by
  rw [Category.assoc, forgetAction_restr]
  exact (isPullback A).w

/-- The functor which forgets the action. -/
noncomputable def toBare : modulesOver A ⟶ bare A :=
  (isPullback_bareι A).lift (toModuleFamily A ≫ forgetAction q) (π A) (toBare_aux A)

@[reassoc (attr := simp)]
lemma toBare_bareπ : toBare A ≫ bareπ A = π A := (isPullback_bareι A).lift_snd _ _ _

@[reassoc (attr := simp)]
lemma toBare_bareι : toBare A ≫ bareι A = toModuleFamily A ≫ forgetAction q :=
  (isPullback_bareι A).lift_fst _ _ _

/-- The lax symmetric monoidal forgetful functor `Mod_A(C)^⊗ ⟶ C^⊗`. -/
noncomputable def forgetTensor : modulesOver A ⟶ X := toBare A ≫ bareEval A

lemma forgetTensor_def : forgetTensor A = toBare A ≫ bareEval A := (rfl)

@[reassoc (attr := simp)]
lemma forgetTensor_comp : forgetTensor A ≫ q = π A := by
  rw [forgetTensor, Category.assoc, bareEval_comp, toBare_bareπ]

/-- The forgetful functor is an evaluation. -/
lemma forgetTensor_eq_evalAt : forgetTensor A = toModuleFamily A ≫ markedFamily.ι q _ _ ≫
    ihomFamily.evalAt q _ ((nerveMap linear).app _ modVertex) := by
  rw [forgetTensor, bareEval_def, toBare_bareι_assoc, Category.assoc, ← forgetAction_evalAt]

section Free

variable [CoCartesianFibration q]

/-- The free relative adjunction over the algebras `A^n`. -/
noncomputable def freeTensorAdjunction (c : UnitalCleavage q) :
    RelativeAdjunction (bareπ A) (π A) :=
  (freeAdjunction c).baseChange (isPullback_bareι A) (isPullback A)

lemma freeTensorAdjunction_right (c : UnitalCleavage q) :
    (freeTensorAdjunction A c).right = toBare A :=
  (isPullback_bareι A).hom_ext
    ((RelativeAdjunction.baseChange_right_fst (freeAdjunction c) _ _).trans (by
      rw [toBare_bareι, freeAdjunction_right]))
    ((freeTensorAdjunction A c).right_comp.trans (toBare_bareπ A).symm)

/-- The free module functor is a base change of the free functor on families of functors. -/
@[reassoc]
lemma freeTensorAdjunction_left_toModuleFamily (c : UnitalCleavage q) :
    (freeTensorAdjunction A c).left ≫ toModuleFamily A = bareι A ≫ (freeAdjunction c).left :=
  (freeAdjunction c).baseChange_left_fst (isPullback_bareι A) (isPullback A)

/-- The counit of the free module functor is a base change of the counit of the free functor on
families of functors. -/
lemma toModuleFamily_counit_component_edge (c : UnitalCleavage q) (M : (modulesOver A) _⦋0⦌) :
    (toModuleFamily A).app _ ((freeTensorAdjunction A c).counit.component M).edge =
      ((freeAdjunction c).counit.component ((toModuleFamily A).app _ M)).edge :=
  (freeAdjunction c).fst_baseChange_counit_component_edge (isPullback_bareι A) (isPullback A) M

/-- The unit of the free module functor is a base change of the unit of the free functor on families
of functors. -/
lemma bareι_unit_component_edge (c : UnitalCleavage q) (x : (bare A) _⦋0⦌) :
    (bareι A).app _ ((freeTensorAdjunction A c).unit.component x).edge =
      ((freeAdjunction c).unit.component ((bareι A).app _ x)).edge :=
  (freeAdjunction c).fst_baseChange_unit_component_edge (isPullback_bareι A) (isPullback A) x

theorem isIso_zigzag_freeTensorAdjunction (c : UnitalCleavage q) (x : (bare A) _⦋0⦌) :
    IsIso ((freeTensorAdjunction A c).zigzag x) :=
  (freeAdjunction c).isIso_zigzag_baseChange _ _ (isIso_zigzag_freeAdjunction c) x

end Free

variable [SymmetricMonoidal q] (hq : HasFiberwiseRealizations q)

include hq in
/-- The coCartesian edges over inert maps have coCartesian values at all marked finite pointed sets.
-/
theorem isCoCartesian_map_evalAt {x y : (modulesOver A) _⦋0⦌} {e : Edge x y}
    (he : e.IsCoCartesian (π A)) (hi : FinPointed.inert (e.map (π A)).edge.hom)
    (k : (nerve MarkedFinPointed.{u}) _⦋0⦌) : (e.map (toModuleFamily A ≫ markedFamily.ι q _ _ ≫
      ihomFamily.evalAt q _ k)).IsCoCartesian q := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have := coCartesianFibration_toAlgebra hq
  have h₁ := (Edge.isCoCartesian_iff_map_of_isPullback (isPullback A) e).1 he
  have h₂ : ((e.map (toModuleFamily A)).map (toAlgebra q)).IsCoCartesian
      (moduleFamily.π q (nullShape ⋙ linear.{u})) := by
    refine (isCoCartesian_algebraFamily q A (e.map (π A)) hi).of_edge_eq ?_
    refine Eq.trans ?_ (congrArg (fun f ↦ f.app (op ⦋1⦌) e.edge) (isPullback A).w).symm
    exact congrArg (fun z ↦ (algebraFamily q).app _ (z, (e.map (π A)).edge))
      (const_app_one A (e.map (π A)).edge).symm
  have h₃ := h₁.comp h₂
  have h₄ : toAlgebra q ≫ moduleFamily.π q (nullShape ⋙ linear.{u}) = moduleFamily.π q _ :=
    (markedFamily.restr_ι_assoc _ _ _ _).trans (congrArg _ (ihomFamily.restr_π _ _))
  rw [h₄] at h₃
  exact (markedFamily.isCoCartesian_iff_forall_evalAt _).1 h₃ k

include hq in
/-- The forgetful functor `Mod_A(C)^⊗ ⟶ C^⊗` is lax symmetric monoidal: it preserves coCartesian
edges over inert maps. -/
theorem isCoCartesian_map_forgetTensor {x y : (modulesOver A) _⦋0⦌} {e : Edge x y}
    (he : e.IsCoCartesian (π A)) (hi : FinPointed.inert (e.map (π A)).edge.hom) :
    (e.map (forgetTensor A)).IsCoCartesian q := by
  rw [forgetTensor_eq_evalAt]
  exact isCoCartesian_map_evalAt A hq he hi _

/-- CoCartesian edges between objects without action are detected on the underlying objects. -/
lemma isCoCartesian_map_bareEval_iff {x y : (bare A) _⦋0⦌} {e : Edge x y} :
    (e.map (bareEval A)).IsCoCartesian q ↔ e.IsCoCartesian (bareπ A) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  refine ⟨fun h ↦ .of_isPullback (isPullback_bareι A)
    (isCoCartesian_restr_nullShape q _ (h.of_edge_eq ?_)), isCoCartesian_map_bareEval A⟩
  rw [bareEval_def]
  rfl

/-- The condition on inert edges for algebras of objects without action. -/
private lemma preservesMarked_bareEval_iff (G : (ihomFamily (bareπ A) algebraShape) _⦋0⦌) :
    ihomFamily.PreservesMarked algebraInertEdges G ↔ ihomFamily.PreservesMarked algebraInertEdges
      ((ihomFamily.postcomp algebraShape (bareEval A) (bareEval_comp A)).app _ G) := by
  rw [ihomFamily.preservesMarked_iff, ihomFamily.preservesMarked_iff]
  refine forall_congr' fun k ↦ forall_congr' fun k' ↦ forall_congr' fun e ↦
    imp_congr_right fun _ ↦ (isCoCartesian_map_bareEval_iff A).symm.trans ?_
  have h := ihomFamily.map_ev_tensor_id_postcomp_edge (f := algebraShape) (bareEval A)
    (bareEval_comp A) G e
  exact ⟨fun H ↦ H.of_edge_eq h.symm, fun H ↦ H.of_edge_eq h⟩

/-- Evaluation at the module object is a trivial Kan fibration on commutative algebras. -/
private lemma rlp_algebraBareEval : (monomorphisms SSet.{u}).rlp
    (markedFamily.postcomp algebraShape (bareEval A) (bareEval_comp A)
      fun G ↦ (preservesMarked_bareEval_iff A G).1) :=
  markedFamily.rlp_postcomp _ _ (rlp_bareEval A) (preservesMarked_bareEval_iff A)

include hq in
private lemma preservesMarked_forgetTensor (G : (ihomFamily (π A) algebraShape) _⦋0⦌)
    (hG : ihomFamily.PreservesMarked algebraInertEdges G) :
    ihomFamily.PreservesMarked algebraInertEdges
      ((ihomFamily.postcomp algebraShape (forgetTensor A) (forgetTensor_comp A)).app _ G) :=
  hG.postcomp (P := algebraInertEdges) _ (fun _ h _ ↦ h) fun _ _ _ hi he ↦
    isCoCartesian_map_forgetTensor A hq he ((FinPointed.inert_iff _).2 hi)

include hq in
private lemma preservesMarked_toBare (G : (ihomFamily (π A) algebraShape) _⦋0⦌)
    (hG : ihomFamily.PreservesMarked algebraInertEdges G) :
    ihomFamily.PreservesMarked algebraInertEdges
      ((ihomFamily.postcomp algebraShape (toBare A) (toBare_bareπ A)).app _ G) :=
  hG.postcomp (P := algebraInertEdges) _ (fun _ h _ ↦ h) fun _ _ _ hi he ↦
    (isCoCartesian_map_bareEval_iff A).1 ((isCoCartesian_map_forgetTensor A hq he
      ((FinPointed.inert_iff _).2 hi)).of_edge_eq rfl)

/-- The forgetful functor of commutative algebras `CAlg(Mod_A(C)) ⟶ CAlg(C)`. -/
noncomputable def algebraForget : algebraFunctors (π A) ⟶ algebraFunctors q :=
  markedFamily.postcomp algebraShape (forgetTensor A) (forgetTensor_comp A)
    (preservesMarked_forgetTensor A hq)

@[reassoc]
lemma algebraForget_ev : nerve FinPointed.{u} ◁ (algebraForget A hq ≫ markedFamily.ι q _ _) ≫
    ihomFamily.ev q algebraShape =
      nerve FinPointed.{u} ◁ markedFamily.ι (π A) _ _ ≫ ihomFamily.ev (π A) algebraShape ≫
        forgetTensor A := by
  rw [algebraForget, fullEnhancedSubcategory.map_ι, MonoidalCategory.whiskerLeft_comp_assoc,
    ihomFamily.whiskerLeft_postcomp_ev]

@[reassoc]
lemma algebraForget_evalAt (k : (nerve FinPointed.{u}) _⦋0⦌) :
    algebraForget A hq ≫ markedFamily.ι q _ _ ≫ ihomFamily.evalAt q algebraShape k =
      (markedFamily.ι (π A) _ _ ≫ ihomFamily.evalAt (π A) algebraShape k) ≫ forgetTensor A := by
  rw [algebraForget, fullEnhancedSubcategory.map_ι_assoc, ihomFamily.postcomp_evalAt,
    Category.assoc]

private lemma algebraForget_eq (t : modulesOver A ⟶ bare A) (ht : t ≫ bareπ A = π A)
    (h : t = toBare A) (hG : ∀ G : (ihomFamily (π A) algebraShape) _⦋0⦌,
      ihomFamily.PreservesMarked algebraInertEdges G → ihomFamily.PreservesMarked algebraInertEdges
        ((ihomFamily.postcomp algebraShape t ht).app _ G)) :
    algebraForget A hq = markedFamily.postcomp algebraShape t ht hG ≫
      markedFamily.postcomp algebraShape (bareEval A) (bareEval_comp A)
        fun G ↦ (preservesMarked_bareEval_iff A G).1 := by
  subst h
  rw [← cancel_mono (markedFamily.ι q _ _), algebraForget, Category.assoc,
    fullEnhancedSubcategory.map_ι, fullEnhancedSubcategory.map_ι,
    fullEnhancedSubcategory.map_ι_assoc]
  exact congrArg (_ ≫ ·) (ihomFamily.postcomp_postcomp _ _ _ _ _).symm

private lemma exists_app_postcomp_bareEval_eq (B : (algebraFunctors q) _⦋0⦌) :
    ∃ B₁, (markedFamily.postcomp algebraShape (bareEval A) (bareEval_comp A)
      fun G ↦ (preservesMarked_bareEval_iff A G).1).app _ B₁ = B := by
  have := isSplitEpi_of_rlp_monomorphisms (rlp_algebraBareEval A)
  let p := markedFamily.postcomp algebraShape (bareEval A) (bareEval_comp A)
    fun G ↦ (preservesMarked_bareEval_iff A G).1
  exact ⟨(section_ p).app _ B, congrArg (fun f : algebraFunctors q ⟶ _ ↦ f.app (op ⦋0⦌) B)
    (IsSplitEpi.id p)⟩

private lemma postcomp_eval {Y Y' : SSet.{u}} {p : Y ⟶ nerve FinPointed.{u}}
    {p' : Y' ⟶ nerve FinPointed.{u}} (t : Y ⟶ Y') (ht : t ≫ p' = p)
    (h : ∀ G : (ihomFamily p algebraShape) _⦋0⦌, ihomFamily.PreservesMarked algebraInertEdges G →
      ihomFamily.PreservesMarked algebraInertEdges
        ((ihomFamily.postcomp algebraShape t ht).app _ G))
    (k : (nerve FinPointed.{u}) _⦋0⦌) :
    markedFamily.postcomp algebraShape t ht h ≫ algebraFunctors.eval p' k =
      algebraFunctors.eval p k ≫ t := by
  rw [algebraFunctors.eval, fullEnhancedSubcategory.map_ι_assoc, ihomFamily.postcomp_evalAt,
    algebraFunctors.eval, Category.assoc]

private lemma exists_quasicategory : (algebraFunctors (bareπ A)).Quasicategory ∧
    (algebraFunctors q).Quasicategory := by
  have hq' : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have hb : CoCartesianFibration (bareπ A) := coCartesianFibration_bareπ A
  have hi : InnerFibration q := hq'.toInnerFibration
  have hi'' : InnerFibration (bareπ A) := hb.toInnerFibration
  exact ⟨inferInstance, inferInstance⟩

/-- A shortcut: the general search first tries to derive this from other structures on `q`. -/
local instance (priority := high) coCartesianFibration : CoCartesianFibration q :=
  SymmetricMonoidal.toCoCartesianFibration

/-- A universal arrow for `R` gives one for `R ≫ i`, if `i` is fully faithful. -/
private lemma exists_isUniversalArrow_of_comp {C C' D : SSet.{u}} [C.Quasicategory]
    [C'.Quasicategory] [D.Quasicategory] {R : D ⟶ C} (i : C ⟶ C') [IsFullyFaithful i] {S : D ⟶ C'}
    (hS : S = R ≫ i) {c : C _⦋0⦌} {d : D _⦋0⦌} {η : Edge c (R.app _ d)}
    (hη : IsUniversalArrow R η) :
    ∃ θ : Edge (i.app _ c) (S.app _ d), IsUniversalArrow S θ ∧ θ.edge = i.app _ η.edge := by
  subst hS
  exact ⟨η.map i, (isUniversalArrow_comp_iff i η).2 hη, rfl⟩

private lemma exists_isUniversalArrow_postcomp (c : UnitalCleavage q)
    [(algebraFunctors (π A)).Quasicategory] (B₁ : (algebraFunctors (bareπ A)) _⦋0⦌) :
    ∃ (B' : (algebraFunctors (π A)) _⦋0⦌)
      (e : Edge ((markedFamily.postcomp algebraShape (bareEval A) (bareEval_comp A)
        fun G ↦ (preservesMarked_bareEval_iff A G).1).app _ B₁) ((algebraForget A hq).app _ B')),
      IsUniversalArrow (algebraForget A hq) e ∧
      algebraFunctors.toSection B' =
        algebraFunctors.toSection B₁ ≫ (freeTensorAdjunction A c).left ∧
      ∀ k, (algebraFunctors.eval (π A) k).app _ B' = (freeTensorAdjunction A c).left.app _
          ((algebraFunctors.eval (bareπ A) k).app _ B₁) ∧
        (e.map (algebraFunctors.eval q k)).edge = (bareEval A).app _
          ((freeTensorAdjunction A c).unit.component
            ((algebraFunctors.eval (bareπ A) k).app _ B₁)).edge := by
  have hq' : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have hπ : CoCartesianFibration (π A) := coCartesianFibration_π A hq
  have hb : CoCartesianFibration (bareπ A) := coCartesianFibration_bareπ A
  have hi : InnerFibration q := hq'.toInnerFibration
  have hi' : InnerFibration (π A) := hπ.toInnerFibration
  have hi'' : InnerFibration (bareπ A) := hb.toInnerFibration
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have : (bare A).Quasicategory := quasicategory_of_innerFibration (bareπ A)
  have : (modulesOver A).Quasicategory := quasicategory_of_innerFibration (π A)
  obtain ⟨h₁, h₂⟩ := exists_quasicategory A
  have hT := rlp_algebraBareEval A
  have := IsFullyFaithful.of_rlp_monomorphisms hT
  have hG (G : (ihomFamily (π A) algebraShape) _⦋0⦌)
      (h : ihomFamily.PreservesMarked algebraInertEdges G) :
      ihomFamily.PreservesMarked algebraInertEdges ((ihomFamily.postcomp algebraShape
        (freeTensorAdjunction A c).right (freeTensorAdjunction A c).right_comp).app _ G) := by
    simpa only [freeTensorAdjunction_right] using preservesMarked_toBare A hq G h
  obtain ⟨hF, -, h⟩ := (freeTensorAdjunction A c).exists_adjunction_postcomp algebraShape
    (isIso_zigzag_freeTensorAdjunction A c) hG
  have hs := algebraForget_eq A hq _ _ (freeTensorAdjunction_right A c) hG
  obtain ⟨e, he, hk⟩ := h B₁
  obtain ⟨θ, hθ, hθe⟩ := exists_isUniversalArrow_of_comp _ hs he
  refine ⟨_, θ, hθ, algebraFunctors.toSection_postcomp _ _ hF B₁, fun k ↦ ⟨?_, ?_⟩⟩
  · exact congrArg (fun f : algebraFunctors (bareπ A) ⟶ _ ↦ f.app (op ⦋0⦌) B₁)
      (postcomp_eval _ _ hF k)
  · refine Eq.trans ?_ (congrArg ((bareEval A).app _) (hk k))
    refine (congrArg ((algebraFunctors.eval q k).app _) hθe).trans ?_
    exact congrArg (fun f : algebraFunctors (bareπ A) ⟶ X ↦ f.app (op ⦋1⦌) e.edge)
      (postcomp_eval _ _ _ k)

/-- **The free commutative algebras in `Mod_A(C)`.** The underlying commutative algebra of the free
algebra on `B` is `A ⊗ B`: the unit is given over each finite pointed set by the unit of the free
module functor. -/
theorem exists_isUniversalArrow_algebraForget (c : UnitalCleavage q)
    [(algebraFunctors (π A)).Quasicategory] (B : (algebraFunctors q) _⦋0⦌) :
    ∃ (B₁ : (algebraFunctors (bareπ A)) _⦋0⦌) (B' : (algebraFunctors (π A)) _⦋0⦌)
      (e : Edge B ((algebraForget A hq).app _ B')), IsUniversalArrow (algebraForget A hq) e ∧
      ∀ k, (algebraFunctors.eval (π A) k).app _ B' = (freeTensorAdjunction A c).left.app _
          ((algebraFunctors.eval (bareπ A) k).app _ B₁) ∧
        (e.map (algebraFunctors.eval q k)).edge = (bareEval A).app _
          ((freeTensorAdjunction A c).unit.component
            ((algebraFunctors.eval (bareπ A) k).app _ B₁)).edge := by
  obtain ⟨B₁, rfl⟩ := exists_app_postcomp_bareEval_eq A B
  obtain ⟨B', e, he, -, h⟩ := exists_isUniversalArrow_postcomp A hq c B₁
  exact ⟨B₁, B', e, he, h⟩

/-- **The free commutative algebras in `Mod_A(C)`,** in terms of sections: if `s` is a section of
the functor to underlying objects, then the free commutative algebra on `B` is the composite of `B`
with the free module functor. -/
theorem exists_isUniversalArrow_algebraForget_of_section (c : UnitalCleavage q)
    [(algebraFunctors (π A)).Quasicategory] {s : X ⟶ bare A} (hs : s ≫ bareEval A = 𝟙 X)
    (B : (algebraFunctors q) _⦋0⦌) :
    ∃ (B' : (algebraFunctors (π A)) _⦋0⦌) (e : Edge B ((algebraForget A hq).app _ B')),
      IsUniversalArrow (algebraForget A hq) e ∧
      algebraFunctors.toSection B' =
        algebraFunctors.toSection B ≫ s ≫ (freeTensorAdjunction A c).left ∧
      ∀ k, (e.map (algebraFunctors.eval q k)).edge = (bareEval A).app _
          ((freeTensorAdjunction A c).unit.component
            (s.app _ ((algebraFunctors.eval q k).app _ B))).edge := by
  have hs' : s ≫ bareπ A = q := by rw [← bareEval_comp, reassoc_of% hs]
  obtain ⟨B₁, hB₁⟩ := algebraFunctors.exists_toSection_eq (q := bareπ A)
    (algebraFunctors.toSection B ≫ s)
    (by rw [Category.assoc, hs', algebraFunctors.toSection_comp]) fun k l e he ↦ by
      refine (isCoCartesian_map_bareEval_iff A).1
        ((algebraFunctors.isCoCartesian_map_toSection B e he).of_edge_eq ?_)
      exact (congrArg (fun f ↦ f.app (op ⦋1⦌) ((algebraFunctors.toSection B).app _ e.edge))
        hs).symm
  obtain rfl : (markedFamily.postcomp algebraShape (bareEval A) (bareEval_comp A)
      fun G ↦ (preservesMarked_bareEval_iff A G).1).app _ B₁ = B :=
    algebraFunctors.toSection_injective (by
      rw [algebraFunctors.toSection_postcomp, hB₁, Category.assoc, hs, Category.comp_id])
  obtain ⟨B', e, he, hB', h⟩ := exists_isUniversalArrow_postcomp A hq c B₁
  refine ⟨B', e, he, by rw [hB', hB₁, Category.assoc], fun k ↦ (h k).2.trans ?_⟩
  have hk : (algebraFunctors.eval (bareπ A) k).app _ B₁ =
      s.app _ ((algebraFunctors.eval q k).app _ ((markedFamily.postcomp algebraShape (bareEval A)
        (bareEval_comp A) fun G ↦ (preservesMarked_bareEval_iff A G).1).app _ B₁)) := by
    rw [← algebraFunctors.toSection_app, ← algebraFunctors.toSection_app]
    exact congrArg (fun f ↦ f.app (op ⦋0⦌) k) hB₁
  exact congrArg (fun x ↦ (bareEval A).app _ ((freeTensorAdjunction A c).unit.component x).edge) hk

/-- The functor which sends a commutative algebra in `Mod_A(C)` to its underlying commutative
algebra has a left adjoint. -/
theorem exists_adjunction_algebraForget [(algebraFunctors (π A)).Quasicategory]
    [(algebraFunctors q).Quasicategory] :
    ∃ L : (⟨algebraFunctors q, inferInstance⟩ : QCat.{u}) ⟶ ⟨algebraFunctors (π A), inferInstance⟩,
      Nonempty (Bicategory.Adjunction L (ObjectProperty.homMk (algebraForget A hq))) := by
  have hq' : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  obtain ⟨c⟩ := CoCartesianFibration.nonempty_unitalCleavage q
  have hπ : CoCartesianFibration (π A) := coCartesianFibration_π A hq
  have hb : CoCartesianFibration (bareπ A) := coCartesianFibration_bareπ A
  have : InnerFibration q := hq'.toInnerFibration
  have hi' : InnerFibration (π A) := hπ.toInnerFibration
  have hi'' : InnerFibration (bareπ A) := hb.toInnerFibration
  have : (bare A).Quasicategory := quasicategory_of_innerFibration (bareπ A)
  have : (modulesOver A).Quasicategory := quasicategory_of_innerFibration (π A)
  have h₁ := (exists_quasicategory A).1
  have hG (G : (ihomFamily (π A) algebraShape) _⦋0⦌)
      (h : ihomFamily.PreservesMarked algebraInertEdges G) :
      ihomFamily.PreservesMarked algebraInertEdges ((ihomFamily.postcomp algebraShape
        (freeTensorAdjunction A c).right (freeTensorAdjunction A c).right_comp).app _ G) := by
    simpa only [freeTensorAdjunction_right] using preservesMarked_toBare A hq G h
  obtain ⟨hF, ⟨a⟩, -⟩ := (freeTensorAdjunction A c).exists_adjunction_postcomp algebraShape
    (isIso_zigzag_freeTensorAdjunction A c) hG
  have hs := algebraForget_eq A hq _ _ (freeTensorAdjunction_right A c) hG
  obtain ⟨M, ⟨b⟩, -⟩ := moduleFamily.exists_adjoint_inverse
    (QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
      (X := ⟨algebraFunctors (bareπ A), inferInstance⟩) (Y := ⟨algebraFunctors q, inferInstance⟩)
      (p := ObjectProperty.homMk _) (rlp_algebraBareEval A))
  have h : (ObjectProperty.homMk (algebraForget A hq) :
      (⟨algebraFunctors (π A), inferInstance⟩ : QCat.{u}) ⟶ ⟨algebraFunctors q, inferInstance⟩) =
      (ObjectProperty.homMk _ : _ ⟶ (⟨algebraFunctors (bareπ A), inferInstance⟩ : QCat.{u})) ≫
        ObjectProperty.homMk _ := ObjectProperty.hom_ext _ hs
  exact h ▸ ⟨_, ⟨b.comp a⟩⟩

include hq in
/-- The forgetful functor from `Mod_A(C)^⊗` is conservative. -/
theorem isEquivalence_of_map_forgetTensor {x y : (modulesOver A) _⦋0⦌} (e : Edge x y)
    (he : (e.map (forgetTensor A)).IsEquivalence) : e.IsEquivalence := by
  have hq' : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have hb : CoCartesianFibration (bareπ A) := coCartesianFibration_bareπ A
  have hi : InnerFibration q := hq'.toInnerFibration
  have hi'' : InnerFibration (bareπ A) := hb.toInnerFibration
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have : (bare A).Quasicategory := quasicategory_of_innerFibration (bareπ A)
  have ht' : CoCartesianFibration (toAlgebra q) := coCartesianFibration_toAlgebra hq
  have ht : InnerFibration (toAlgebra q) := ht'.toInnerFibration
  have hi' : InnerFibration (π A) := .of_isPullback (isPullback A)
  have := IsFullyFaithful.of_rlp_monomorphisms (rlp_bareEval A)
  have h₁ : (e.map (toBare A)).IsEquivalence :=
    (Edge.isEquivalence_map_iff_of_isFullyFaithful (bareEval A) _).1 (he.of_edge_eq rfl)
  have h₂ : (e.map (toModuleFamily A)).IsEquivalence := by
    refine isEquivalence_of_map_forgetAction _ ((h₁.map (bareι A)).of_edge_eq ?_)
    exact congrArg (fun f ↦ f.app (op ⦋1⦌) e.edge) (toBare_bareι A)
  rw [Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map _ (π A)]
  refine ⟨(Edge.isCoCartesian_iff_map_of_isPullback (isPullback A) e).2
    (h₂.isCoCartesian (toAlgebra q)), (h₁.map (bareπ A)).of_edge_eq ?_⟩
  exact congrArg (fun f ↦ f.app (op ⦋1⦌) e.edge) (toBare_bareπ A)

include hq in
/-- The forgetful functor of commutative algebras is conservative. -/
theorem isEquivalence_of_map_algebraForget {B B' : (algebraFunctors (π A)) _⦋0⦌} (e : Edge B B')
    (he : (e.map (algebraForget A hq)).IsEquivalence) : e.IsEquivalence := by
  have := modulesOver.symmetricMonoidal A hq
  refine algebraFunctors.isEquivalence_of_evalAt_one e (isEquivalence_of_map_forgetTensor A hq _ ?_)
  refine (he.map (algebraFunctors.eval q (FinPointed.mk 1).vertex)).of_edge_eq ?_
  exact congrArg (fun f ↦ f.app (op ⦋1⦌) e.edge) (algebraForget_evalAt A hq _)

include hq in
/-- The forgetful functor from `Mod_A(C)^⊗` preserves realizations in the fibres. -/
theorem isColimitCocone_comp_forgetTensor {n : (nerve FinPointed.{u}) _⦋0⦌}
    {φ : join simplicialShape.{u} Δ[0] ⟶ modulesOver A} (hn : φ ≫ π A = const n)
    (hφ : IsColimitCocone φ) : IsColimitCocone (φ ≫ forgetTensor A) := by
  rw [forgetTensor_eq_evalAt]
  exact isColimitCocone_comp_evalAt A hq hn hφ _

/-- **The Barr–Beck condition for commutative algebras in `Mod_A(C)`.** -/
theorem isBarrBeck_algebraForget : IsBarrBeck (algebraForget A hq) := by
  have hr := hasFiberwiseRealizations_π A hq
  have hπ := coCartesianFibration_π A hq
  let z : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hz {W : SSet.{u}} (f : W ⟶ Δ[0]) : f = const z := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hq' : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have key (φ : join simplicialShape.{u} Δ[0] ⟶ algebraFunctors (π A)) (hφ : IsColimitCocone φ) :
      IsColimitCocone (φ ≫ algebraForget A hq) := by
    refine markedFamily.isColimitCocone_of_forall_evalAt (z := z) (hz _) fun k ↦ ?_
    have h := markedFamily.isColimitCocone_comp_evalAt hr hφ (hz _) k
    rw [Category.assoc, algebraForget_evalAt, ← Category.assoc]
    refine isColimitCocone_comp_forgetTensor A hq (n := k) ?_ h
    have h' := ihomFamily.evalAt_comp (q := π A) (f := algebraShape)
      (d := φ ≫ markedFamily.ι (π A) _ _) (z := z) (hz _) k
    exact h'
  refine ⟨fun _ _ e he ↦ isEquivalence_of_map_algebraForget A hq e he, fun p _ ↦ ?_,
    fun φ _ hφ ↦ key φ hφ⟩
  obtain ⟨ψ, h₁, h₂, -⟩ := markedFamily.exists_isColimitCocone_evalAt hr p (hz _)
  exact ⟨ψ, h₁, h₂⟩

end modulesOver

end SSet
