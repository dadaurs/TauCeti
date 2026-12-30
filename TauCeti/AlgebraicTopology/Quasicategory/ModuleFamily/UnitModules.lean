/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.SelfAlgebra
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.UnitAlgebra
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Functors
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.RelativeEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction

/-!
# Modules over the unit algebra

Let `C` be a symmetric monoidal quasicategory and let `A` be a commutative algebra such that the
section `n ↦ A(n)` sends all edges to coCartesian edges. This says that the unit map `1 ⟶ A` is an
equivalence. We show that the free module functor and the forgetful functor are mutually inverse
equivalences between `C` and `Mod_A(C)`, and that the forgetful functor `Mod_A(C)^⊗ ⟶ C^⊗` is
symmetric monoidal.

## Main results

* `SSet.modulesOver.isEquivalence_counit_of_isUnit`: every module over `A` is free.
* `SSet.modulesOver.isEquivalence_unit_of_isUnit`: the unit of the adjunction is an equivalence.
* `SSet.modulesOver.forgetUnit`: the forgetful functor as a symmetric monoidal functor.

## References

* J. Lurie, *Higher Algebra*, Proposition 3.4.2.1.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet.modulesOver

open HomotopyCategory moduleFamily

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} (A : (commAlgebras q : SSet) _⦋0⦌)

/-- A commutative algebra is a unit algebra if it sends all maps of finite pointed sets to
coCartesian edges. -/
@[expose]
def IsUnit : Prop := ∀ ⦃m n : (nerve FinPointed.{u}) _⦋0⦌⦄ (e : Edge m n),
  (e.map (algebraSection A)).IsCoCartesian q

variable {A}

/-- The values of an object without action on the maps between copies of the algebra. -/
private lemma isCoCartesian_evalHom_bareι (hA : IsUnit A) (x : (bare A) _⦋0⦌)
    {k k' : FinPointed.{u}} (f : k ⟶ k') :
    (evalHom ((bareι A).app _ x) (nullShape.map f)).IsCoCartesian q := by
  have h : bareι A ≫ markedFamily.ι q _ _ ≫ ihomFamily.restr q (nerveMap nullShape.{u}) rfl =
      (bareπ A ≫ CartesianMonoidalCategory.lift (const A) (𝟙 (nerve FinPointed.{u}))) ≫
        algebraFamily q ≫ markedFamily.ι q _ _ := by
    have h := congrArg (· ≫ markedFamily.ι q _ _) (isPullback_bareι A).w
    simp only [Category.assoc] at h
    exact (congrArg (bareι A ≫ ·) (markedFamily.restr_ι _ _ fun _ h ↦ h)).symm.trans
      (h.trans (by simp only [Category.assoc]))
  have h₁ := (MonoidalCategory.whiskerLeft_comp_assoc (nerve FinPointed.{u})
    (bareι A ≫ markedFamily.ι q _ _) (ihomFamily.restr q (nerveMap nullShape.{u}) rfl)
      (ihomFamily.ev q (moduleShape (nullShape ⋙ linear.{u})))).symm.trans
    ((congrArg (fun f ↦ nerve FinPointed.{u} ◁ f ≫ ihomFamily.ev q _) h).trans
      (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _))
  have h₂ := h₁.trans (congrArg (_ ◁ _ ≫ ·) (algebraFamilyOf_ev q (nullShape ⋙ linear.{u})))
  have h₃ := (congrArg (_ ◁ _ ≫ ·) (ihomFamily.whiskerLeft_restr_ev _ _)).symm.trans h₂
  refine (hA (((nerve.edgeMk f).tensor ((Edge.id x).map (bareπ A))).map
    (moduleShape (nullShape ⋙ linear.{u})))).of_edge_eq ?_
  refine .trans ?_ ((congrArg (fun g ↦ g.app (op ⦋1⦌)
    ((nerve.edgeMk f).edge, (Edge.id x).edge)) h₃).symm.trans ?_)
  · rfl
  · have hf : (nerveMap nullShape.{u}).app (op ⦋1⦌) (nerve.edgeMk f).edge =
        (nerve.edgeMk (nullShape.map f)).edge :=
      congrArg Edge.edge (nerve.edgeMk_map_nerveMap _ _)
    exact congrArg₂ (fun z z' ↦ (ihomFamily.ev q (moduleShape linear)).app (op ⦋1⦌) (z, z')) hf 
        (σ_naturality_apply (bareι A ≫ markedFamily.ι q _ _) 0 x)

variable [SymmetricMonoidal q]

attribute [local instance high] modulesOver.coCartesianFibration

/-- Tensor products with a unit algebra: the map from the object to the pair of the algebra and the
object is coCartesian. -/
theorem isCoCartesian_evalHom_insertUnit_of_isUnit (hA : IsUnit A)
    (G : (moduleFamily q linear.{u}) _⦋0⦌) (n : (nerve FinPointed.{u}) _⦋0⦌)
    (hG : (restr q nullShape linear).app _ G = (base A).app _ n) :
    (evalHom G insertUnit).IsCoCartesian q := by
  have h : yonedaEquiv.symm G ≫ restr q nullShape linear = yonedaEquiv.symm n ≫ base A :=
    yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hG])
  have h' : (bareι A).app _ (yonedaEquiv ((isPullback_bareι A).lift _ _ h)) = G := by
    rw [← yonedaEquiv_comp, (isPullback_bareι A).lift_fst, Equiv.apply_symm_apply]
  exact h' ▸ isCoCartesian_of_unit _ (isCoCartesian_evalHom_bareι hA _ _)

/-- **Every module over a unit algebra is free.** -/
theorem isEquivalence_counit_of_isUnit (hA : IsUnit A) (hq : HasFiberwiseRealizations q)
    (c : UnitalCleavage q) (M : (modulesOver A) _⦋0⦌) :
    Edge.IsEquivalence ((freeTensorAdjunction A c).counit.component M) := by
  have hc : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have hi : InnerFibration q := hc.toInnerFibration
  have : X.Quasicategory := quasicategory_of_innerFibration q
  refine isEquivalence_of_map_forgetTensor A hq _ ?_
  let N := (toModuleFamily A).app _ M
  have h₀ := congrArg (fun f ↦ (freeAdjunction c).left.app (op ⦋0⦌) (f.app _ N))
    (freeAdjunction_right c)
  let ε : Edge ((freeAdjunction c).left.app _ ((forgetAction q).app _ N)) N :=
    ((freeAdjunction c).counit.component N).ofEq h₀ rfl
  have hε : ε.edge = ((freeAdjunction c).counit.component N).edge := Edge.ofEq_edge _ h₀ rfl
  have hu : (evalHom ((forgetAction q).app _ N) insertUnit).IsCoCartesian q := by
    refine isCoCartesian_of_unit _ ?_
    have h := isCoCartesian_evalHom_bareι hA ((toBare A).app _ M) (incl (.mk 0) false)
    have h' : (bareι A).app _ ((toBare A).app _ M) = (forgetAction q).app _ N :=
      congrArg (fun f ↦ f.app (op ⦋0⦌) M) (toBare_bareι A)
    exact h' ▸ h
  have key := (isEquivalence_map_evalMod_iff c (Edge.id _) ε hε
    (.mk (Edge.CompStruct.idComp ε).simplex ((Edge.CompStruct.d₂ _).trans ?_)
      (Edge.CompStruct.d₀ _) (Edge.CompStruct.d₁ _)) hu).1
      ((Edge.isEquivalence_id _).map _)
  · refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 key
    refine (congrArg ((markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _
      ((nerveMap linear).app _ modVertex)).app _)
        (hε.trans (toModuleFamily_counit_component_edge A c M).symm)).trans ?_
    exact (congrArg (fun f ↦ f.app (op ⦋1⦌)
      ((freeTensorAdjunction A c).counit.component M).edge) (forgetTensor_eq_evalAt A)).symm
  · exact (σ_naturality_apply (freeAdjunction c).left 0 _).symm

/-- **The free modules over a unit algebra.** The unit of the adjunction is an equivalence. -/
theorem isEquivalence_unit_of_isUnit (hA : IsUnit A)
    (c : UnitalCleavage q) (x : (bare A) _⦋0⦌) :
    Edge.IsEquivalence ((freeTensorAdjunction A c).unit.component x) := by
  have hc : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have hi : InnerFibration q := hc.toInnerFibration
  have hb : CoCartesianFibration (bareπ A) := coCartesianFibration_bareπ A
  have hi' : InnerFibration (bareπ A) := hb.toInnerFibration
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have : (bare A).Quasicategory := quasicategory_of_innerFibration (bareπ A)
  have := quasicategory_of_innerFibration (moduleFamily.π q (𝟭 MarkedFinPointed.{u}))
  have := IsFullyFaithful.of_rlp_monomorphisms (rlp_bareEval A)
  let G := (bareι A).app _ x
  let N := (freeAdjunction c).left.app _ G
  have h₀ := congrArg (fun f ↦ (freeAdjunction c).left.app (op ⦋0⦌) (f.app _ N))
    (freeAdjunction_right c)
  let ε : Edge ((freeAdjunction c).left.app _ ((forgetAction q).app _ N)) N :=
    ((freeAdjunction c).counit.component N).ofEq h₀ rfl
  have hε : ε.edge = ((freeAdjunction c).counit.component N).edge := Edge.ofEq_edge _ h₀ rfl
  have h₁ := congrArg (fun f ↦ f.app (op ⦋0⦌) N) (freeAdjunction_right c)
  let η : Edge G ((forgetAction q).app _ N) := ((freeAdjunction c).unit.component G).ofEq rfl h₁
  have hη : η.edge = ((freeAdjunction c).unit.component G).edge := Edge.ofEq_edge _ rfl h₁
  obtain ⟨φ, hφ⟩ := homMk_surjective (homMk (η.map (freeAdjunction c).left) ≫ homMk ε)
  have hφ' : φ.IsEquivalence := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2
    (hφ ▸ isIso_homMk_comp_homMk_of_edge_eq
      (e := ((freeAdjunction c).unit.component G).map (freeAdjunction c).left)
      (f := (freeAdjunction c).counit.component N)
      (congrArg ((freeAdjunction c).left.app _) hη.symm) hε.symm
        ((freeAdjunction c).zigzag_def G ▸ isIso_zigzag_freeAdjunction c G))
  have key := (isEquivalence_map_evalMod_iff c η φ hε ((homMk_comp_homMk_eq_iff _ _ _).1
    hφ.symm).some (isCoCartesian_of_unit _ (isCoCartesian_evalHom_bareι hA x _))).2 (hφ'.map _)
  refine (Edge.isEquivalence_map_iff_of_isFullyFaithful (bareEval A) _).1
    ((Edge.isEquivalence_iff_of_edge_eq ?_).1 key)
  rw [bareEval_def]
  exact congrArg ((evalMod q).app _) (hη.trans
    (bareι_unit_component_edge A c x).symm)

/-- **The forgetful functor from the modules over a unit algebra is symmetric monoidal.** -/
theorem isCoCartesian_map_forgetTensor_of_isUnit (hA : IsUnit A) (hq : HasFiberwiseRealizations q)
    {M N : (modulesOver A) _⦋0⦌} {e : Edge M N} (he : e.IsCoCartesian (π A)) :
    (e.map (forgetTensor A)).IsCoCartesian q := by
  have hc : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have hπ : CoCartesianFibration (π A) := coCartesianFibration_π A hq
  have hb : CoCartesianFibration (bareπ A) := coCartesianFibration_bareπ A
  obtain ⟨c⟩ := CoCartesianFibration.nonempty_unitalCleavage q
  have h := (freeTensorAdjunction A c).isCoCartesian_map_right
    (isIso_zigzag_freeTensorAdjunction A c) (isEquivalence_unit_of_isUnit hA c)
    (isEquivalence_counit_of_isUnit hA hq c) he
  refine (isCoCartesian_map_bareEval A h).of_edge_eq ?_
  rw [forgetTensor_def]
  exact congrArg (fun f ↦ (f ≫ bareEval A).app (op ⦋1⦌) e.edge) (freeTensorAdjunction_right A c)

variable (A) in
/-- The forgetful functor `Mod_A(C)^⊗ ⟶ C^⊗` for a unit algebra `A`. -/
@[expose, simps]
noncomputable def forgetUnit (hA : IsUnit A) (hq : HasFiberwiseRealizations q) :
    CoCartesianFunctor (π A) q where
  hom := forgetTensor A
  hom_comp := forgetTensor_comp A
  isCoCartesian_map _ h := isCoCartesian_map_forgetTensor_of_isUnit hA hq h

end SSet.modulesOver
