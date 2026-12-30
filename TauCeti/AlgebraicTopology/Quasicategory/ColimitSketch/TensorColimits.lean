/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Pushforward
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.StrictModel
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidProduct
public import TauCeti.AlgebraicTopology.Quasicategory.SymmetricMonoidal
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families

/-!
# Symmetric monoidal quasicategories whose tensor product preserves colimits

Let `q : C^⊗ ⟶ N(Fin_*)` be a symmetric monoidal quasicategory with underlying quasicategory `C`.
If the functors `a ⊗ -` preserve colimits of given shapes, then so do, in each variable, the
operations of the strict model of `q`, a functor from finite pointed sets to quasicategories.

## Main definitions

* `SSet.PreservesTensorColimits K q`: the functors `a ⊗ -` preserve colimits.

## Main results

* `SSet.strictModel.isCategoricalEquivalence_segal`: the Segal maps of the strict model are
  equivalences.
* `SSet.PreservesTensorColimits.preservesProductColimits`: the strict model is a homotopy
  commutative monoid whose multiplication preserves colimits in each variable.

## References

* J. Lurie, *Higher Algebra*, Definition 3.1.1.18.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MorphismProperty Opposite Simplicial
  TauCeti Limits

namespace SSet

variable {ι : Type w'} (K : ι → SSet.{u}) {X : SSet.{u}} (q : X ⟶ nerve FinPointed.{u})

/-- **Tensor products preserve colimits.** For each object `a` of the underlying quasicategory `C`,
the functor `a ⊗ -` preserves colimits of the shapes `K`. We express this functor as a pushforward
along the fold map `⟨2⟩ ⟶ ⟨1⟩` of a family `s` of objects over `⟨2⟩` with components `a` and the
identity. -/
@[expose]
def PreservesTensorColimits : Prop :=
  ∀ a : (fiber q (FinPointed.mk 1).vertex : SSet) _⦋0⦌,
    ∃ (s : (fiber q (FinPointed.mk 1).vertex : SSet) ⟶ X)
      (t : (fiber q (FinPointed.mk 1).vertex : SSet) ⟶ (fiber q (FinPointed.mk 1).vertex : SSet)),
      IsCoCartesianPushforward q (nerve.edgeMk (FinPointed.ρ (n := .mk 2) (0 : Fin 2))) s
        (const a) ∧
      IsCoCartesianPushforward q (nerve.edgeMk (FinPointed.ρ (n := .mk 2) (1 : Fin 2))) s (𝟙 _) ∧
      IsCoCartesianPushforward q (nerve.edgeMk (FinPointed.fold (.mk 2))) s t ∧
      PreservesColimitsOfShapes K t

namespace strictModel

variable [CoCartesianFibration q]

/-- Evaluation is a categorical equivalence. -/
lemma isCategoricalEquivalence_eval (n : FinPointed.{u}) : QCat.IsCategoricalEquivalence
    (X := ⟨(strictModel q).obj n, inferInstance⟩) (Y := ⟨fiber q n.vertex, inferInstance⟩)
      (ObjectProperty.homMk (eval q n)) :=
  .of_rlp_monomorphisms (rlp_eval q n)

variable {q} in
/-- Families of objects over `⟨n⟩` lift to the strict model, and their pushforwards are given by
the maps of the strict model. -/
lemma exists_lift {T : SSet.{u}} {m : FinPointed.{u}} (s : T ⟶ X)
    (hs : s ≫ q = const m.vertex) : ∃ s' : T ⟶ (strictModel q).obj m,
      s' ≫ eval q m ≫ (fiber q m.vertex).ι = s ∧ ∀ {n : FinPointed.{u}} (f : m ⟶ n)
        (g : T ⟶ (fiber q n.vertex : SSet)),
        IsCoCartesianPushforward q (nerve.edgeMk f) s g →
          EquivalentFunctors (s' ≫ (strictModel q).map f ≫ eval q n) g := by
  let s₁ : T ⟶ (fiber q m.vertex : SSet) := fiber.lift s q _ hs
  have hs₁ : s₁ ≫ (fiber q m.vertex).ι = s := fiber.lift_ι _ _ _ _
  have := rlp_eval q m (initial.to T) (.infer_property _)
  have sq : CommSq (initial.to _) (initial.to T) (eval q m) s₁ := ⟨initialIsInitial.hom_ext _ _⟩
  refine ⟨sq.lift, (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (fiber q m.vertex).ι) sq.fac_right).trans hs₁), fun {n} f g hg ↦ ?_⟩
  obtain ⟨F⟩ := CoCartesianFibration.exists_transport q (nerve.edgeMk f)
  have : Quasicategory (fiber q n.vertex : SSet) := inferInstance
  have h₁ : EquivalentFunctors (eval q m ≫ F.functor) ((strictModel q).map f ≫ eval q n) :=
    EquivalentFunctors.iff_exists_edge.2 (exists_isEquivalence_map_eval q f F)
  have h₂ := F.isCoCartesianPushforward s₁
  rw [hs₁] at h₂
  refine (h₁.symm.comp_left sq.lift).trans ?_
  rw [sq.fac_right_assoc]
  exact h₂.equivalentFunctors hg

/-- **The Segal condition for the strict model.** -/
theorem isCategoricalEquivalence_segal (hq : IsSegal q) (n : FinPointed.{u}) :
    QCat.IsCategoricalEquivalence (X := ⟨(strictModel q).obj n, inferInstance⟩)
      (Y := ⟨piObj fun _ : Fin n.len ↦ (strictModel q).obj (.mk 1), inferInstance⟩)
        (ObjectProperty.homMk (piObj.lift fun i ↦ (strictModel q).map (FinPointed.ρ i))) := by
  let C : SSet.{u} := fiber q (FinPointed.mk 1).vertex
  have hC : Quasicategory C := inferInstance
  let T (i : Fin n.len) : CoCartesianTransport q (nerve.edgeMk (FinPointed.ρ i)) :=
    (CoCartesianFibration.exists_transport q _).some
  -- The product of the transports, for the elementwise product.
  let A : Fin n.len → SSet.{u} := fun _ ↦ C
  let hA : IsLimit (Fan.mk (piObj A) (piObj.proj A)) := Fan.IsLimit.mk _
    (fun s ↦ piObj.lift s.proj) (fun _ _ ↦ rfl) fun _ _ h ↦ piObj.hom_ext h
  let c : piObj A ≅ ∏ᶜ A := hA.conePointUniqueUpToIso (limit.isLimit _)
  have hc (i) : c.hom ≫ Pi.π A i = piObj.proj A i :=
    hA.conePointUniqueUpToIso_hom_comp (limit.isLimit _) ⟨i⟩
  have hT : CoCartesianTransport.piFunctor T ≫ c.inv = piObj.lift fun i ↦ (T i).functor := by
    rw [Iso.comp_inv_eq]
    refine Pi.hom_ext _ _ fun i ↦ ?_
    refine (CoCartesianTransport.piFunctor_π T i).trans (.trans ?_ (Category.assoc _ _ _).symm)
    rw [hc]
    rfl
  have h₁ : QCat.IsCategoricalEquivalence (X := ⟨fiber q n.vertex, inferInstance⟩)
      (Y := ⟨piObj A, inferInstance⟩)
        (ObjectProperty.homMk (piObj.lift fun i ↦ (T i).functor)) := by
    rw [← hT]
    exact (hq.isCategoricalEquivalence_piFunctor T).comp
      (@QCat.IsCategoricalEquivalence.of_isIso ⟨∏ᶜ A, inferInstance⟩ ⟨piObj A, inferInstance⟩
        (ObjectProperty.homMk c.inv) ⟨ObjectProperty.homMk c.hom,
          ObjectProperty.hom_ext _ c.inv_hom_id, ObjectProperty.hom_ext _ c.hom_inv_id⟩)
  have h₂ : QCat.IsCategoricalEquivalence
      (X := ⟨piObj fun _ : Fin n.len ↦ (strictModel q).obj (.mk 1), inferInstance⟩)
      (Y := ⟨piObj A, inferInstance⟩)
        (ObjectProperty.homMk (piObj.map fun _ ↦ eval q (.mk 1))) := by
    refine .of_rlp_monomorphisms fun U V i hi ↦ ⟨fun {f g} sq ↦ ?_⟩
    have sq' (j : Fin n.len) : CommSq (f ≫ piObj.proj _ j) i (eval q (.mk 1))
        (g ≫ piObj.proj _ j) := ⟨congrArg (· ≫ piObj.proj _ j) sq.w⟩
    have (j : Fin n.len) : (sq' j).HasLift := (rlp_eval q (.mk 1) i hi).sq_hasLift (sq' j)
    exact ⟨⟨piObj.lift fun j ↦ (sq' j).lift, piObj.hom_ext fun j ↦ (sq' j).fac_left,
      piObj.hom_ext fun j ↦ (sq' j).fac_right⟩⟩
  have h₃ := (isCategoricalEquivalence_eval q n).comp h₁
  have h₄ : EquivalentFunctors (eval q n ≫ piObj.lift fun i ↦ (T i).functor)
      ((piObj.lift fun i ↦ (strictModel q).map (FinPointed.ρ i)) ≫
        piObj.map fun _ ↦ eval q (.mk 1)) :=
    EquivalentFunctors.piObjLift (f := fun i ↦ eval q n ≫ (T i).functor)
      (g := fun i ↦ (strictModel q).map (FinPointed.ρ i) ≫ eval q (.mk 1)) fun i ↦
        EquivalentFunctors.iff_exists_edge.2 (exists_isEquivalence_map_eval q _ (T i))
  obtain ⟨α, hα⟩ := EquivalentFunctors.iff_exists_edge.1 h₄
  exact h₂.of_comp_right (h₃.of_isEquivalence α hα)

end strictModel

variable {K q} in
/-- **The operations of the strict model preserve colimits in each variable.** -/
theorem PreservesTensorColimits.preservesProductColimits [CoCartesianFibration q]
    (h : PreservesTensorColimits K q) : PreservesProductColimits K (strictModel q) := by
  intro a
  obtain ⟨s, t, h₀, h₁, h₂, ht⟩ := h ((strictModel.eval q (.mk 1)).app _ a)
  obtain ⟨s', -, hs'⟩ := strictModel.exists_lift s h₀.comp_eq
  have he := strictModel.isCategoricalEquivalence_eval q (.mk 1)
  let e := strictModel.eval q (.mk 1)
  have : Quasicategory (fiber q (FinPointed.mk 1).vertex : SSet) := inferInstance
  refine ⟨e ≫ s', EquivalentFunctors.of_comp_right (k := e) he ?_,
    EquivalentFunctors.of_comp_right (k := e) he ?_, ?_⟩
  · refine (((hs' _ _ h₀).comp_left e)).trans (.of_eq ?_)
    exact (comp_const _ _).trans (const_comp _ _).symm
  · refine (((hs' _ _ h₁).comp_left e)).trans (.of_eq ?_)
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact .of_comp_right he ((((hs' _ _ h₂).comp_left e).preservesColimitsOfShapes_iff K).2
      ((he.preservesColimitsOfShapes K).comp ht))

end SSet

end
