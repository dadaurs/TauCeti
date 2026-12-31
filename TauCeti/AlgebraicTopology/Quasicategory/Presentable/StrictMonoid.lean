/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.AssociatedAlgebra
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentablyMonoidal
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidULift
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.WeightedNerve
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.SegalUnstraightening
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.TensorClosed

/-!
# Strict diagrams and presentably symmetric monoidal quasicategories

Let `M` be a strict diagram of quasicategories indexed by finite pointed sets which satisfies the
Segal condition. Its total space is a symmetric monoidal quasicategory. We show that it is
`κ`-presentably symmetric monoidal if the underlying quasicategory `M⟨1⟩` is `κ`-presentable, the
maps of `M` preserve small colimits in each variable, and they send tuples of `κ`-compact objects
to tuples of `κ`-compact objects. Conversely, the strict model of a `κ`-presentably symmetric
monoidal quasicategory has the last property.

## Main results

* `SSet.PreservesProductColimits.of_isMultilinearMonoid`
* `SSet.IsSegalDiagram.isCardinalPresentablyMonoidal_π`
* `SSet.IsCardinalPresentablyMonoidal.preservesCompactTuples_strictModel`

## References

* J. Lurie, *Higher Algebra*, Remark 2.4.2.6 and §4.8.1.
-/

public section

universe w' u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SSet.InfinityOperad SSet.SymmetricMonoidal

open Functor.weightedNerve (π ι ι_π fiberIso fiberIso_inv_ι fiberIso_hom_ι transport
  transport_functor)

namespace SSet

open QCat

private lemma ρ_one : FinPointed.ρ (n := .mk.{u} 1) (0 : Fin 1) = 𝟙 _ := by
  ext x
  rw [FinPointed.ρ_toFun]
  fin_cases x <;> rfl

section

variable {ι' : Type w'} {K : ι' → SSet.{u}} {M : FinPointed.{u} ⥤ SSet.{u}}
  [∀ n, Quasicategory (M.obj n)]

/-- If the operations of a strict Segal diagram preserve colimits in each variable, then so does
the multiplication by each object. -/
theorem PreservesProductColimits.of_isMultilinearMonoid (hS : IsSegalDiagram M)
    (h : IsMultilinearMonoid K M) : PreservesProductColimits K M := by
  intro a
  obtain ⟨g, hg, hg'⟩ := (isMultilinearMonoid_iff K M).1 h (FinPointed.fold (.mk 2)) (0 : Fin 1)
  obtain ⟨G, -, hG⟩ := (hS (.mk 2)).exists_equivalentFunctors
  let l (j : Fin 2) : M.obj (.mk 1) ⟶ M.obj (.mk 1) := if j = 0 then const a else 𝟙 _
  let s : M.obj (.mk 1) ⟶ M.obj (.mk 2) := piObj.lift l ≫ G
  have hs (j : Fin 2) : EquivalentFunctors (s ≫ M.map (FinPointed.ρ (n := .mk 2) j)) (l j) := by
    have h₁ := (hG.comp_left (piObj.lift l)).comp_right (piObj.proj _ j)
    rw [Category.comp_id, piObj.lift_proj, Category.assoc, Category.assoc] at h₁
    refine .trans (.of_eq ?_) h₁
    rw [Category.assoc]
    refine congrArg (piObj.lift l ≫ G ≫ ·) ?_
    exact (piObj.lift_proj (fun i ↦ M.map (FinPointed.ρ (n := .mk 2) i)) j).symm
  refine ⟨s, hs 0, hs 1, ?_⟩
  let P := FinPointed.Hom.Over (FinPointed.fold.{u} (.mk 2)) (0 : Fin 1)
  let lP : M.obj (.mk 1) ⟶ piObj fun _ : P ↦ M.obj (.mk 1) := piObj.lift fun i ↦ l i.val
  have h₁ : EquivalentFunctors (s ≫ M.map (FinPointed.fold (.mk 2))) (lP ≫ g) := by
    have h₂ := EquivalentFunctors.comp_left (f := M.map (FinPointed.fold (.mk 2)) ≫
      M.map (FinPointed.ρ (0 : Fin 1))) hg' s
    refine .trans (.of_eq ?_) (h₂.trans ?_)
    · rw [ρ_one, M.map_id, Category.comp_id]
    · rw [← Category.assoc]
      refine EquivalentFunctors.comp_right ?_ g
      exact .piObjLift (f := fun i ↦ s ≫ fiberProjections M (FinPointed.fold (.mk 2)) (0 : Fin 1) i)
        fun i ↦ hs i.val
  refine (h₁.preservesColimitsOfShapes_iff K).2 fun k φ hφ ↦ ?_
  rw [← Category.assoc]
  let i₁ : P := ⟨(1 : Fin 2), by
    rw [FinPointed.fold_toFun]
    rfl⟩
  refine hg k (φ ≫ lP) ⟨i₁, ?_, fun i hi ↦ ⟨a, ?_⟩⟩
  · have h₂ : (φ ≫ lP) ≫ piObj.proj _ i₁ = φ :=
      (Category.assoc _ _ _).trans (Category.comp_id φ)
    exact h₂ ▸ hφ
  · have h₂ : i.val = (0 : Fin 2) := by
      obtain h₃ | h₃ := Fin.exists_fin_two.mp ⟨i.val, rfl⟩
      · exact h₃
      · exact absurd (Subtype.ext h₃) hi
    have h₃ : l i.val = const a := ite_eq_left h₂
    exact (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) h₃).trans (comp_const _ _))

/-- The pushforwards in the total space of a strict diagram are given by its maps. -/
lemma isCoCartesianPushforward_ι {W : SSet.{u}} {m n : FinPointed.{u}} (f : m ⟶ n)
    (σ : W ⟶ M.obj m) :
    IsCoCartesianPushforward (π M) (s := m.vertex) (t := n.vertex) (nerve.edgeMk f)
      (σ ≫ ι M m) (σ ≫ M.map f ≫ (fiberIso M n).inv) := by
  have h := (transport M f).isCoCartesianPushforward (σ ≫ (fiberIso M m).inv)
  rw [transport_functor, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc] at h
  exact (congrArg (fun k ↦ IsCoCartesianPushforward (π M) (nerve.edgeMk f) (σ ≫ k) _)
    (fiberIso_inv_ι m)).mp h

/-- **Tensor products in the total space of a strict diagram.** -/
theorem PreservesProductColimits.preservesTensorColimits_π (h : PreservesProductColimits K M) :
    PreservesTensorColimits K (π M) := by
  intro a
  let j := fiberIso M (.mk 1)
  obtain ⟨s, h₀, h₁, h₂⟩ := h (j.hom.app _ a)
  have hj : IsCategoricalEquivalence (X := ⟨M.obj (.mk 1), inferInstance⟩)
      (Y := ⟨fiber (π M) (FinPointed.mk 1).vertex, inferInstance⟩)
        (ObjectProperty.homMk j.inv) :=
    @QCat.IsCategoricalEquivalence.of_isIso _ _ _ ⟨ObjectProperty.homMk j.hom,
      ObjectProperty.hom_ext _ j.inv_hom_id, ObjectProperty.hom_ext _ j.hom_inv_id⟩
  have hj' : IsCategoricalEquivalence (Y := ⟨M.obj (.mk 1), inferInstance⟩)
      (X := ⟨fiber (π M) (FinPointed.mk 1).vertex, inferInstance⟩)
        (ObjectProperty.homMk j.hom) :=
    @QCat.IsCategoricalEquivalence.of_isIso _ _ _ ⟨ObjectProperty.homMk j.inv,
      ObjectProperty.hom_ext _ j.hom_inv_id, ObjectProperty.hom_ext _ j.inv_hom_id⟩
  refine ⟨(j.hom ≫ s) ≫ ι M (.mk 2), (j.hom ≫ s) ≫ M.map (FinPointed.fold (.mk 2)) ≫ j.inv,
    (isCoCartesianPushforward_ι _ _).of_equivalentFunctors ?_,
    (isCoCartesianPushforward_ι _ _).of_equivalentFunctors ?_,
    isCoCartesianPushforward_ι _ _, ?_⟩
  · have h₃ := (h₀.comp_right j.inv).comp_left j.hom
    rw [Category.assoc] at h₃ ⊢
    refine h₃.trans (.of_eq ?_)
    rw [const_comp, comp_const, ← NatTrans.comp_app_apply, j.hom_inv_id]
    rfl
  · have h₃ := (h₁.comp_right j.inv).comp_left j.hom
    rw [Category.assoc] at h₃ ⊢
    refine h₃.trans (.of_eq ?_)
    rw [Category.id_comp, j.hom_inv_id]
  · have h₃ := ((hj'.preservesColimitsOfShapes K).comp h₂).comp (hj.preservesColimitsOfShapes K)
    simpa only [Category.assoc, ObjectProperty.homMk_hom] using h₃

end

section

variable {κ : Cardinal.{w}} {M : FinPointed.{w + 1} ⥤ SSet.{w + 1}} [∀ n, Quasicategory (M.obj n)]

/-- **Strict diagrams give presentably symmetric monoidal quasicategories.** -/
theorem IsSegalDiagram.isCardinalPresentablyMonoidal_π (hS : IsSegalDiagram M)
    (hP : PresentableTensor.objects.{w, w + 1} κ (M.obj (.mk 1)))
    (hM : IsMultilinearMonoid smallShape.{w, w + 1} M)
    (hκ : MultilinearDiagram.PreservesCompactTuples.{w, w + 1} κ (monoidDiagram M)) :
    IsCardinalPresentablyMonoidal.{w, w + 1} κ (π M) := by
  have hπ := hS.symmetricMonoidal_π
  let j := fiberIso M (.mk 1)
  have hj : IsCategoricalEquivalence (X := ⟨M.obj (.mk 1), inferInstance⟩)
      (Y := ⟨fiber (π M) (FinPointed.mk 1).vertex, inferInstance⟩)
        (ObjectProperty.homMk j.inv) :=
    @QCat.IsCategoricalEquivalence.of_isIso _ _ _ ⟨ObjectProperty.homMk j.hom,
      ObjectProperty.hom_ext _ j.inv_hom_id, ObjectProperty.hom_ext _ j.hom_inv_id⟩
  obtain ⟨_, hP₁, hP₂⟩ := hP
  have hP₃ : IsPresentable.{w, w + 1} (M.obj (.mk 1)) :=
    cardinalPresentableObjects.isPresentable (κ := κ) ⟨hP₁, hP₂⟩
  have hc := isClosedUnderEquivalences_isCardinalCompact'.{w, w + 1} (κ := κ)
    (C := fiber (π M) (FinPointed.mk 1).vertex)
  have key {n : FinPointed.{w + 1}} {y z : M.weightedNerve _⦋0⦌}
      (hy : y ∈ (fullSubcategory (π M) fun x ↦ IsCardinalCompact x κ).obj (op ⦋0⦌))
      (hn : (π M).app _ y = n.vertex) (f : Edge y z) (hf : f.IsCoCartesian (π M))
      (hf' : (f.map (π M)).edge = (nerve.edgeMk (FinPointed.fold n)).edge)
      (hz : (π M).app _ z = (FinPointed.mk 1).vertex) :
      IsCardinalCompact (fiber.basePoint (π M) hz) κ := by
    obtain ⟨x, rfl⟩ : ∃ x, (𝟙 _ ≫ ι M n).app _ x = y :=
      ⟨(fiberIso M n).hom.app _ (fiber.basePoint (π M) hn), by
        rw [Category.id_comp, ← NatTrans.comp_app_apply, fiberIso_hom_ι]
        exact fiber.ι_app_basePoint (π M) hn⟩
    have h₁ := (mem_fullSubcategory_iff_of_isCoCartesianPushforward (q := π M)
      (fun i ↦ isCoCartesianPushforward_ι (FinPointed.ρ i) (𝟙 (M.obj n)))
      (by rw [Category.id_comp, ι_π]) hc x).1 hy
    refine ((isCoCartesianPushforward_ι (FinPointed.fold n) (𝟙 (M.obj n))).prop_basePoint
      hc hf hf' hz).2 ?_
    refine (hj.isCardinalCompact_iff (κ := κ) _).2 ?_
    have h₂ := hκ (FinPointed.fold n) x (fun i ↦ (hj.isCardinalCompact_iff (κ := κ) _).1 (h₁ i))
      (0 : Fin 1)
    refine (congrArg (fun k : M.obj n ⟶ M.obj (.mk 1) ↦ IsCardinalCompact (k.app (op ⦋0⦌) x) κ)
      ?_).mp h₂
    exact (congrArg (M.map _ ≫ ·) ((congrArg M.map ρ_one).trans (M.map_id _))).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  exact {
    symmetricMonoidal := hπ
    hasColimitsOfSize := ((hj.isPresentable_iff.{w, w + 1}).1 hP₃).toHasColimitsOfSize
    isCardinalAccessible := (hj.isCardinalAccessible_iff κ).1 hP₁
    preservesTensorColimits :=
      (PreservesProductColimits.of_isMultilinearMonoid hS hM).preservesTensorColimits_π
    isTensorClosed := isTensorClosed_of_unit_of_tensor hc
      (fun y z hy f hf hf' hz ↦ key (mem_fullSubcategory_of_app_eq_zero hy) hy f hf hf' hz)
      fun y z hy hy' f hf hf' hz ↦ key hy hy' f hf hf' hz }

end

/-- **Compact objects of the strict model.** The maps of the strict model of a `κ`-presentably
symmetric monoidal quasicategory send tuples of `κ`-compact objects to tuples of `κ`-compact
objects. -/
theorem IsCardinalPresentablyMonoidal.preservesCompactTuples_strictModel {κ : Cardinal.{w}}
    {X : SSet.{w + 1}} {q : X ⟶ nerve FinPointed.{w + 1}}
    (hq : IsCardinalPresentablyMonoidal.{w, w + 1} κ q) :
    MultilinearDiagram.PreservesCompactTuples.{w, w + 1} κ (monoidDiagram (strictModel q)) := by
  have := hq.symmetricMonoidal
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have := hq.innerFibration
  have hc := isClosedUnderEquivalences_isCardinalCompact'.{w, w + 1} (κ := κ)
    (C := fiber q (FinPointed.mk 1).vertex)
  have he := strictModel.isCategoricalEquivalence_eval q (.mk 1)
  intro m n β x hx j
  let y := ((𝟙 _ ≫ strictModel.eval q m ≫ (fiber q m.vertex).ι).app (op ⦋0⦌) x)
  have hy : y ∈ (fullSubcategory q fun x ↦ IsCardinalCompact x κ).obj (op ⦋0⦌) := by
    refine (mem_fullSubcategory_iff_of_isCoCartesianPushforward (q := q)
      (fun i ↦ strictModel.isCoCartesianPushforward_map (FinPointed.ρ i) (𝟙 _)) ?_ hc x).2
        fun i ↦ (he.isCardinalCompact_iff (κ := κ) _).2 (hx i)
    rw [Category.id_comp, Category.assoc, fiber.ι_comp, comp_const]
  have h := strictModel.isCoCartesianPushforward_map (q := q) (β ≫ FinPointed.ρ j) (𝟙 _)
  obtain ⟨c, hc₁, hc₂⟩ := h.exists_edge x
  have hz := ConcreteCategory.congr_hom (NatTrans.congr_app
    (fiber.ι_comp q (FinPointed.mk 1).vertex) (op ⦋0⦌)) ((𝟙 _ ≫ (strictModel q).map
      (β ≫ FinPointed.ρ j) ≫ strictModel.eval q (.mk 1)).app _ x)
  have h₁ := (h.prop_basePoint hc hc₁ hc₂ hz).1
    (prop_of_mem_fullSubcategory (hq.isTensorClosed.mem_of_isCoCartesian hy c hc₁) _)
  refine (congrArg (fun k : (strictModel q).obj m ⟶ (strictModel q).obj (.mk 1) ↦
    IsCardinalCompact (k.app (op ⦋0⦌) x) κ) ((strictModel q).map_comp _ _)).mp ?_
  exact (he.isCardinalCompact_iff (κ := κ) _).1 h₁

section

variable {κ : Cardinal.{w}} {X : SSet.{w + 1}} {q : X ⟶ nerve FinPointed.{w + 1}}

/-- The underlying quasicategory of the strict model is `κ`-presentable. -/
theorem IsCardinalPresentablyMonoidal.presentable_strictModel
    (hq : IsCardinalPresentablyMonoidal.{w, w + 1} κ q) [CoCartesianFibration q] :
    PresentableTensor.objects.{w, w + 1} κ ((strictModel q).obj (.mk 1)) := by
  have h := strictModel.isCategoricalEquivalence_eval q (.mk 1)
  have h' : IsPresentable.{w, w + 1} (fiber q (FinPointed.mk 1).vertex : SSet) :=
    hq.cardinalPresentableObjects_fiber.isPresentable
  exact ⟨inferInstance, (h.isCardinalAccessible_iff κ).2 hq.isCardinalAccessible,
    ((h.isPresentable_iff.{w, w + 1}).2 h').toHasColimitsOfSize⟩

/-- The operations of the strict model preserve small colimits in each variable. -/
theorem IsCardinalPresentablyMonoidal.isMultilinearMonoid_strictModel
    (hq : IsCardinalPresentablyMonoidal.{w, w + 1} κ q) [CoCartesianFibration q] :
    IsMultilinearMonoid smallShape.{w, w + 1} (strictModel q) :=
  have := hq.symmetricMonoidal
  hq.preservesTensorColimits.preservesProductColimits.isMultilinearMonoid
    (strictModel.isCategoricalEquivalence_segal _ hq.symmetricMonoidal.isSegal)

end

end SSet

end
