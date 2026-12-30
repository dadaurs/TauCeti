/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.TensorColimits
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyColimit
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RealizationPushforward
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FiberwiseRealizations
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.SegalPushforward
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyComposition
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer
import TauCeti.AlgebraicTopology.Quasicategory.Monad.ColimitPreservation

/-!
# The tensor product functor of a symmetric monoidal quasicategory

Let `q : C^⊗ ⟶ N(Fin_*)` be a symmetric monoidal quasicategory with underlying quasicategory `C`.
The tensor product is a functor `C × C ⟶ C`, unique up to equivalence: it is a pushforward along the
fold map `⟨2⟩ ⟶ ⟨1⟩` of a family of objects over `⟨2⟩` whose pushforwards along the inert
projections are the projections of `C × C`.

If `q` has fibrewise realizations, then this functor preserves realizations. It follows that the
class of the objects `a` such that `a ⊗ -` preserves colimits of a given shape is closed under
realizations.

## Main definitions

* `SSet.IsTensorFunctor q t`: the functor `t` is the tensor product of `q`.

## Main results

* `SSet.IsCoCartesianPushforward.of_equivalentFunctors`: pushforwards are stable under equivalence.
* `SSet.exists_isTensorFunctor`: the tensor product exists.
* `SSet.IsTensorFunctor.equivalentFunctors`: every tensor product of families is given by it.
* `SSet.IsTensorFunctor.preservesTensorColimits_iff`: colimits in each variable.
* `SSet.IsTensorFunctor.isColimitCocone_comp`: the tensor product preserves realizations.
* `SSet.IsTensorFunctor.preservesColimitsOfShapes_of_realization`: the closure under realizations.

## References

* J. Lurie, *Higher Algebra*, Definition 2.0.0.7 and §3.2.3.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  TauCeti

namespace SSet

/-- Pushforwards are stable under equivalence of the target. -/
lemma IsCoCartesianPushforward.of_equivalentFunctors {X S K : SSet.{u}} {p : X ⟶ S}
    [Quasicategory S] [InnerFibration p] {s t : S _⦋0⦌} {e : Edge s t} {f : K ⟶ X}
    {g g' : K ⟶ (fiber p t : SSet)} (h : IsCoCartesianPushforward p e f g)
    (hg : EquivalentFunctors g g') : IsCoCartesianPushforward p e f g' := by
  have := quasicategory_of_innerFibration p
  have : Quasicategory (fiber p t : SSet) := inferInstance
  obtain ⟨H, hH, hc⟩ := h
  obtain ⟨G, hG⟩ := hg.exists_homotopy
  obtain ⟨γ, hγ, hγc⟩ := InnerFibration.exists_homotopy_comp_right p e H
    (G.postcomp (fiber p t).ι) hH (by
      rw [Homotopy.postcomp_h, Category.assoc, fiber.ι_comp, comp_const])
  refine ⟨γ, hγ, fun x ↦ ?_⟩
  obtain ⟨c⟩ := hγc x
  have h₁ : (H.component x).IsCoCartesian p := (hc x).of_edge_eq (H.component_edge x).symm
  have h₂ : ((G.postcomp (fiber p t).ι).component x).IsCoCartesian p := by
    rw [Homotopy.component_postcomp]
    exact ((hG x).map (fiber p t).ι).isCoCartesian p
  exact (h₁.of_compStruct h₂ c).of_edge_eq (γ.component_edge x)

variable {X W : SSet.{u}} (q : X ⟶ nerve FinPointed.{u})

/-- The functor `t` is the tensor product of the symmetric monoidal quasicategory `q`. -/
@[expose]
def IsTensorFunctor (t : (fiber q (FinPointed.mk 1).vertex : SSet) ⊗
    (fiber q (FinPointed.mk 1).vertex : SSet) ⟶ (fiber q (FinPointed.mk 1).vertex : SSet)) :
    Prop :=
  ∃ s : (fiber q (FinPointed.mk 1).vertex : SSet) ⊗ (fiber q (FinPointed.mk 1).vertex : SSet) ⟶ X,
    IsCoCartesianPushforward q (nerve.edgeMk (FinPointed.ρ (n := .mk 2) (0 : Fin 2))) s (fst _ _) ∧
    IsCoCartesianPushforward q (nerve.edgeMk (FinPointed.ρ (n := .mk 2) (1 : Fin 2))) s (snd _ _) ∧
    IsCoCartesianPushforward q (nerve.edgeMk (FinPointed.fold (.mk 2))) s t

variable {q}

/-- Families of objects over `⟨1⟩` assemble to a family of objects over `⟨n⟩`. -/
lemma exists_forall_isCoCartesianPushforward_ρ [SymmetricMonoidal q] {n : FinPointed.{u}}
    (g : Fin n.len → (W ⟶ (fiber q (FinPointed.mk 1).vertex : SSet))) : ∃ s : W ⟶ X,
      s ≫ q = const n.vertex ∧
        ∀ i, IsCoCartesianPushforward q (nerve.edgeMk (FinPointed.ρ i)) s (g i) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have : Quasicategory (fiber q (FinPointed.mk 1).vertex : SSet) := inferInstance
  obtain ⟨l, -, hl⟩ := (strictModel.isCategoricalEquivalence_segal q SymmetricMonoidal.isSegal
    n).exists_equivalentFunctors
  obtain ⟨r, -, hr⟩ :=
    (strictModel.isCategoricalEquivalence_eval q (.mk 1)).exists_equivalentFunctors
  let σ : W ⟶ (strictModel q).obj n := piObj.lift (fun i ↦ g i ≫ r) ≫ l
  refine ⟨(σ ≫ strictModel.eval q n) ≫ (fiber q n.vertex).ι, ?_, fun i ↦ ?_⟩
  · rw [Category.assoc, fiber.ι_comp, comp_const]
  · obtain ⟨F⟩ := CoCartesianFibration.exists_transport q (nerve.edgeMk (FinPointed.ρ i))
    refine (F.isCoCartesianPushforward (σ ≫ strictModel.eval q n)).of_equivalentFunctors ?_
    have h₁ : EquivalentFunctors (strictModel.eval q n ≫ F.functor)
        ((strictModel q).map (FinPointed.ρ i) ≫ strictModel.eval q (.mk 1)) :=
      EquivalentFunctors.iff_exists_edge.2 (strictModel.exists_isEquivalence_map_eval q _ F)
    have h₂ : EquivalentFunctors (σ ≫ (strictModel q).map (FinPointed.ρ i)) (g i ≫ r) := by
      have h := (hl.comp_left (piObj.lift fun i ↦ g i ≫ r)).comp_right (piObj.proj _ i)
      refine .trans (.of_eq ?_) (h.trans (.of_eq ?_))
      · rfl
      · rfl
    rw [Category.assoc]
    refine (h₁.comp_left σ).trans ?_
    rw [← Category.assoc]
    refine (h₂.comp_right _).trans ?_
    rw [Category.assoc]
    exact (hr.comp_left (g i)).trans (.of_eq (Category.comp_id _))

/-- The tensor product exists. -/
theorem exists_isTensorFunctor (q : X ⟶ nerve FinPointed.{u}) [SymmetricMonoidal q] :
    ∃ t, IsTensorFunctor q t := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  let C : SSet.{u} := fiber q (FinPointed.mk 1).vertex
  obtain ⟨s, hs, h⟩ := exists_forall_isCoCartesianPushforward_ρ (q := q) (n := .mk 2)
    (W := C ⊗ C) (![fst C C, snd C C] : Fin 2 → (C ⊗ C ⟶ C))
  obtain ⟨F⟩ := CoCartesianFibration.exists_transport q (nerve.edgeMk (FinPointed.fold (.mk 2)))
  have hF := F.isCoCartesianPushforward (fiber.lift s q _ hs)
  exact ⟨_, s, h (0 : Fin 2), h (1 : Fin 2),
    (congrArg (IsCoCartesianPushforward q _ · _) (fiber.lift_ι s q _ hs)).mp hF⟩

namespace IsTensorFunctor

variable
  {t : (fiber q (FinPointed.mk 1).vertex : SSet) ⊗ (fiber q (FinPointed.mk 1).vertex : SSet) ⟶
  (fiber q (FinPointed.mk 1).vertex : SSet)}

/-- **Uniqueness of the tensor product.** The tensor product of two families is given by the tensor
product functor. -/
theorem equivalentFunctors [SymmetricMonoidal q] (ht : IsTensorFunctor q t) {s : W ⟶ X}
    {a b c : W ⟶ (fiber q (FinPointed.mk 1).vertex : SSet)}
    (h₀ : IsCoCartesianPushforward q (nerve.edgeMk (FinPointed.ρ (n := .mk 2) (0 : Fin 2))) s a)
    (h₁ : IsCoCartesianPushforward q (nerve.edgeMk (FinPointed.ρ (n := .mk 2) (1 : Fin 2))) s b)
    (h₂ : IsCoCartesianPushforward q (nerve.edgeMk (FinPointed.fold (.mk 2))) s c) :
    EquivalentFunctors c (CartesianMonoidalCategory.lift a b ≫ t) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  obtain ⟨s', h₀', h₁', h₂'⟩ := ht
  let k := CartesianMonoidalCategory.lift a b
  refine IsSegal.equivalentFunctors_of_pushforwards SymmetricMonoidal.isSegal (n := .mk 2) (s := s)
    (s' := k ≫ s') (g := ![a, b]) (g' := ![k ≫ fst _ _, k ≫ snd _ _]) ?_ ?_ ?_ h₂.comp_eq
    (h₂'.precomp k).comp_eq (FinPointed.fold (.mk 2)) h₂ (h₂'.precomp k)
  · intro i
    fin_cases i
    exacts [h₀, h₁]
  · intro i
    fin_cases i
    exacts [h₀'.precomp k, h₁'.precomp k]
  · intro i
    fin_cases i
    exacts [.of_eq (lift_fst _ _).symm, .of_eq (lift_snd _ _).symm]

/-- The tensor product preserves colimits in each variable if and only if the functors `a ⊗ -`
do. -/
theorem preservesTensorColimits_iff [SymmetricMonoidal q] (ht : IsTensorFunctor q t) {ι : Type w'}
    {K : ι → SSet.{u}} : PreservesTensorColimits K q ↔
      ∀ a, PreservesColimitsOfShapes K (CartesianMonoidalCategory.lift (const a) (𝟙 _) ≫ t) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have : Quasicategory (fiber q (FinPointed.mk 1).vertex : SSet) := inferInstance
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨s, t', h₀, h₁, h₂, h₃⟩ := h a
    exact ((ht.equivalentFunctors h₀ h₁ h₂).preservesColimitsOfShapes_iff K).1 h₃
  · obtain ⟨s, h₀, h₁, h₂⟩ := ht
    let k := CartesianMonoidalCategory.lift (const a) (𝟙 (fiber q (FinPointed.mk 1).vertex : SSet))
    refine ⟨k ≫ s, k ≫ t, ?_, ?_, h₂.precomp k, h a⟩
    · have := h₀.precomp k
      rwa [lift_fst] at this
    · have := h₁.precomp k
      rwa [lift_snd] at this

/-- **The tensor product preserves realizations.** -/
theorem isColimitCocone_comp [SymmetricMonoidal q] (ht : IsTensorFunctor q t)
    (hq : HasFiberwiseRealizations q) {χ : join simplicialShape.{u} Δ[0] ⟶
      (fiber q (FinPointed.mk 1).vertex : SSet) ⊗ (fiber q (FinPointed.mk 1).vertex : SSet)}
    (h₁ : IsColimitCocone (χ ≫ fst _ _)) (h₂ : IsColimitCocone (χ ≫ snd _ _)) :
    IsColimitCocone (χ ≫ t) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have : Quasicategory (fiber q (FinPointed.mk 1).vertex : SSet) := inferInstance
  obtain ⟨s, h₀', h₁', h₂'⟩ := ht
  obtain ⟨σ, -, hσ⟩ := strictModel.exists_lift (m := .mk 2) s h₂'.comp_eq
  have hS := strictModel.isCategoricalEquivalence_segal q SymmetricMonoidal.isSegal (.mk 2)
  have he := strictModel.isCategoricalEquivalence_eval q (.mk 1)
  have h : IsColimitCocone (χ ≫ σ) := by
    refine (hS.isColimitCocone_comp_iff _).1 (isColimitCocone_of_forall_proj fun i ↦ ?_)
    refine (he.isColimitCocone_comp_iff _).1 ?_
    change IsColimitCocone (χ ≫ σ ≫ (strictModel q).map (FinPointed.ρ i) ≫ strictModel.eval q _)
    match i with
    | (0 : Fin 2) => exact ((hσ _ _ h₀').comp_left χ).isColimitCocone_iff.2 h₁
    | (1 : Fin 2) => exact ((hσ _ _ h₁').comp_left χ).isColimitCocone_iff.2 h₂
  refine ((hσ _ _ h₂').comp_left χ).isColimitCocone_iff.1 ?_
  refine isColimitCocone_of_comp_fiber_ι_simplicialShape ?_
  simpa only [Category.assoc] using hq.isColimitCocone_comp_strictModel_map _ h

/-- **Realizations of objects whose tensor product preserves colimits.** If `a` is equivalent to the
realization of objects `a_k` such that the functors `a_k ⊗ -` preserve colimits of the shapes `K`,
then so does `a ⊗ -`. -/
theorem preservesColimitsOfShapes_of_realization [SymmetricMonoidal q] (ht : IsTensorFunctor q t)
    (hq : HasFiberwiseRealizations q) {ι : Type w'} {K : ι → SSet.{u}}
    {ψ : join simplicialShape.{u} Δ[0] ⟶ (fiber q (FinPointed.mk 1).vertex : SSet)}
    (hψ : IsColimitCocone ψ) (h : ∀ k, PreservesColimitsOfShapes K
      (CartesianMonoidalCategory.lift (const ((join.inl _ _ ≫ ψ).app _ k)) (𝟙 _) ≫ t))
    {a : (fiber q (FinPointed.mk 1).vertex : SSet) _⦋0⦌}
    (e : Edge (yonedaEquiv (join.inr _ _ ≫ ψ)) a) (he : e.IsEquivalence) :
    PreservesColimitsOfShapes K (CartesianMonoidalCategory.lift (const a) (𝟙 _) ≫ t) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  let C : SSet.{u} := fiber q (FinPointed.mk 1).vertex
  have hC : Quasicategory C := inferInstance
  intro i φ hφ
  -- The functor `a ↦ φ ≫ (a ⊗ -)`.
  let T : C ⟶ (ihom (join (K i) Δ[0])).obj C := curry (φ ▷ C ≫ (β_ _ _).hom ≫ t)
  have hT (x : C _⦋0⦌) : ihomObj₀Equiv _ _ (T.app _ x) =
      φ ≫ CartesianMonoidalCategory.lift (const x) (𝟙 _) ≫ t := by
    rw [ihomObj₀Equiv_app, uncurry_curry, lift_whiskerRight_assoc, Category.id_comp,
      lift_braiding_hom_assoc, comp_lift_assoc, comp_const, Category.comp_id]
  have hT' (y : (join (K i) Δ[0]) _⦋0⦌) : T ≫ evalAt y C =
      CartesianMonoidalCategory.lift (𝟙 _) (const (φ.app _ y)) ≫ t := by
    rw [curry_evalAt, lift_whiskerRight_assoc, const_comp, lift_braiding_hom_assoc]
  have key := isColimitCocone_of_forall_isColimitCocone (ψ := ψ ≫ T) (fun y ↦ ?_) (fun k ↦ ?_)
    (φ := φ ≫ CartesianMonoidalCategory.lift (const a) (𝟙 _) ≫ t)
    ((e.map T).ofEq (by rw [← yonedaEquiv_comp, Category.assoc])
      (by rw [Equiv.eq_symm_apply, hT])) ((Edge.isEquivalence_ofEq_iff _ _).2 (he.map T))
  · exact key
  · rw [Category.assoc, hT', ← Category.assoc]
    refine ht.isColimitCocone_comp hq ?_ ?_
    · rwa [Category.assoc, lift_fst, Category.comp_id]
    · rw [Category.assoc, lift_snd, comp_const]
      exact simplicialShape.isColimitCocone_const _
  · rw [← Category.assoc, NatTrans.comp_app_apply, hT]
    exact h k i φ hφ

end IsTensorFunctor

end SSet
