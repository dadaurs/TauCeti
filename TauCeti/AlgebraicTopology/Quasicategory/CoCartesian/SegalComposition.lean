/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.StrictModel
public import TauCeti.AlgebraicTopology.Quasicategory.SymmetricMonoidal
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Product
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors

/-!
# Composition of Segal decompositions

Let `q : X ⟶ N(Fin_*)` be a coCartesian fibration over the nerve
of the category of finite pointed sets. The Segal condition
along a family of morphisms `f i : c ⟶ r i` says that the functors `X_c ⟶ X_{r i}` exhibit `X_c` as
a product. If it holds along `g j k : m j ⟶ r j k` for each `j`, and along the composites
`f j ≫ g j k`, then it holds along the family `f j : c ⟶ m j`.

## Main results

* `SSet.isSegalAlong_edgeMk_iff`: the Segal condition in terms of the strict model.
* `SSet.IsSegalAlong.reindex`: the Segal condition along a reindexed family.
* `SSet.IsSegalAlong.of_comp`: cancellation of Segal decompositions.
* `SSet.IsSegal.isSegalAlong_of_isInert`: the Segal condition along a jointly bijective family of
  inert maps.

## References

* J. Lurie, *Higher Algebra*, Definition 2.0.0.7.
-/

public section

universe u v w

open CategoryTheory Limits Simplicial

namespace SSet

open TauCeti

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} [CoCartesianFibration q]

/-- The Segal condition along a family of morphisms says that the strict model is the product of
its values at the targets. -/
theorem isSegalAlong_edgeMk_iff {ι : Type v} {c : FinPointed.{u}} {r : ι → FinPointed.{u}}
    (f : ∀ i, c ⟶ r i) [HasProduct fun i ↦ (fiber q (r i).vertex : SSet)]
    [HasProduct fun i ↦ (strictModel q).obj (r i)] :
    IsSegalAlong q (fun i ↦ nerve.edgeMk (f i)) ↔
      QCat.IsCategoricalEquivalence (X := ⟨(strictModel q).obj c, inferInstance⟩)
        (Y := ⟨∏ᶜ fun i ↦ (strictModel q).obj (r i), inferInstance⟩)
        (ObjectProperty.homMk (Pi.lift fun i ↦ (strictModel q).map (f i))) := by
  let T (i : ι) : CoCartesianTransport q (nerve.edgeMk (f i)) :=
    (CoCartesianFibration.exists_transport q _).some
  have he (c : FinPointed.{u}) : QCat.IsCategoricalEquivalence
      (X := ⟨(strictModel q).obj c, inferInstance⟩) (Y := ⟨fiber q c.vertex, inferInstance⟩)
      (ObjectProperty.homMk (strictModel.eval q c)) :=
    .of_rlp_monomorphisms (strictModel.rlp_eval q c)
  have hp := QCat.IsCategoricalEquivalence.piMap fun i ↦ he (r i)
  have : Quasicategory (∏ᶜ fun i ↦ (fiber q (r i).vertex : SSet)) := inferInstance
  have h : EquivalentFunctors (strictModel.eval q c ≫ CoCartesianTransport.piFunctor T)
      ((Pi.lift fun i ↦ (strictModel q).map (f i)) ≫
        Limits.Pi.map fun i ↦ strictModel.eval q (r i)) := by
    refine EquivalentFunctors.iff_exists_edge.2 (exists_isEquivalence_of_forall_comp_π fun i ↦ ?_)
    have h₁ : (strictModel.eval q c ≫ CoCartesianTransport.piFunctor T) ≫ Pi.π _ i =
        strictModel.eval q c ≫ (T i).functor :=
      (Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (CoCartesianTransport.piFunctor_π T i))
    have h₂ : ((Pi.lift fun i ↦ (strictModel q).map (f i)) ≫
        Limits.Pi.map fun i ↦ strictModel.eval q (r i)) ≫ Pi.π _ i =
        (strictModel q).map (f i) ≫ strictModel.eval q (r i) := by
      rw [Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π_assoc]
    have : Quasicategory (fiber q (r i).vertex : SSet) := inferInstance
    exact EquivalentFunctors.iff_exists_edge.1 ((EquivalentFunctors.of_eq h₁).trans
      ((EquivalentFunctors.iff_exists_edge.2
        (strictModel.exists_isEquivalence_map_eval q (f i) (T i))).trans (.of_eq h₂.symm)))
  rw [isSegalAlong_iff_isCategoricalEquivalence_piFunctor T]
  refine ⟨fun hT ↦ ?_, fun hM ↦ ?_⟩
  · obtain ⟨α, hα⟩ := EquivalentFunctors.iff_exists_edge.1 h
    exact hp.of_comp_right (((he c).comp hT).of_isEquivalence α hα)
  · obtain ⟨α, hα⟩ := EquivalentFunctors.iff_exists_edge.1 h.symm
    exact (he c).of_comp_left ((hM.comp hp).of_isEquivalence α hα)

omit [CoCartesianFibration q] in
/-- The Segal condition depends only on the underlying `1`-simplices. -/
lemma IsSegalAlong.congr [InnerFibration q] {I : Type u} {s s' : (nerve FinPointed.{u}) _⦋0⦌}
    {r r' : I → (nerve FinPointed.{u}) _⦋0⦌} {e : ∀ i, Edge s (r i)} {e' : ∀ i, Edge s' (r' i)}
    (h : IsSegalAlong q e) (hs : s = s') (he : ∀ i, (e i).edge = (e' i).edge) :
    IsSegalAlong q e' := by
  subst hs
  exact h.of_edge_eq he

/-- The Segal condition along a reindexed family. -/
lemma IsSegalAlong.reindex {ι : Type v} {ι' : Type w} {c : FinPointed.{u}} {r : ι → FinPointed.{u}}
    {f : ∀ i, c ⟶ r i} [HasProduct fun i ↦ (fiber q (r i).vertex : SSet)]
    (h : IsSegalAlong q fun i ↦ nerve.edgeMk (f i)) (e : ι' ≃ ι)
    [HasProduct fun i ↦ (fiber q (r (e i)).vertex : SSet)] :
    IsSegalAlong q fun i ↦ nerve.edgeMk (f (e i)) := by
  obtain ⟨T, hT⟩ := (isSegalAlong_iff _ _).1 h
  refine (isSegalAlong_iff _ _).2 ⟨fun i ↦ T (e i), ?_⟩
  have : HasProduct ((fun i ↦ (fiber q (r i).vertex : SSet)) ∘ e) :=
    ‹HasProduct fun i ↦ (fiber q (r (e i)).vertex : SSet)›
  let R : (∏ᶜ fun i ↦ (fiber q (r i).vertex : SSet)) ≅
      ∏ᶜ fun i ↦ (fiber q (r (e i)).vertex : SSet) :=
    (Pi.reindex e fun i ↦ (fiber q (r i).vertex : SSet)).symm
  have : IsIso R.hom := R.isIso_hom
  have hR : QCat.IsCategoricalEquivalence
      (X := ⟨∏ᶜ fun i ↦ (fiber q (r i).vertex : SSet), inferInstance⟩)
      (Y := ⟨∏ᶜ fun i ↦ (fiber q (r (e i)).vertex : SSet), inferInstance⟩)
      (ObjectProperty.homMk R.hom) :=
    .of_rlp_monomorphisms (MorphismProperty.rlp_of_isIso _ R.hom)
  have h₁ : CoCartesianTransport.piFunctor T ≫ R.hom =
      CoCartesianTransport.piFunctor fun i ↦ T (e i) :=
    Pi.hom_ext _ _ fun i ↦ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (Pi.reindex_inv_π e (fun i ↦ (fiber q (r i).vertex : SSet)) i))).trans
        ((CoCartesianTransport.piFunctor_π T (e i)).trans
          (CoCartesianTransport.piFunctor_π (fun i ↦ T (e i)) i).symm)
  rw [← h₁]
  exact hT.comp hR

/-- **Cancellation of Segal decompositions.** If the Segal condition holds along the families
`g j`, and along the family of all composites `f j ≫ g j k`, then it holds along the family `f`. -/
theorem IsSegalAlong.of_comp {J : Type u} {K : J → Type u} {c : FinPointed.{u}}
    {m : J → FinPointed.{u}} {r : ∀ j, K j → FinPointed.{u}} {f : ∀ j, c ⟶ m j}
    {g : ∀ j k, m j ⟶ r j k}
    (hg : ∀ j, IsSegalAlong q fun k ↦ nerve.edgeMk (g j k))
    (hfg : IsSegalAlong q fun a : Σ j, K j ↦ nerve.edgeMk (f a.1 ≫ g a.1 a.2)) :
    IsSegalAlong q fun j ↦ nerve.edgeMk (f j) := by
  let M := strictModel q
  let R : (∏ᶜ fun a : Σ j, K j ↦ M.obj (r a.1 a.2)) ≅ ∏ᶜ fun j ↦ ∏ᶜ fun k ↦ M.obj (r j k) :=
    { hom := Pi.lift fun j ↦ Pi.lift fun k ↦ Pi.π _ (⟨j, k⟩ : Σ j, K j)
      inv := Pi.lift fun a ↦ Pi.π _ a.1 ≫ Pi.π _ a.2
      hom_inv_id := Pi.hom_ext _ _ fun a ↦ by simp
      inv_hom_id := Pi.hom_ext _ _ fun j ↦ Pi.hom_ext _ _ fun k ↦ by simp }
  have h₁ := QCat.IsCategoricalEquivalence.piMap fun j ↦
    (isSegalAlong_edgeMk_iff (q := q) _).1 (hg j)
  have h₂ := (isSegalAlong_edgeMk_iff (q := q) _).1 hfg
  have : IsIso R.hom := R.isIso_hom
  have hR : QCat.IsCategoricalEquivalence
      (X := ⟨∏ᶜ fun a : Σ j, K j ↦ M.obj (r a.1 a.2), inferInstance⟩)
      (Y := ⟨∏ᶜ fun j ↦ ∏ᶜ fun k ↦ M.obj (r j k), inferInstance⟩) (ObjectProperty.homMk R.hom) :=
    .of_rlp_monomorphisms (MorphismProperty.rlp_of_isIso _ R.hom)
  have h : (Pi.lift fun j ↦ M.map (f j)) ≫ Limits.Pi.map (fun j ↦ Pi.lift fun k ↦ M.map (g j k)) =
      (Pi.lift fun a : Σ j, K j ↦ M.map (f a.1 ≫ g a.1 a.2)) ≫ R.hom :=
    Pi.hom_ext _ _ fun j ↦ Pi.hom_ext _ _ fun k ↦ by simp [R, M]
  refine (isSegalAlong_edgeMk_iff _).2 (h₁.of_comp_right ?_)
  let P : QCat.{u} := ⟨∏ᶜ fun a : Σ j, K j ↦ M.obj (r a.1 a.2), inferInstance⟩
  let P' : QCat.{u} := ⟨∏ᶜ fun j ↦ ∏ᶜ fun k ↦ M.obj (r j k), inferInstance⟩
  let N : QCat.{u} := ⟨∏ᶜ fun j ↦ M.obj (m j), inferInstance⟩
  let L : QCat.{u} := ⟨M.obj c, inferInstance⟩
  have h' : (ObjectProperty.homMk (Pi.lift fun j ↦ M.map (f j)) : L ⟶ N) ≫
      (ObjectProperty.homMk (Limits.Pi.map (fun j ↦ Pi.lift fun k ↦ M.map (g j k))) : N ⟶ P') =
      (ObjectProperty.homMk (Pi.lift fun a : Σ j, K j ↦ M.map (f a.1 ≫ g a.1 a.2)) : L ⟶ P) ≫
        (ObjectProperty.homMk R.hom : P ⟶ P') := ObjectProperty.hom_ext _ h
  exact (congrArg QCat.IsCategoricalEquivalence h').mpr (h₂.comp hR)

/-- **Segal decompositions along jointly bijective inert maps.** Let `f j : c ⟶ m j` be a family of
inert maps of finite pointed sets such that every element of `c` other than the base point is sent
to an element other than the base point by exactly one `f j`. If `q` satisfies the Segal condition,
then it satisfies it along the family `f`. -/
theorem IsSegal.isSegalAlong_of_isInert (hq : IsSegal q) {J : Type u} {c : FinPointed.{u}}
    {m : J → FinPointed.{u}} (f : ∀ j, c ⟶ m j) (hf : ∀ j, (f j).IsInert)
    (h : ∀ i : Fin c.len, ∃! j, (f j).toFun i.succ ≠ 0) :
    IsSegalAlong q fun j ↦ nerve.edgeMk (f j) := by
  have hex (a : Σ j, ULift.{u} (Fin (m j).len)) :
      ∃ i : Fin c.len, (f a.1).toFun i.succ = a.2.down.succ := by
    obtain ⟨i, hi, -⟩ := (hf a.1).existsUnique (Fin.succ_ne_zero a.2.down)
    obtain ⟨i, rfl⟩ := FinPointed.exists_eq_succ_of_toFun_ne_zero (g := f a.1) (x := i)
      (hi ▸ Fin.succ_ne_zero _)
    exact ⟨i, hi⟩
  choose e he using hex
  have hbij : Function.Bijective e := by
    refine ⟨fun a b hab ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨j, k⟩ := a
      obtain ⟨j', k'⟩ := b
      have h₁ := he ⟨j, k⟩
      have h₂ := he ⟨j', k'⟩
      rw [← hab] at h₂
      obtain rfl : j = j' := (h (e ⟨j, k⟩)).unique (h₁ ▸ Fin.succ_ne_zero _)
        (h₂ ▸ Fin.succ_ne_zero _)
      obtain rfl : k = k' := ULift.ext (Fin.succ_injective _ (h₁.symm.trans h₂))
      rfl
    · obtain ⟨j, hj, -⟩ := h i
      obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 hj
      refine ⟨⟨j, ⟨k⟩⟩, (hf j).eq_of_toFun_succ_eq (he ⟨j, ⟨k⟩⟩) hk.symm⟩
  have hρ (a : Σ j, ULift.{u} (Fin (m j).len)) :
      FinPointed.ρ (e a) = f a.1 ≫ FinPointed.ρ a.2.down := by
    refine FinPointed.hom_ext fun i ↦ ?_
    rw [FinPointed.comp_toFun, FinPointed.ρ_toFun, FinPointed.ρ_toFun]
    refine if_congr ⟨fun hi ↦ hi ▸ he a, fun hi ↦ ?_⟩ rfl rfl
    exact ((hf a.1).existsUnique (Fin.succ_ne_zero a.2.down)).unique hi (he a)
  have h₁ := ((isSegal_iff_isSegalAlong q).1 hq c).reindex (Equiv.ofBijective e hbij)
  refine .of_comp (K := fun j ↦ ULift.{u} (Fin (m j).len)) (g := fun j k ↦ FinPointed.ρ k.down)
    (fun j ↦ ((isSegal_iff_isSegalAlong q).1 hq (m j)).reindex Equiv.ulift) ?_
  exact h₁.of_edge_eq fun a ↦ congrArg (fun φ ↦ (nerve.edgeMk φ).edge) (hρ a)

end SSet
