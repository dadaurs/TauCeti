/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
public import TauCeti.AlgebraicTopology.Quasicategory.Slice
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.ConeSpaces
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.LeftFibration
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Op
import TauCeti.AlgebraicTopology.Quasicategory.SmallModel
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Small
import TauCeti.AlgebraicTopology.SimplicialSet.Shrink
import TauCeti.AlgebraicTopology.SimplicialSet.SmallModelEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.ULift

/-!
# Local smallness of slices

Let `p : K ⟶ C` be a small diagram in a locally small quasicategory. For every vertex `x` of `C` the
space of cones over `p` with apex `x`, the fibre over `x` of the projection `C_{/p} ⟶ C`, has a
small model (`SSet.slice.hasSmallSpaceModel_fiber`), and the slice `C_{/p}` is locally small
(`SSet.slice.isLocallySmall`).

The cones over `p` with apex `x` lie in the full subcategory on `x` and the values of `p`. This is
equivalent to a quasicategory with a small set of simplices, in which the space of cones over a
small diagram is small, and an equivalence of quasicategories identifies the spaces of cones.

## References

* J. Lurie, *Higher Topos Theory*, §5.4.1.
-/

public section

universe w u

open CategoryTheory Simplicial Opposite TauCeti HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

namespace SSet

/-- A Kan complex with a small set of simplices has a small model. -/
private lemma hasSmallSpaceModel_of_small (X : SSet.{max w u}) [KanComplex X]
    [Small.{w} (Σ n : ℕ, X _⦋n⦌)] : HasSmallSpaceModel.{w} X := by
  obtain ⟨L, ⟨e⟩⟩ := exists_iso_uliftFunctor_obj.{w, u} X
  have : KanComplex (uliftFunctor.{u}.obj L) := isFibrant_of_fibration e.hom
  have : KanComplex L := (kanComplex_uliftFunctor_obj_iff L).1 inferInstance
  rw [← hasSmallSpaceModel_iff_of_iso e, hasSmallSpaceModel_uliftFunctor_obj_iff]
  exact hasSmallSpaceModel_self L

/-- Every vertex of a join is a vertex of one of the two factors. -/
lemma join.exists_eq_inl_or_inr {K L : SSet.{u}} (v : (join K L) _⦋0⦌) :
    (∃ k, v = (inl K L).app _ k) ∨ ∃ l, v = (inr K L).app _ l := by
  have key (e : Fin 2) (h : ((π K L).app _ v : (Δ[1] : SSet.{u}) _⦋0⦌) 0 = e) :
      yonedaEquiv.symm v ≫ π K L = const (stdSimplex.const 1 e _) := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_symm_comp, Equiv.apply_symm_apply, yonedaEquiv_const]
    ext i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact congrArg Fin.val h
  obtain h | h : ((π K L).app _ v : (Δ[1] : SSet.{u}) _⦋0⦌) 0 = 0 ∨
      ((π K L).app _ v : (Δ[1] : SSet.{u}) _⦋0⦌) 0 = 1 := by
    generalize ((π K L).app _ v : (Δ[1] : SSet.{u}) _⦋0⦌) 0 = i
    fin_cases i <;> simp
  · obtain ⟨a, ha⟩ := exists_comp_inl_eq_iff.2 (key 0 h)
    exact .inl ⟨yonedaEquiv a, by rw [← yonedaEquiv_comp, ha, Equiv.apply_symm_apply]⟩
  · obtain ⟨a, ha⟩ := exists_comp_inr_eq_iff.2 (key 1 h)
    exact .inr ⟨yonedaEquiv a, by rw [← yonedaEquiv_comp, ha, Equiv.apply_symm_apply]⟩

/-- Slices of a simplicial set with a small set of simplices over small diagrams have small sets of
simplices. -/
private lemma slice.small_sigma {C K : SSet.{u}} (p : K ⟶ C) [Small.{w} (Σ n : ℕ, C _⦋n⦌)]
    [Small.{w} (Σ n : ℕ, K _⦋n⦌)] : Small.{w} (Σ n : ℕ, (slice p) _⦋n⦌) := by
  have (n : ℕ) : Small.{w} ((slice p) _⦋n⦌) := by
    have : Small.{w} (Σ m : ℕ, (Δ[n] : SSet.{u}) _⦋m⦌) := by
      have (m : ℕ) : Small.{w} ((Δ[n] : SSet.{u}) _⦋m⦌) :=
        small_of_injective stdSimplex.objEquiv.injective
      infer_instance
    refine small_of_injective (β := (Σ m : ℕ, (join Δ[n] K) _⦋m⦌) → Σ m : ℕ, C _⦋m⦌)
      (f := fun x s ↦ ⟨s.1, (objEquiv x).val.app _ s.2⟩) fun x y h ↦ objEquiv.injective
        (Subtype.ext ?_)
    ext ⟨m⟩ s
    induction m using SimplexCategory.rec with | _ m
    exact eq_of_heq (Sigma.mk.inj_iff.1 (congrFun h ⟨m, s⟩)).2
  infer_instance

/-- The slice over a diagram in a full subcategory is the restriction of the slice of the ambient
simplicial set. -/
private lemma slice.isPullback_map_fullEnhancedSubcategory_ι {C K : SSet.{u}} {P : C _⦋0⦌ → Prop}
    (p : K ⟶ (C.fullEnhancedSubcategory P : SSet.{u})) :
    IsPullback (map (𝟙 K) (C.fullEnhancedSubcategory P).ι rfl) (π p)
      (π (𝟙 K ≫ p ≫ (C.fullEnhancedSubcategory P).ι)) (C.fullEnhancedSubcategory P).ι := by
  refine ⟨⟨map_π _ _ _⟩, ⟨Limits.PullbackCone.IsLimit.mk _
    (fun s ↦ homEquiv.symm ⟨Subcomplex.lift (homEquiv s.fst).val ?_, ?_⟩) (fun s ↦ ?_) (fun s ↦ ?_)
      fun s m hm _ ↦ ?_⟩⟩
  · rw [range_le_fullEnhancedSubcategory_iff]
    intro v
    obtain ⟨x, rfl⟩ | ⟨k, rfl⟩ := join.exists_eq_inl_or_inr v
    · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← comp_π, s.condition]
      exact (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (s.snd.app _ x).property
    · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, (homEquiv s.fst).property]
      exact (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (p.app _ k).property
  · rw [← cancel_mono (C.fullEnhancedSubcategory P).ι, Category.assoc, Subcomplex.lift_ι,
      (homEquiv s.fst).property, Category.id_comp]
  · apply hom_ext
    rw [homEquiv_comp_map_coe, Equiv.apply_symm_apply, Subcomplex.lift_ι, join.map_id]
    exact Category.id_comp _
  · rw [← cancel_mono (C.fullEnhancedSubcategory P).ι, comp_π, Equiv.apply_symm_apply,
      Category.assoc, Subcomplex.lift_ι, ← s.condition, comp_π]
  · apply hom_ext
    rw [Equiv.apply_symm_apply, ← cancel_mono (C.fullEnhancedSubcategory P).ι, Subcomplex.lift_ι,
      ← hm, homEquiv_comp_map_coe, join.map_id]
    exact (Category.id_comp _).symm

variable {C K : SSet.{max w u}} [C.Quasicategory] [IsLocallySmall.{w} C]
  [Small.{w} (Σ n : ℕ, K _⦋n⦌)]

private lemma slice.hasSmallSpaceModel_fiber_of_small [Small.{w} (C _⦋0⦌)] (p : K ⟶ C)
    (x : C _⦋0⦌) : HasSmallSpaceModel.{w} (fiber (π p) x : SSet.{max w u}) := by
  obtain ⟨A, _, _, hA⟩ := exists_small_isCategoricalEquivalence_ι.{w} C
  obtain ⟨G, -, ⟨adj⟩, -⟩ := hA.exists_mutual_adjunction
  obtain ⟨a, e, he⟩ := ((QCat.isCategoricalEquivalence_iff _).1 hA).2 x
  obtain ⟨H, hH⟩ := Homotopy.homotopyClass₂_surjective adj.unit
  have := adj.isIso_coneComparison_of_homotopyClass₂_eq_unit H hH p a
  have := e.isEquivalence_iff_isIso_homotopyCategoryHomMk.1 he
  -- The cones with apex `x` are equivalent to those over the small quasicategory `A`.
  have := small_sigma.{w} (p ≫ G.hom)
  let φ := RightFibration.transportClass (π p) e ≫ coneComparison G.hom p _ (H.component a)
  have hφ : IsIso φ := IsIso.comp_isIso' 
    (RightFibration.isIso_transportClass (π p) e) ‹_›
  obtain ⟨g, hg⟩ := SpacesΔ.homotopyClass_surjective φ
  have : IsWeakHomotopyEquivalence g := (SpacesΔ.isIso_homotopyClass_iff g).1 (hg ▸ hφ)
  have : Small.{w} (Σ n : ℕ, (fiber (π (p ≫ G.hom)) a : SSet.{max w u}) _⦋n⦌) :=
    small_of_injective
      (f := Sigma.map (β₂ := fun n ↦ (slice (p ≫ G.hom)) _⦋n⦌) id fun _ x ↦ x.val)
      (Function.injective_id.sigma_map fun _ ↦ Subtype.val_injective)
  have h := hasSmallSpaceModel_of_small.{w, u} (fiber (π (p ≫ G.hom)) a : SSet.{max w u})
  exact .of_isWeakHomotopyEquivalence g h

/-- **The space of cones over a small diagram in a locally small quasicategory with a given apex has
a small model.** -/
theorem slice.hasSmallSpaceModel_fiber (p : K ⟶ C) (x : C _⦋0⦌) :
    HasSmallSpaceModel.{w} (fiber (π p) x : SSet.{max w u}) := by
  let S : Set (C _⦋0⦌) := insert x (Set.range (p.app (op ⦋0⦌)))
  let F := C.fullEnhancedSubcategory (· ∈ S)
  have : Small.{w} (K _⦋0⦌) :=
    small_of_injective (f := Sigma.mk (β := fun n ↦ K _⦋n⦌) 0) sigma_mk_injective
  have : Small.{w} ((F : SSet.{max w u}) _⦋0⦌) :=
    small_of_injective (β := S)
      (f := fun x ↦ ⟨x.val, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 x.property⟩)
      fun x y h ↦ Subtype.ext (congrArg (fun s : S ↦ s.val) h)
  let q : K ⟶ (F : SSet.{max w u}) := Subcomplex.lift p
    ((range_le_fullEnhancedSubcategory_iff _ _).2 fun k ↦ .inr ⟨k, rfl⟩)
  have hq : 𝟙 K ≫ q ≫ F.ι = p := by rw [Category.id_comp, Subcomplex.lift_ι]
  clear_value q
  have hx : x ∈ S := Set.mem_insert _ _
  clear_value S
  subst hq
  exact (hasSmallSpaceModel_iff_of_iso (fiber.isoOfIsPullback
    (isPullback_map_fullEnhancedSubcategory_ι q)
    ⟨x, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 hx⟩)).1
      (hasSmallSpaceModel_fiber_of_small _ _)

/-- **The slice over a small diagram in a locally small quasicategory is locally small.** -/
instance slice.isLocallySmall (p : K ⟶ C) : IsLocallySmall.{w} (slice p) := by
  rw [← isLocallySmall_op_iff]
  refine .of_leftFibration (opFunctor.map (π p)) fun a ↦ ?_
  obtain ⟨a, rfl⟩ := C.opObjEquiv.symm.surjective a
  rw [fiber_opFunctor_map, ← hasSmallSpaceModel_iff_of_iso (Subcomplex.opIso _),
    hasSmallSpaceModel_op_iff]
  exact hasSmallSpaceModel_fiber p a

end SSet
