/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Universal
public import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.Cocone
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.SeparateColimits
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Density
import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.LeftComma
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.PreservesColimit
import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.Restriction
import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.SmallColimit
import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices

/-!
# Free cocompletions

Let `C` be a quasicategory and `P` a class of vertices of `C` such that every vertex of `C` is the
colimit of a small diagram in `P`, and such that `Hom_C(y, -)` preserves small colimits for every
`y` in `P`. We prove that `C` is the free completion of the full subcategory `C_P` under small
colimits: for every quasicategory `D` with small colimits, restriction to `C_P` is a trivial
fibration from the quasicategory of functors `C ⟶ D` that preserve small colimits to `Fun(C_P, D)`.
As for the `κ`-compact objects of a `κ`-accessible quasicategory, the functors that preserve small
colimits are the left Kan extensions from `C_P`.

## Main definitions

* `SSet.IsCompletelyCompactGenerating P`: the hypothesis on `P`.

## Main results

* `SSet.IsCompletelyCompactGenerating.preservesColimitsOfSize_iff`: functors that preserve small
  colimits are left Kan extensions.
* `SSet.IsCompletelyCompactGenerating.rlp_restrictFunctors_ι`: the universal property.
* `SSet.IsCompletelyCompactGenerating.isUniversal`: the universal property for a fully faithful
  functor `A ⟶ C` whose image generates `C`.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 5.1.5.5, Theorem 5.1.5.6 and Proposition 5.1.6.10.
-/

public section

universe w u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Simplicial MorphismProperty

namespace SSet

open QCat ColimitSketch

variable {C D : SSet.{max w u}}

/-- A class `P` of vertices of `C` consists of completely compact generators if maps out of the
vertices in `P` preserve small colimits, and every vertex of `C` is the colimit of a small diagram
in `P`. -/
structure IsCompletelyCompactGenerating (P : C _⦋0⦌ → Prop) : Prop where
  isWeakHomotopyEquivalence_map (y : C _⦋0⦌) (hy : P y) (K : SSet.{max w u})
    [Small.{w} (Σ n : ℕ, K _⦋n⦌)] (p : K ⟶ C) (a : (coslice p) _⦋0⦌) (ha : coslice.IsColimit p a) :
    IsWeakHomotopyEquivalence (comma.map (b := y) (join.inl K Δ[0]) (coslice.objEquiv a).property)
  exists_isColimit (x : C _⦋0⦌) : ∃ (K : SSet.{max w u}) (_ : Small.{w} (Σ n : ℕ, K _⦋n⦌))
    (p : K ⟶ C) (a : (coslice p) _⦋0⦌), (∀ k, P (p.app _ k)) ∧ coslice.IsColimit p a ∧
      (coslice.π _).app _ a = x

namespace IsCompletelyCompactGenerating

variable {P : C _⦋0⦌ → Prop} [Quasicategory C]

private lemma inr_eq {C K : SSet.{u}} {p : K ⟶ C} (a : (coslice p) _⦋0⦌) :
    join.inr _ _ ≫ (coslice.objEquiv a).val = const ((coslice.π _).app _ a) := by
  rw [coslice.π_app, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

/-- The map to `C_P ×_C C_{/x}` given by a colimit cocone of a small diagram in `P` is final. -/
private lemma isFinal_lift (hP : IsCompletelyCompactGenerating.{w, u} P) {K : SSet.{max w u}}
    [Small.{w} (Σ n : ℕ, K _⦋n⦌)] (p : K ⟶ C.fullEnhancedSubcategory P)
    {a : (coslice (p ≫ (C.fullEnhancedSubcategory P).ι)) _⦋0⦌} (ha : coslice.IsColimit _ a)
    {x : C _⦋0⦌} (hx : join.inr _ _ ≫ (coslice.objEquiv a).val = const x) :
    IsFinal (leftComma.lift p (coslice.objEquiv a).val hx (coslice.objEquiv a).property) := by
  refine (leftComma.isFinal_iff_of_fullEnhancedSubcategory _).2 fun y hy ↦ ?_
  rw [leftComma.lift_toSlice]
  exact isWeaklyContractible_comma_homEquiv_symm_of_isWeakHomotopyEquivalence hx y
    (hP.isWeakHomotopyEquivalence_map _ hy K _ a ha)

omit [Quasicategory C] in
private lemma exists_isColimit' (hP : IsCompletelyCompactGenerating.{w, u} P) (x : C _⦋0⦌) :
    ∃ (K : SSet.{max w u}) (_ : Small.{w} (Σ n : ℕ, K _⦋n⦌)) (p : K ⟶ C.fullEnhancedSubcategory P)
      (a : (coslice (p ≫ (C.fullEnhancedSubcategory P).ι)) _⦋0⦌), coslice.IsColimit _ a ∧
        join.inr _ _ ≫ (coslice.objEquiv a).val = const x := by
  obtain ⟨K, hK, p, a, hp, ha, rfl⟩ := hP.exists_isColimit x
  obtain ⟨p, rfl⟩ : ∃ p' : K ⟶ C.fullEnhancedSubcategory P,
      p' ≫ (C.fullEnhancedSubcategory P).ι = p :=
    ⟨Subcomplex.lift p ((range_le_fullEnhancedSubcategory_iff _ _).2 hp), Subcomplex.lift_ι _ _⟩
  exact ⟨K, hK, p, a, ha, inr_eq.{max w u} a⟩

variable [Quasicategory D]

/-- A functor that preserves small colimits is a left Kan extension of its restriction to `P`. -/
theorem isColimit_pointwiseCocone (hP : IsCompletelyCompactGenerating.{w, u} P) (G : C ⟶ D)
    [PreservesColimitsOfSize.{w, u} G] (x : C _⦋0⦌) :
    coslice.IsColimit _ (leftComma.pointwiseCocone (C.fullEnhancedSubcategory P).ι x G) := by
  obtain ⟨K, _, p, a, ha, hx⟩ := hP.exists_isColimit' x
  have hG := PreservesColimitsOfSize.isColimit_map_of_small.{w, u} G (Category.id_comp _) ha
  refine (coslice.isColimit_map_iff_of_isFinal (hP.isFinal_lift p ha hx)
    (p := leftComma.π _ x ≫ (C.fullEnhancedSubcategory P).ι ≫ G)
    (r := (p ≫ (C.fullEnhancedSubcategory P).ι) ≫ G) (by
      rw [Category.comp_id, leftComma.lift_π_assoc, Category.assoc]) _).1 (hG.of_val_eq ?_)
  have hv := leftComma.map_lift_coconeMap p (coslice.objEquiv a).val hx
    (coslice.objEquiv a).property
  rw [coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe,
    leftComma.objEquiv_pointwiseCocone_coe, Category.comp_id, reassoc_of% hv, join.map_id,
    Category.id_comp]

/-- Every functor from `C_P` to a quasicategory with small colimits has a left Kan extension. -/
theorem exists_isColimit_leftComma (hP : IsCompletelyCompactGenerating.{w, u} P)
    [HasColimitsOfSize.{w, u} D] (F : (C.fullEnhancedSubcategory P : SSet) ⟶ D) (x : C _⦋0⦌) :
    ∃ c, coslice.IsColimit (leftComma.π (C.fullEnhancedSubcategory P).ι x ≫ F) c := by
  obtain ⟨K, _, p, a, ha, hx⟩ := hP.exists_isColimit' x
  exact (coslice.exists_isColimit_iff_of_isFinal (hP.isFinal_lift p ha hx)
    (p := leftComma.π _ x ≫ F) rfl).1
    (HasColimitsOfSize.exists_isColimit_of_small.{w, u} _)

/-- A functor to a quasicategory with small colimits preserves small colimits if and only if it is a
left Kan extension of its restriction to `P`. -/
theorem preservesColimitsOfSize_iff (hP : IsCompletelyCompactGenerating.{w, u} P)
    [HasColimitsOfSize.{w, u} D] {G : C ⟶ D} : PreservesColimitsOfSize.{w, u} G ↔
      ∀ x, coslice.IsColimit _ (leftComma.pointwiseCocone (C.fullEnhancedSubcategory P).ι x G) := by
  refine ⟨fun _ ↦ hP.isColimit_pointwiseCocone G, fun hG ↦ ⟨fun K p q h c hc ↦ ?_⟩⟩
  obtain rfl : p ≫ G = q := by rw [← h, Category.id_comp]
  have := small_sigma_uliftFunctor.{w, w, u} K
  have hi (n : ℕ) : HasLiftingProperty ∂Δ[n + 1].ι (C.fullEnhancedSubcategory P).ι :=
    hasLiftingProperty_fullEnhancedSubcategory_ι _ _ fun y ↦
      ⟨⟨y, by rw [boundary_obj_eq_univ 0 (n + 1)]; trivial⟩, rfl⟩
  refine coslice.isColimit_map_of_isLeftKanExtension _ hi hG (inr_eq.{max w u} c) ?_
    (HasColimitsOfSize.exists_isColimit _)
  rintro y ⟨z, hz⟩
  exact isWeaklyContractible_comma_homEquiv_symm_of_isWeakHomotopyEquivalence _ y
    (hP.isWeakHomotopyEquivalence_map _
      (hz ▸ (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 z.property) _ _ c hc)

/-- **Free cocompletion.** Restriction to a class of completely compact generators is a trivial
fibration from the quasicategory of functors `C ⟶ D` that preserve small colimits to
`Fun(C_P, D)`, for every quasicategory `D` with small colimits. -/
theorem rlp_restrictFunctors_ι (hP : IsCompletelyCompactGenerating.{w, u} P)
    [HasColimitsOfSize.{w, u} D] : (monomorphisms SSet.{max w u}).rlp (restrictFunctors
      (X := .discrete smallShape.{w, u} (C.fullEnhancedSubcategory P))
      (Y := .ofSSet smallShape.{w, u} C) (D := D)
      (C.fullEnhancedSubcategory P).ι fun _ _ _ _ h ↦ h.elim) := by
  have h₁ : leftKanExtendable D (C.fullEnhancedSubcategory P).ι =
      ((ihom (C.fullEnhancedSubcategory P : SSet)).obj D).fullEnhancedSubcategory fun F ↦
        (discrete smallShape.{w, u} (C.fullEnhancedSubcategory P)).IsContinuous
          (ihomObj₀Equiv _ D F) := by
    rw [leftKanExtendable_def]
    congr 1
    ext F
    exact ⟨fun _ _ _ h ↦ h.elim, fun _ ↦ hP.exists_isColimit_leftComma _⟩
  have h₂ : leftKanExtensions D (C.fullEnhancedSubcategory P).ι =
      ((ihom C).obj D).fullEnhancedSubcategory fun F ↦
        (ofSSet smallShape.{w, u} C).IsContinuous (ihomObj₀Equiv _ D F) := by
    rw [leftKanExtensions_def]
    congr 1
    ext F
    exact hP.preservesColimitsOfSize_iff.symm.trans
      (preservesColimitsOfShapes_smallShape_iff _).symm
  have h := leftKanExtensions.rlp_restriction D P
  have key {S S' : ((ihom C).obj D).Subcomplex}
      {T T' : ((ihom (C.fullEnhancedSubcategory P : SSet)).obj D).Subcomplex} (hS : S = S')
      (hT : T = T') {r : (S : SSet) ⟶ T} {r' : (S' : SSet) ⟶ T'}
      (hr : r ≫ T.ι = S.ι ≫ (pre (C.fullEnhancedSubcategory P).ι).app D)
      (hr' : r' ≫ T'.ι = S'.ι ≫ (pre (C.fullEnhancedSubcategory P).ι).app D)
      (h : (monomorphisms SSet.{max w u}).rlp r) : (monomorphisms SSet.{max w u}).rlp r' := by
    subst hS hT
    obtain rfl : r = r' := by rw [← cancel_mono T.ι, hr, hr']
    exact h
  exact key h₂ h₁ (leftKanExtensions.restriction_ι _ _) (restrictFunctors_ι _ _) h

/-- **Free cocompletion of a quasicategory.** Let `F : A ⟶ C` be a fully faithful functor whose
values are completely compact generators of `C`. Restriction along `F` is a categorical equivalence
from the quasicategory of functors `C ⟶ D` that preserve small colimits to `Fun(A, D)`, for every
quasicategory `D` with small colimits. -/
theorem isUniversal {A C : QCat.{max w u}} (F : A ⟶ C)
    (hF : ∀ a b, IsWeakHomotopyEquivalence (rightMappingSpace.map a b F.hom))
    (hP : IsCompletelyCompactGenerating.{w, u} (C := C.obj) (· ∈ Set.range (F.hom.app (op ⦋0⦌))))
    {Q : ObjectProperty QCat.{max w u}} (hQ : ∀ D, Q D → HasColimitsOfSize.{w, u} D.obj) :
    IsUniversal (X := .discrete smallShape.{w, u} A.obj) Q F.hom where
  isContinuous _ _ h := h.elim
  isCategoricalEquivalence D hD := by
    have := hQ D hD
    let S := C.obj.fullEnhancedSubcategory (· ∈ Set.range (F.hom.app (op ⦋0⦌)))
    let S' : QCat.{max w u} := ⟨S, inferInstance⟩
    have hr : Subcomplex.range F.hom ≤ S :=
      (range_le_fullEnhancedSubcategory_iff _ _).2 fun a ↦ ⟨a, rfl⟩
    let g : A ⟶ S' := ObjectProperty.homMk (Subcomplex.lift F.hom hr)
    have hgF : g.hom ≫ S.ι = F.hom := Subcomplex.lift_ι _ hr
    have hg : IsCategoricalEquivalence g := by
      refine (isCategoricalEquivalence_iff g).2 ⟨fun a b ↦ ?_, fun y ↦ ?_⟩
      · have : IsIso (rightMappingSpace.map (g.hom.app _ a) (g.hom.app _ b) S.ι) :=
          rightMappingSpace.isIso_map_fullEnhancedSubcategory_ι _ _ _
        have h : IsWeakHomotopyEquivalence (rightMappingSpace.map a b (g.hom ≫ S.ι)) := hF a b
        rw [rightMappingSpace.map_comp] at h
        exact .of_postcomp _ (rightMappingSpace.map (g.hom.app _ a) (g.hom.app _ b) S.ι)
      · obtain ⟨a, ha⟩ := (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 y.property
        obtain rfl : g.hom.app _ a = y := Subtype.ext ha
        exact ⟨a, Edge.id _, Edge.isEquivalence_id _⟩
    have h₁ : IsCategoricalEquivalence
        (X := ⟨(discrete smallShape.{w, u} (S : SSet)).functors D.obj, inferInstance⟩)
        (Y := ⟨(discrete smallShape.{w, u} A.obj).functors D.obj, inferInstance⟩)
        (ObjectProperty.homMk (restrictFunctors (X := discrete smallShape.{w, u} A.obj)
          (Y := discrete smallShape.{w, u} (S : SSet)) g.hom fun _ _ _ _ h ↦ h.elim)) :=
      (hg.pre_app D.obj).of_comp_fullEnhancedSubcategory_ι_eq (restrictFunctors_ι _ _)
        (fun x ↦ ⟨fun _ _ _ h ↦ h.elim, fun _ _ _ h ↦ h.elim⟩) fun _ _ _ _ _ _ _ h ↦ h.elim
    have h₂ := (IsCategoricalEquivalence.of_rlp_monomorphisms
      (X := ⟨(ofSSet smallShape.{w, u} C.obj).functors D.obj, inferInstance⟩)
      (Y := ⟨(discrete smallShape.{w, u} (S : SSet)).functors D.obj, inferInstance⟩)
      (p := ObjectProperty.homMk _) (hP.rlp_restrictFunctors_ι (D := D.obj))).comp h₁
    refine (congrArg IsCategoricalEquivalence ?_).mp h₂
    exact ObjectProperty.hom_ext _ (restrictFunctors_comp (D := D.obj)
      (X := discrete smallShape.{w, u} A.obj) (Y := discrete smallShape.{w, u} (S : SSet))
      (Z := ofSSet smallShape.{w, u} C.obj) (fun _ _ _ _ h ↦ h.elim) (fun _ _ _ _ h ↦ h.elim) hgF
      fun _ _ _ _ h ↦ h.elim)

end IsCompletelyCompactGenerating

end SSet

end
