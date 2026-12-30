/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpaceULift
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.SeparateColimits
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.ULift

/-!
# Descent of presentability along universe lifts

The universe lift of a `κ`-accessible quasicategory is `κ`-accessible, and the universe lift of a
quasicategory with small colimits has small colimits. This file proves the converse statements. So a
quasicategory is `κ`-presentable if and only if it is so in a larger universe.

## Main results

* `SSet.hasColimitsOfSize_uliftFunctor_obj_iff`
* `SSet.isCardinalCompact_of_uliftFunctorObjEquiv`
* `SSet.isCardinalAccessible_uliftFunctor_obj_iff`
* `SSet.preservesColimitsOfSize_uliftFunctor_map_iff`

## References

* J. Lurie, *Higher Topos Theory*, Section 5.4.2.
-/

public section

open CategoryTheory Limits Simplicial

universe w v u

namespace SSet

variable {κ : Cardinal.{w}}

private lemma exists_isColimit_of_uliftFunctor {C K : SSet.{u}} (p : K ⟶ C)
    (h : ∃ c, coslice.IsColimit (uliftFunctor.{v}.map p) c) : ∃ c, coslice.IsColimit p c := by
  obtain ⟨φ, h, hφ⟩ := (exists_isColimitCocone_iff _).2 h
  obtain ⟨φ, rfl⟩ := uliftCocone_bijective.2 φ
  exact (exists_isColimitCocone_iff _).1 ⟨φ, uliftFunctor.{v}.map_injective (by
    rw [← inl_uliftCocone, h]), (isColimitCocone_uliftCocone_iff φ).1 hφ⟩

variable {C : SSet.{max w u}}

/-- If the universe lift of a simplicial set has `κ`-filtered colimits, then so does the simplicial
set. -/
theorem hasCardinalFilteredColimits_of_uliftFunctor_obj
    [(uliftFunctor.{v}.obj C).HasCardinalFilteredColimits κ] :
    C.HasCardinalFilteredColimits κ where
  exists_isColimit K _ _ p := by
    have := small_sigma_uliftFunctor K
    have : (uliftFunctor.{v}.obj K).IsCardinalFiltered κ :=
      (isCardinalFiltered_uliftFunctor_obj_iff K).2 inferInstance
    exact exists_isColimit_of_uliftFunctor.{v} p (HasCardinalFilteredColimits.exists_isColimit κ _)

/-- If the universe lift of a simplicial set has small colimits, then so does the simplicial set. -/
theorem hasColimitsOfSize_of_uliftFunctor_obj
    [HasColimitsOfSize.{w, max u v} (uliftFunctor.{v}.obj C)] : HasColimitsOfSize.{w, u} C where
  exists_isColimit K p := by
    refine exists_isColimit_of_uliftFunctor.{v} p ?_
    let e := (uliftFunctorCompIso.{w, u, v}).app K
    obtain ⟨φ, h, hφ⟩ := (exists_isColimitCocone_iff _).2
      (HasColimitsOfSize.exists_isColimit (e.inv ≫ uliftFunctor.{v}.map p))
    refine (exists_isColimitCocone_iff _).1 ⟨join.map e.hom (𝟙 _) ≫ φ, ?_,
      (isColimitCocone_map_comp_iff _ _).2 hφ⟩
    rw [join.inl_map_assoc, h, Iso.hom_inv_id_assoc]

/-- A simplicial set has small colimits if and only if its universe lift does. -/
theorem hasColimitsOfSize_uliftFunctor_obj_iff :
    HasColimitsOfSize.{w, max u v} (uliftFunctor.{v}.obj C) ↔ HasColimitsOfSize.{w, u} C :=
  ⟨fun _ ↦ hasColimitsOfSize_of_uliftFunctor_obj, fun _ ↦ hasColimitsOfSize_uliftFunctor_obj⟩

private lemma isIso_comma_map {A A' B : SSet.{u}} {i : A ⟶ B} {i' : A' ⟶ B} {b : B _⦋0⦌}
    (a : A' ⟶ A) [IsIso a] (h : a ≫ i = i') : IsIso (comma.map a h (b := b)) :=
  ⟨comma.map (inv a) (by rw [← h, IsIso.inv_hom_id_assoc]), by simp, by simp⟩

private lemma isWeakHomotopyEquivalence_map_of_uliftCocone {K C : SSet.{u}}
    {x : C _⦋0⦌} (φ : join K Δ[0] ⟶ C)
    (H : IsWeakHomotopyEquivalence (comma.map (i := uliftCocone.{v} φ)
      (b := C.uliftFunctorObjEquiv _ x) (join.inl _ Δ[0]) rfl)) :
    IsWeakHomotopyEquivalence (comma.map (i := φ) (b := x) (join.inl K Δ[0]) rfl) := by
  have h₁ : (joinPointUliftIso K).hom ≫ uliftFunctor.{v}.map φ = uliftCocone φ :=
    joinPointUliftIso_hom_comp φ
  have := isIso_comma_map (b := C.uliftFunctorObjEquiv.{v} _ x) _ h₁
  have h₃ : IsWeakHomotopyEquivalence (comma.map (i := uliftCocone.{v} φ)
      (b := C.uliftFunctorObjEquiv _ x) (join.inl _ Δ[0]) rfl ≫ comma.map _ h₁) := inferInstance
  rw [comma.map_comp] at h₃
  simp only [inl_joinPointUliftIso_hom] at h₃
  have h₂ : ∀ i' (hi : uliftFunctor.{v}.map (join.inl K Δ[0]) ≫ uliftFunctor.{v}.map φ = i'),
      IsWeakHomotopyEquivalence (comma.map (b := C.uliftFunctorObjEquiv.{v} _ x) _ hi) →
        IsWeakHomotopyEquivalence (uliftFunctor.{v}.map
          (comma.map (i := φ) (b := x) (join.inl K Δ[0]) rfl)) := by
    intro i' hi _
    obtain rfl : uliftFunctor.{v}.map (join.inl K Δ[0] ≫ φ) = i' := by
      rw [← hi, Functor.map_comp]
    have h := comma.uliftFunctor_map_map_comp_uliftIso_hom.{v} (i := φ) (b := x)
      (join.inl K Δ[0]) rfl
    have : IsWeakHomotopyEquivalence (uliftFunctor.{v}.map
        (comma.map (i := φ) (b := x) (join.inl K Δ[0]) rfl) ≫ (comma.uliftIso.{v} φ x).hom) := by
      rw [h]
      infer_instance
    exact .of_postcomp _ (comma.uliftIso.{v} φ x).hom
  have := h₂ _ _ h₃
  exact (isWeakHomotopyEquivalence_uliftFunctor_map_iff _).1 this

private lemma isWeakHomotopyEquivalence_map_congr {A D : SSet.{u}} {φ ψ : A.join Δ[0] ⟶ D}
    {x : D _⦋0⦌} {p : A ⟶ D} (h : φ = ψ) {hφ : join.inl A Δ[0] ≫ φ = p}
    (_ : IsWeakHomotopyEquivalence (comma.map (i := φ) (b := x) (join.inl A Δ[0]) hφ)) :
    IsWeakHomotopyEquivalence (comma.map (i := ψ) (b := x) (join.inl A Δ[0]) rfl) := by
  subst h
  subst hφ
  assumption

private lemma isWeakHomotopyEquivalence_map_of_eq {A D : SSet.{u}} {φ : A.join Δ[0] ⟶ D}
    {x : D _⦋0⦌} {p : A ⟶ D}
    (_ : IsWeakHomotopyEquivalence (comma.map (i := φ) (b := x) (join.inl A Δ[0]) rfl))
    (hφ : join.inl A Δ[0] ≫ φ = p) :
    IsWeakHomotopyEquivalence (comma.map (i := φ) (b := x) (join.inl A Δ[0]) hφ) := by
  subst hφ
  assumption

/-- A vertex is `κ`-compact if its universe lift is. -/
theorem isCardinalCompact_of_uliftFunctorObjEquiv {x : C _⦋0⦌}
    [IsCardinalCompact (C.uliftFunctorObjEquiv.{v} _ x) κ] : IsCardinalCompact x κ where
  hasCardinalFilteredColimits :=
    have := IsCardinalCompact.hasCardinalFilteredColimits (κ := κ) (C.uliftFunctorObjEquiv.{v} _ x)
    hasCardinalFilteredColimits_of_uliftFunctor_obj.{w, v}
  isWeakHomotopyEquivalence_map K _ _ p c hc := by
    have := small_sigma_uliftFunctor K
    have : (uliftFunctor.{v}.obj K).IsCardinalFiltered κ :=
      (isCardinalFiltered_uliftFunctor_obj_iff K).2 inferInstance
    have h := IsCardinalCompact.isWeakHomotopyEquivalence_map κ
      (x := C.uliftFunctorObjEquiv.{v} _ x)
      ((isColimitCocone_uliftCocone_iff.{v} _).2 ((isColimitCocone_iff c).2 hc))
    exact isWeakHomotopyEquivalence_map_of_eq (isWeakHomotopyEquivalence_map_of_uliftCocone.{v} _
      (isWeakHomotopyEquivalence_map_congr
        (congrArg Subtype.val (Equiv.apply_symm_apply _ _)) h)) (coslice.objEquiv c).property

variable [Quasicategory C]

private lemma generatesUnder_of_uliftFunctor {S : Set ((uliftFunctor.{v}.obj C) _⦋0⦌)}
    (hS : GeneratesUnderCardinalFilteredColimits S κ) :
    GeneratesUnderCardinalFilteredColimits (C.uliftFunctorObjEquiv.{v} _ ⁻¹' S) κ := by
  rw [generatesUnderCardinalFilteredColimits_iff] at hS ⊢
  intro x
  obtain ⟨K, _, _, p, hp, c, hc, hi⟩ := hS (C.uliftFunctorObjEquiv.{v} _ x)
  obtain ⟨L, hL, ⟨e⟩⟩ := exists_iso_uliftFunctor_obj_of_small.{w, v, u} K
  have : L.IsCardinalFiltered κ :=
    (isCardinalFiltered_uliftFunctor_obj_iff L).1 (.of_iso e.symm)
  obtain ⟨φ, hφ⟩ := uliftCocone_bijective.{v}.2
    (join.map e.hom (𝟙 _) ≫ (coslice.objEquiv c).val)
  have hφ' : IsColimitCocone φ := by
    rw [← isColimitCocone_uliftCocone_iff.{v}, hφ, isColimitCocone_map_comp_iff]
    exact (isColimitCocone_iff c).2 hc
  have h : uliftFunctor.{v}.map (join.inl _ _ ≫ φ) = e.hom ≫ p := by
    rw [← inl_uliftCocone, hφ, join.inl_map_assoc, (coslice.objEquiv c).property]
  refine ⟨L, hL, this, join.inl _ _ ≫ φ, fun k ↦ ?_, coslice.objEquiv.symm ⟨φ, rfl⟩,
    (isColimitCocone_iff_of_eq rfl).1 hφ', ?_⟩
  · rw [Set.mem_preimage, ← uliftFunctor_map_uliftFunctorObjEquiv, h]
    exact hp _
  · rw [coslice.π_app] at hi ⊢
    rw [Equiv.apply_symm_apply, ← HomotopyCategory.nonempty_iso_mk_uliftFunctorObjEquiv_iff.{v},
      ← uliftCocone_apex, hφ, join.inr_map_assoc, Category.id_comp]
    exact hi

/-- A quasicategory is `κ`-accessible if its universe lift is. -/
theorem isCardinalAccessible_of_uliftFunctor_obj
    [IsCardinalAccessible (uliftFunctor.{v}.obj C) κ] : IsCardinalAccessible C κ where
  isRegular := IsCardinalAccessible.isRegular (uliftFunctor.{v}.obj C)
  isLocallySmall := by
    have := IsCardinalAccessible.isLocallySmall (C := uliftFunctor.{v}.obj C) (κ := κ)
    exact (isLocallySmall_uliftFunctor_obj_iff).1 this
  hasCardinalFilteredColimits :=
    have := IsCardinalAccessible.hasCardinalFilteredColimits (C := uliftFunctor.{v}.obj C) (κ := κ)
    hasCardinalFilteredColimits_of_uliftFunctor_obj.{w, v}
  exists_generators := by
    obtain ⟨S, hS, h, hg⟩ :=
      IsCardinalAccessible.exists_generators (C := uliftFunctor.{v}.obj C) (κ := κ)
    refine ⟨_, ?_, fun y hy ↦ ?_, generatesUnder_of_uliftFunctor hg⟩
    · exact small_of_injective (β := S) (f := fun s ↦ ⟨_, s.property⟩) fun s t h ↦
        Subtype.ext ((C.uliftFunctorObjEquiv.{v} _).injective (congrArg Subtype.val h))
    · have := h _ hy
      exact isCardinalCompact_of_uliftFunctorObjEquiv.{w, v}

/-- A quasicategory is `κ`-accessible if and only if its universe lift is. -/
theorem isCardinalAccessible_uliftFunctor_obj_iff :
    IsCardinalAccessible (uliftFunctor.{v}.obj C) κ ↔ IsCardinalAccessible C κ :=
  ⟨fun _ ↦ isCardinalAccessible_of_uliftFunctor_obj.{w, v},
    fun _ ↦ isCardinalAccessible_uliftFunctor_obj⟩

omit [Quasicategory C] in
/-- A functor preserves small colimits if and only if its universe lift does. -/
theorem preservesColimitsOfSize_uliftFunctor_map_iff {D : SSet.{max w u}} (f : C ⟶ D) :
    PreservesColimitsOfSize.{w, max u v} (uliftFunctor.{v}.map f) ↔
      PreservesColimitsOfSize.{w, u} f := by
  rw [← preservesColimitsOfShapes_smallShape_iff, ← preservesColimitsOfShapes_smallShape_iff]
  refine forall_congr' fun L ↦ ?_
  let e : uliftFunctor.{v}.obj (smallShape.{w, u} L) ≅ smallShape.{w, max u v} L :=
    uliftFunctorCompIso.app L
  constructor
  · intro h φ hφ
    have := h (join.map e.inv (𝟙 _) ≫ uliftCocone φ)
      ((isColimitCocone_map_comp_iff _ _).2 ((isColimitCocone_uliftCocone_iff φ).2 hφ))
    rwa [Category.assoc, isColimitCocone_map_comp_iff, ← uliftCocone_comp,
      isColimitCocone_uliftCocone_iff] at this
  · intro h ψ hψ
    obtain ⟨φ, hφ⟩ := uliftCocone_bijective.2 (join.map e.hom (𝟙 _) ≫ ψ)
    rw [← isColimitCocone_map_comp_iff e.hom, ← Category.assoc, ← hφ, ← uliftCocone_comp,
      isColimitCocone_uliftCocone_iff]
    refine h φ ?_
    rwa [← isColimitCocone_uliftCocone_iff.{v}, hφ, isColimitCocone_map_comp_iff]

end SSet

end
