/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.ULift
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.ULift
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
public import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.Coslice
public import TauCeti.AlgebraicTopology.SimplicialSet.SmallFamily
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.ULift

/-!
# Accessible quasicategories in a larger universe

The notions of `κ`-filtered colimit, `κ`-compact object and `κ`-accessible quasicategory refer to
diagrams whose sets of simplices are small in a universe `w`, while the quasicategory itself may
live in a larger universe. They do not change when the quasicategory is lifted to a still larger
universe:

* `SSet.hasCardinalFilteredColimits_uliftFunctor_obj`, `SSet.hasColimitsOfSize_uliftFunctor_obj`;
* `SSet.IsCardinalCompact.uliftFunctorObjEquiv`: the lift of a `κ`-compact vertex is `κ`-compact;
* `SSet.isCardinalAccessible_uliftFunctor_obj`: the lift of a `κ`-accessible quasicategory is
  `κ`-accessible;
* `SSet.isCardinalCompact_uliftFunctorObjEquiv_iff`: in this case the `κ`-compact vertices of the
  lift are the lifts of the `κ`-compact vertices.
-/

public section

open CategoryTheory Limits Simplicial

universe w v u

namespace SSet

variable {κ : Cardinal.{w}}

/-- A simplicial set whose simplices form a `w`-small type is isomorphic to the universe lift of one
in any universe containing `w`. -/
lemma exists_iso_uliftFunctor_obj_of_small (K : SSet.{max w u v})
    [Small.{w} (Σ n : ℕ, K _⦋n⦌)] : ∃ L : SSet.{max w u}, Small.{w} (Σ n : ℕ, L _⦋n⦌) ∧
      Nonempty (uliftFunctor.{v}.obj L ≅ K) := by
  obtain ⟨L, ⟨e⟩⟩ := exists_iso_uliftFunctor_obj.{w, max u v} K
  exact ⟨uliftFunctor.{u}.obj L, small_sigma_uliftFunctor L, ⟨uliftFunctorCompIso.app L ≪≫ e⟩⟩

private lemma mem_degenerate_uliftFunctorObjEquiv_iff {K : SSet.{u}} {n : ℕ} (x : K _⦋n⦌) :
    K.uliftFunctorObjEquiv.{v} _ x ∈ (uliftFunctor.{v}.obj K).degenerate n ↔
      x ∈ K.degenerate n := by
  rw [mem_degenerate_iff, mem_degenerate_iff]
  refine exists_congr fun m ↦ exists_congr fun _ ↦ exists_congr fun f ↦ exists_congr fun _ ↦ ?_
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := (K.uliftFunctorObjEquiv.{v} _).surjective y
    exact ⟨y, (K.uliftFunctorObjEquiv.{v} _).injective
      ((uliftFunctor_obj_map_uliftFunctorObjEquiv ..).symm.trans hy)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨K.uliftFunctorObjEquiv _ y, uliftFunctor_obj_map_uliftFunctorObjEquiv ..⟩

/-- The universe lift does not change the number of nondegenerate simplices. -/
lemma hasCardinalLT_N_uliftFunctor_obj_iff (K : SSet.{u}) :
    HasCardinalLT (uliftFunctor.{v}.obj K).N κ ↔ HasCardinalLT K.N κ := by
  constructor
  · refine fun h ↦ h.of_injective (fun x ↦ N.mk (K.uliftFunctorObjEquiv _ x.simplex) fun h ↦
      x.nonDegenerate ((mem_degenerate_uliftFunctorObjEquiv_iff _).1 h)) fun x y h ↦ ?_
    obtain ⟨n, x, rfl⟩ := x.mk_surjective
    obtain ⟨m, y, rfl⟩ := y.mk_surjective
    obtain ⟨hd, h⟩ := (S.ext_iff' _ _).1 ((N.ext_iff _ _).1 h)
    have hd : n = m := hd
    subst hd
    obtain rfl : x = y := Subtype.ext ((K.uliftFunctorObjEquiv _).injective h)
    rfl
  · refine fun h ↦ h.of_injective (fun x ↦ N.mk ((K.uliftFunctorObjEquiv _).symm x.simplex)
      fun h ↦ x.nonDegenerate (by
        rwa [← mem_degenerate_uliftFunctorObjEquiv_iff, Equiv.apply_symm_apply] at h))
      fun x y h ↦ ?_
    obtain ⟨n, x, rfl⟩ := x.mk_surjective
    obtain ⟨m, y, rfl⟩ := y.mk_surjective
    obtain ⟨hd, h⟩ := (S.ext_iff' _ _).1 ((N.ext_iff _ _).1 h)
    have hd : n = m := hd
    subst hd
    obtain rfl : x = y := Subtype.ext ((K.uliftFunctorObjEquiv _).symm.injective h)
    rfl

/-- The universe lift preserves and reflects `κ`-filtered simplicial sets. -/
theorem isCardinalFiltered_uliftFunctor_obj_iff (K : SSet.{max w u}) :
    (uliftFunctor.{v}.obj K).IsCardinalFiltered κ ↔ K.IsCardinalFiltered κ := by
  refine ⟨fun h ↦ ⟨fun Y hY f ↦ ?_⟩, fun h ↦ ⟨fun Y hY f ↦ ?_⟩⟩
  · obtain ⟨F, hF⟩ := h.exists_join_extension ((hasCardinalLT_N_uliftFunctor_obj_iff Y).2 hY)
      (uliftFunctor.{v}.map f)
    obtain ⟨F, rfl⟩ := uliftCocone_bijective.2 F
    exact ⟨F, uliftFunctor.{v}.map_injective (by rw [← inl_uliftCocone, hF])⟩
  · have := small_of_hasCardinalLT.{w, max u v} hY
    obtain ⟨Y', -, ⟨e⟩⟩ := exists_iso_uliftFunctor_obj_of_small.{w, v, u} Y
    obtain ⟨F, hF⟩ := h.exists_join_extension ((hasCardinalLT_N_uliftFunctor_obj_iff Y').1
      ((hasCardinalLT_N_iff_of_iso e).2 hY)) (uliftFunctor.{v}.preimage (e.hom ≫ f))
    refine ⟨join.map e.inv (𝟙 _) ≫ uliftCocone F, ?_⟩
    rw [join.inl_map_assoc, inl_uliftCocone, hF, Functor.map_preimage, Iso.inv_hom_id_assoc]

/-- A diagram in the universe lift, indexed by a simplicial set isomorphic to a universe lift, has a
colimit if the corresponding diagram in the original simplicial set has one. -/
private lemma exists_isColimit_of_iso {C L : SSet.{u}} {K : SSet.{max u v}}
    (e : uliftFunctor.{v}.obj L ≅ K)
    (p : K ⟶ uliftFunctor.{v}.obj C)
    (h : ∃ c, coslice.IsColimit (uliftFunctor.{v}.preimage (e.hom ≫ p)) c) :
    ∃ c, coslice.IsColimit p c := by
  obtain ⟨φ, h, hφ⟩ := (exists_isColimitCocone_iff _).2 h
  refine (exists_isColimitCocone_iff _).1 ⟨join.map e.inv (𝟙 _) ≫ uliftCocone φ, ?_,
    (isColimitCocone_map_comp_iff _ _).2 ((isColimitCocone_uliftCocone_iff φ).2 hφ)⟩
  rw [join.inl_map_assoc, inl_uliftCocone, h, Functor.map_preimage, Iso.inv_hom_id_assoc]

variable {C : SSet.{max w u}}

/-- The universe lift of a simplicial set with `κ`-filtered colimits has `κ`-filtered colimits. -/
theorem hasCardinalFilteredColimits_uliftFunctor_obj [C.HasCardinalFilteredColimits κ] :
    (uliftFunctor.{v}.obj C).HasCardinalFilteredColimits κ where
  exists_isColimit K _ _ p := by
    obtain ⟨L, _, ⟨e⟩⟩ := exists_iso_uliftFunctor_obj_of_small.{w, v, u} K
    have : L.IsCardinalFiltered κ :=
      (isCardinalFiltered_uliftFunctor_obj_iff L).1 (.of_iso e.symm)
    exact exists_isColimit_of_iso.{v, max w u} e p
      (HasCardinalFilteredColimits.exists_isColimit κ _)

/-- The universe lift of a simplicial set with small colimits has small colimits. -/
theorem hasColimitsOfSize_uliftFunctor_obj [HasColimitsOfSize.{w, u} C] :
    HasColimitsOfSize.{w, max u v} (uliftFunctor.{v}.obj C) where
  exists_isColimit K p :=
    exists_isColimit_of_iso.{v, max w u} (uliftFunctorCompIso.app K) p
      (HasColimitsOfSize.exists_isColimit _)


private lemma isIso_comma_map {A A' B : SSet.{u}} {i : A ⟶ B} {i' : A' ⟶ B} {b : B _⦋0⦌}
    (a : A' ⟶ A) [IsIso a] (h : a ≫ i = i') : IsIso (comma.map a h (b := b)) :=
  ⟨comma.map (inv a) (by rw [← h, IsIso.inv_hom_id_assoc]), by simp, by simp⟩

/-- The comparison of comma simplicial sets for a cocone in the universe lift. -/
private lemma isWeakHomotopyEquivalence_map_uliftCocone {K C : SSet.{u}}
    {x : C _⦋0⦌} (φ : join K Δ[0] ⟶ C)
    [IsWeakHomotopyEquivalence (comma.map (i := φ) (b := x) (join.inl K Δ[0]) rfl)] :
    IsWeakHomotopyEquivalence (comma.map (i := uliftCocone.{v} φ)
      (b := C.uliftFunctorObjEquiv _ x) (join.inl _ Δ[0]) rfl) := by
  have h₁ : (joinPointUliftIso K).hom ≫ uliftFunctor.{v}.map φ = uliftCocone φ :=
    joinPointUliftIso_hom_comp φ
  have := isIso_comma_map (b := C.uliftFunctorObjEquiv.{v} _ x) _ h₁
  have h₂ : ∀ i' (hi : uliftFunctor.{v}.map (join.inl K Δ[0]) ≫ uliftFunctor.{v}.map φ = i'),
      IsWeakHomotopyEquivalence (comma.map (b := C.uliftFunctorObjEquiv.{v} _ x) _ hi) := by
    intro i' hi
    obtain rfl : uliftFunctor.{v}.map (join.inl K Δ[0] ≫ φ) = i' := by
      rw [← hi, Functor.map_comp]
    have := isWeakHomotopyEquivalence_uliftFunctor_map.{v}
      (comma.map (i := φ) (b := x) (join.inl K Δ[0]) rfl)
    have h := comma.uliftFunctor_map_map_comp_uliftIso_hom.{v} (i := φ) (b := x)
      (join.inl K Δ[0]) rfl
    have : IsWeakHomotopyEquivalence ((comma.uliftIso.{v} (join.inl K Δ[0] ≫ φ) x).hom ≫
        comma.map (uliftFunctor.{v}.map (join.inl K Δ[0])) hi) := by
      rw [← h]
      infer_instance
    exact .of_precomp (comma.uliftIso _ _).hom _
  have h₃ : IsWeakHomotopyEquivalence (comma.map (i := uliftCocone.{v} φ)
      (b := C.uliftFunctorObjEquiv _ x) (join.inl _ Δ[0]) rfl ≫ comma.map _ h₁) := by
    rw [comma.map_comp]
    simp only [inl_joinPointUliftIso_hom]
    exact h₂ _ _
  exact .of_postcomp _ (comma.map _ h₁)

private lemma isWeakHomotopyEquivalence_map_congr {A D : SSet.{u}} {φ ψ : A.join Δ[0] ⟶ D}
    {x : D _⦋0⦌} {p : A ⟶ D} (h : φ = ψ) {hφ : join.inl A Δ[0] ≫ φ = p}
    (_ : IsWeakHomotopyEquivalence (comma.map (i := φ) (b := x) (join.inl A Δ[0]) hφ))
    (hψ : join.inl A Δ[0] ≫ ψ = p) :
    IsWeakHomotopyEquivalence (comma.map (i := ψ) (b := x) (join.inl A Δ[0]) hψ) := by
  subst h
  assumption

/-- Reindexing along an isomorphism does not change the comparison of comma simplicial sets. -/
private lemma isWeakHomotopyEquivalence_map_of_iso {A B D : SSet.{u}} (i : A ⟶ B) [IsIso i]
    {φ : join B Δ[0] ⟶ D} {y : D _⦋0⦌}
    [IsWeakHomotopyEquivalence (comma.map (i := φ) (b := y) (join.inl B Δ[0]) rfl)]
    {ψ : join A Δ[0] ⟶ D} (hψ : join.map i (𝟙 _) ≫ φ = ψ) {p : A ⟶ D}
    (hp : join.inl A Δ[0] ≫ ψ = p) :
    IsWeakHomotopyEquivalence (comma.map (i := ψ) (b := y) (join.inl A Δ[0]) hp) := by
  have := isIso_comma_map (b := y) _ hψ
  have h : i ≫ join.inl B Δ[0] ≫ φ = p := by rw [← hp, ← hψ, join.inl_map_assoc]
  have := isIso_comma_map (b := y) _ h
  have : IsWeakHomotopyEquivalence
      (comma.map (i := ψ) (b := y) (join.inl A Δ[0]) hp ≫ comma.map _ hψ) := by
    have h' := comma.map_comp (b := y) (join.inl B Δ[0]) rfl i h
    rw [comma.map_comp]
    simp only [join.inl_map]
    rw [← h']
    infer_instance
  exact .of_postcomp _ (comma.map _ hψ)

/-- Let `c` be a colimit cocone in the universe lift of `C`, on a small diagram `K`. Mapping out of
the lift of `x` takes `c` to a colimit of spaces if mapping out of `x` does this for all colimit
cocones in `C` on small diagrams whose universe lift is isomorphic to `K`. -/
theorem isWeakHomotopyEquivalence_map_uliftFunctorObjEquiv {x : C _⦋0⦌} (K : SSet.{max w u v})
    [Small.{w} (Σ n : ℕ, K _⦋n⦌)] {p : K ⟶ uliftFunctor.{v}.obj C} {c : (coslice p) _⦋0⦌}
    (hc : coslice.IsColimit p c)
    (h : ∀ (L : SSet.{max w u}) [Small.{w} (Σ n : ℕ, L _⦋n⦌)],
      Nonempty (uliftFunctor.{v}.obj L ≅ K) → ∀ φ : join L Δ[0] ⟶ C, IsColimitCocone φ →
        IsWeakHomotopyEquivalence (comma.map (i := φ) (b := x) (join.inl L Δ[0]) rfl)) :
    IsWeakHomotopyEquivalence (comma.map (b := C.uliftFunctorObjEquiv.{v} _ x) (join.inl K Δ[0])
      (coslice.objEquiv c).property) := by
  obtain ⟨L, _, ⟨e⟩⟩ := exists_iso_uliftFunctor_obj_of_small.{w, v, u} K
  obtain ⟨φ, hφ⟩ := uliftCocone_bijective.{v}.2
    (join.map e.hom (𝟙 _) ≫ (coslice.objEquiv c).val)
  have hφ' : IsColimitCocone φ := by
    rw [← isColimitCocone_uliftCocone_iff.{v}, hφ, isColimitCocone_map_comp_iff]
    exact (isColimitCocone_iff c).2 hc
  have := h L ⟨e⟩ φ hφ'
  have := isWeakHomotopyEquivalence_map_uliftCocone.{v} (x := x) φ
  refine isWeakHomotopyEquivalence_map_of_iso e.inv (φ := uliftCocone φ) ?_ _
  rw [hφ, ← join.map_comp_assoc]
  simp

/-- The universe lift of a `κ`-compact vertex is `κ`-compact. -/
theorem IsCardinalCompact.uliftFunctorObjEquiv {x : C _⦋0⦌} [IsCardinalCompact x κ] :
    IsCardinalCompact (C.uliftFunctorObjEquiv.{v} _ x) κ where
  hasCardinalFilteredColimits :=
    have := IsCardinalCompact.hasCardinalFilteredColimits (κ := κ) x
    hasCardinalFilteredColimits_uliftFunctor_obj
  isWeakHomotopyEquivalence_map K _ _ p c hc := by
    refine isWeakHomotopyEquivalence_map_uliftFunctorObjEquiv.{w} K hc fun L _ ⟨e⟩ φ hφ ↦ ?_
    have : L.IsCardinalFiltered κ :=
      (isCardinalFiltered_uliftFunctor_obj_iff L).1 (.of_iso e.symm)
    exact isWeakHomotopyEquivalence_map_congr
      (congrArg Subtype.val (Equiv.apply_symm_apply _ _))
      (IsCardinalCompact.isWeakHomotopyEquivalence_map κ (x := x) hφ) rfl

variable [Quasicategory C]

private lemma generatesUnder {S : Set (C _⦋0⦌)}
    (hS : GeneratesUnderCardinalFilteredColimits S κ) :
    GeneratesUnderCardinalFilteredColimits (C.uliftFunctorObjEquiv.{v} _ '' S) κ := by
  rw [generatesUnderCardinalFilteredColimits_iff] at hS ⊢
  intro y
  obtain ⟨x, rfl⟩ := (C.uliftFunctorObjEquiv.{v} _).surjective y
  obtain ⟨K, _, _, p, hp, c, hc, hi⟩ := hS x
  have h : join.inl _ _ ≫ uliftCocone.{v} (coslice.objEquiv c).val = uliftFunctor.{v}.map p := by
    rw [inl_uliftCocone, (coslice.objEquiv c).property]
  refine ⟨uliftFunctor.{v}.obj K, small_sigma_uliftFunctor K,
    (isCardinalFiltered_uliftFunctor_obj_iff K).2 inferInstance, uliftFunctor.{v}.map p,
    fun k ↦ ?_, coslice.objEquiv.symm ⟨_, h⟩, (isColimitCocone_iff_of_eq h).1
      ((isColimitCocone_uliftCocone_iff _).2 ((isColimitCocone_iff c).2 hc)), ?_⟩
  · obtain ⟨k, rfl⟩ := (K.uliftFunctorObjEquiv.{v} _).surjective k
    exact ⟨_, hp k, (uliftFunctor_map_uliftFunctorObjEquiv ..).symm⟩
  · rw [coslice.π_app, Equiv.apply_symm_apply, uliftCocone_apex,
      HomotopyCategory.nonempty_iso_mk_uliftFunctorObjEquiv_iff, ← coslice.π_app]
    exact hi

/-- **The universe lift of a `κ`-accessible quasicategory is `κ`-accessible.** -/
theorem isCardinalAccessible_uliftFunctor_obj [IsCardinalAccessible C κ] :
    IsCardinalAccessible (uliftFunctor.{v}.obj C) κ where
  isRegular := IsCardinalAccessible.isRegular C
  isLocallySmall :=
    have := IsCardinalAccessible.isLocallySmall (C := C) (κ := κ)
    inferInstance
  hasCardinalFilteredColimits :=
    have := IsCardinalAccessible.hasCardinalFilteredColimits (C := C) (κ := κ)
    hasCardinalFilteredColimits_uliftFunctor_obj
  exists_generators := by
    obtain ⟨S, hS, h, hg⟩ := IsCardinalAccessible.exists_generators (C := C) (κ := κ)
    refine ⟨_, small_image _ S, ?_, generatesUnder hg⟩
    rintro _ ⟨y, hy, rfl⟩
    have := h y hy
    exact .uliftFunctorObjEquiv

/-- The `κ`-compact vertices of the universe lift of a `κ`-accessible quasicategory are the lifts of
the `κ`-compact vertices. -/
theorem isCardinalCompact_uliftFunctorObjEquiv_iff [IsCardinalAccessible C κ] {x : C _⦋0⦌} :
    IsCardinalCompact (C.uliftFunctorObjEquiv.{v} _ x) κ ↔ IsCardinalCompact x κ := by
  obtain ⟨S, -, h, hg⟩ := IsCardinalAccessible.exists_generators (C := C) (κ := κ)
  rw [hg.isCardinalCompact_iff h, (generatesUnder.{w, v, u} hg).isCardinalCompact_iff]
  · simp only [Set.exists_mem_image, HomotopyCategory.nonempty_retract_mk_uliftFunctorObjEquiv_iff]
  · rintro _ ⟨y, hy, rfl⟩
    have := h y hy
    exact .uliftFunctorObjEquiv

end SSet
