/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.IdempotentCompletion
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge

/-!
# The relative Ind construction inside a quasicategory

Given a family of vertices in an ambient quasicategory, take the full
subcategory of small κ-filtered colimits of the family. For compact generators,
the intersection with the ambient compact objects is controlled by retracts.
No closure of this subcategory under further colimits is assumed.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet

open HomotopyCategory

variable {C D : SSet.{u}} {κ : Cardinal.{w}} {S T : Set (C _⦋0⦌)}

/-- A vertex presented by a small κ-filtered diagram in the specified family. -/
@[expose]
def IsIndObject (S : Set (C _⦋0⦌)) (κ : Cardinal.{w}) (x : C _⦋0⦌) : Prop :=
  ∃ K : SSet.{u}, Small.{w} (Σ n : ℕ, K _⦋n⦌) ∧ K.IsCardinalFiltered κ ∧
    ∃ p : K ⟶ C, (∀ k : K _⦋0⦌, p.app _ k ∈ S) ∧
      ∃ c : (coslice p) _⦋0⦌, coslice.IsColimit p c ∧
        Nonempty (mk x ≅ mk ((coslice.π p).app _ c))

/-- The full relative Ind subcategory in the given ambient category. -/
@[expose]
def indHull (S : Set (C _⦋0⦌)) (κ : Cardinal.{w}) : C.Subcomplex :=
  C.fullEnhancedSubcategory (IsIndObject S κ)

@[simp]
theorem mem_indHull_iff (x : C _⦋0⦌) :
    x ∈ (indHull S κ).obj (.op ⦋0⦌) ↔ IsIndObject S κ x :=
  mem_fullEnhancedSubcategory_obj_zero_iff _ _

theorem indHull_eq_top_iff :
    indHull S κ = ⊤ ↔ GeneratesUnderCardinalFilteredColimits S κ := by
  rw [indHull, ← top_le_iff, le_fullEnhancedSubcategory_iff,
    generatesUnderCardinalFilteredColimits_iff]
  exact ⟨fun h x ↦ h x trivial, fun h x _ ↦ h x⟩

theorem IsIndObject.mono {x : C _⦋0⦌} (hx : IsIndObject S κ x) (h : S ⊆ T) :
    IsIndObject T κ x := by
  obtain ⟨K, hK, hf, p, hp, d, hd, e⟩ := hx
  exact ⟨K, hK, hf, p, fun k ↦ h (hp k), d, hd, e⟩

theorem indHull_mono (h : S ⊆ T) : indHull S κ ≤ indHull T κ :=
  fullEnhancedSubcategory_mono fun _ hx ↦ IsIndObject.mono hx h

theorem IsIndObject.of_iso {x y : C _⦋0⦌} (hx : IsIndObject S κ x) (e : mk x ≅ mk y) :
    IsIndObject S κ y := by
  obtain ⟨K, hK, hf, p, hp, d, hd, ⟨i⟩⟩ := hx
  exact ⟨K, hK, hf, p, hp, d, hd, ⟨e.symm ≪≫ i⟩⟩

/-- A functor preserving these colimits carries a relative Ind category into
the relative Ind category of any family containing the images. -/
theorem IsIndObject.map {x : C _⦋0⦌} (hx : IsIndObject S κ x)
    (F : C ⟶ D) [PreservesCardinalFilteredColimits F κ]
    {U : Set (D _⦋0⦌)} (hF : ∀ y ∈ S, F.app _ y ∈ U) :
    IsIndObject U κ (F.app _ x) := by
  obtain ⟨K, hK, hf, p, hp, d, hd, ⟨i⟩⟩ := hx
  refine ⟨K, hK, hf, p ≫ F, fun k ↦ hF _ (hp k), _,
    PreservesCardinalFilteredColimits.isColimit_map (f := F) κ (Category.id_comp _) hd, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, coslice.map_π]
  exact ⟨(mapHomotopyCategory F).mapIso i⟩

variable [C.Quasicategory]

instance : Quasicategory (indHull S κ : SSet) :=
  inferInstanceAs (Quasicategory (C.fullEnhancedSubcategory _ : SSet))

omit [C.Quasicategory] in
theorem isClosedUnderEquivalences_isIndObject :
    IsClosedUnderEquivalences (IsIndObject S κ) :=
  isClosedUnderEquivalences_iff.mpr fun _ _ e he hx ↦ by
    have := he.isIso_homotopyCategoryHomMk
    exact hx.of_iso (asIso (homMk e))

/-- The embedding of the chosen generators uses the one-term diagram. -/
theorem IsIndObject.of_mem {x : C _⦋0⦌} (hx : x ∈ S) : IsIndObject S κ x := by
  have (n : ℕ) : Small.{w} ((Δ[0] : SSet.{u}) _⦋n⦌) :=
    small_of_injective stdSimplex.objEquiv.injective
  obtain ⟨c, hc⟩ := coslice.exists_isColimit_const x
  refine ⟨Δ[0], inferInstance, inferInstance, const x, fun _ ↦ by simpa using hx, c, hc, ?_⟩
  let k := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  have := ((coslice.isColimit_iff_isEquivalence_edge c k).1 hc).isIso_homotopyCategoryHomMk
  simpa using (show Nonempty (mk ((const x : Δ[0] ⟶ C).app _ k) ≅
    mk ((coslice.π _).app _ c)) from ⟨asIso (homMk (coslice.edge c k))⟩)

/-- The ambient compact objects in the relative Ind category are precisely
the retracts of the generators that belong to it. -/
theorem IsIndObject.isCardinalCompact_iff {x : C _⦋0⦌} (hx : IsIndObject S κ x)
    (hc : ∀ y ∈ S, IsCardinalCompact y κ) :
    IsCardinalCompact x κ ↔ retractClosure (· ∈ S) x := by
  rw [retractClosure_iff]
  constructor
  · intro h
    obtain ⟨K, _, _, p, hp, c, hd, ⟨i⟩⟩ := hx
    have : IsCardinalCompact ((coslice.π p).app _ c) κ :=
      IsCardinalCompact.of_retract (Retract.ofIso i.symm)
    obtain ⟨k, ⟨r⟩⟩ := IsCardinalCompact.exists_retract κ hd
    exact ⟨_, hp k, ⟨(Retract.ofIso i).trans r⟩⟩
  · rintro ⟨y, hy, ⟨r⟩⟩
    have := hc y hy
    exact IsCardinalCompact.of_retract r

end SSet
