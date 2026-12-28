/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactConverse.Adjunction

/-!
# Accessibility from varying compactness ranks

A small generating family has a common bound on its compactness ranks.
Consequently the right adjoint is accessible precisely when the left adjoint
carries each generator to an object compact at some cardinal. In particular,
compactness preservation at one cardinal above the rank of accessibility
propagates to every larger cardinal where the required colimits exist.
-/

public section

open CategoryTheory SSet Simplicial

universe w u v

namespace SSet

/-- Compactness at individual cardinals gives a common regular bound above
any prescribed cardinal, for any small family of objects. -/
theorem IsCardinalCompact.exists_common_cardinal {ι : Type*} [Small.{w} ι]
    {C : ι → SSet.{u}} (x : ∀ i, C i _⦋0⦌)
    (h : ∀ i, ∃ μ : Cardinal.{w}, IsCardinalCompact (x i) μ) (ρ : Cardinal.{w}) :
    ∃ μ : Cardinal.{w}, ρ < μ ∧ μ.IsRegular ∧ ∀ i, IsCardinalCompact (x i) μ := by
  choose k hk using h
  obtain ⟨ν, hν⟩ := Cardinal.bddAbove_of_small (s := Set.range k)
  let σ := ρ ⊔ ν ⊔ Cardinal.aleph0
  refine ⟨Order.succ σ, Order.lt_succ_of_le (le_sup_left.trans le_sup_left),
    Cardinal.isRegular_succ le_sup_right, fun i ↦ ?_⟩
  have := hk i
  exact IsCardinalCompact.of_le (x i) ((hν (Set.mem_range_self i)).trans
    ((le_sup_right.trans le_sup_left).trans (Order.le_succ σ)))

end SSet

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
  {κ ρ μ ν : Cardinal.{w}}

include adj

/-- If the generators and their images have individual compactness bounds,
the right adjoint is accessible. The rank of generation need not be any
of the compactness bounds. -/
theorem isAccessibleFunctor_right_of_generators {S : Set (C.obj _⦋0⦌)}
    [Small.{w} S] {κ₀ : Cardinal.{v}} (hS : GeneratesUnderCardinalFilteredColimits S κ₀)
    (ρ : Cardinal.{w}) [SSet.HasCardinalFilteredColimits C.obj ρ]
    (hc : ∀ x ∈ S, ∃ σ : Cardinal.{w}, IsCardinalCompact x σ)
    (hF : ∀ x ∈ S, ∃ σ : Cardinal.{w}, IsCardinalCompact (F.hom.app _ x) σ) :
    SSet.IsAccessibleFunctor.{w} G.hom := by
  obtain ⟨μ, hμ, -, h₁⟩ := IsCardinalCompact.exists_common_cardinal
    (C := fun _ : S ↦ C.obj) (fun x ↦ x.val) (fun x ↦ hc x x.property) ρ
  obtain ⟨ν, hν, hreg, h₂⟩ := IsCardinalCompact.exists_common_cardinal
    (C := fun _ : S ↦ D.obj) (fun x ↦ F.hom.app _ x) (fun x ↦ hF x x.property) μ
  have := SSet.HasCardinalFilteredColimits.of_le C.obj (hμ.trans hν).le
  refine ⟨ν, hreg, adj.rightAdjoint_preservesCardinalFilteredColimits_of_generators hS ν
    (fun x hx ↦ ?_) (fun x hx ↦ h₂ ⟨x, hx⟩)⟩
  have : IsCardinalCompact x μ := h₁ ⟨x, hx⟩
  exact IsCardinalCompact.of_le x hν.le

/-- An accessible right adjoint takes the compactness problem for a given
left adjoint value to a common upper bound with the source object's rank. -/
theorem exists_isCardinalCompact_obj_of_hasCardinalFilteredColimits
    [SSet.IsAccessibleFunctor.{w} G.hom]
    (ρ : Cardinal.{w}) [SSet.HasCardinalFilteredColimits D.obj ρ] (x : C.obj _⦋0⦌)
    (κ : Cardinal.{w}) [IsCardinalCompact x κ] :
    ∃ ν : Cardinal.{w}, κ < ν ∧ ν.IsRegular ∧ IsCardinalCompact (F.hom.app _ x) ν := by
  obtain ⟨ν, h, hr, _⟩ := SSet.IsAccessibleFunctor.exists_isRegular_gt G.hom (κ ⊔ ρ)
  have hκ := lt_of_le_of_lt le_sup_left h
  have := IsCardinalCompact.of_le x hκ.le
  have := SSet.HasCardinalFilteredColimits.of_le D.obj (le_sup_right.trans h.le)
  exact ⟨ν, hκ, hr, adj.isCardinalCompact_obj x ν⟩

variable (κ) [SSet.IsCardinalAccessible C.obj κ]

/-- It suffices to have preservation of compact objects at any cardinal
above the accessibility rank. No accessibility hypothesis at the larger
cardinal is necessary. -/
theorem rightAdjoint_preservesCardinalFilteredColimits_of_le (h : κ ≤ μ)
    (hF : QCat.PreservesCompactObjects F μ) :
    SSet.PreservesCardinalFilteredColimits G.hom μ := by
  have := SSet.IsCardinalAccessible.hasCardinalFilteredColimits (C := C.obj) (κ := κ)
  have := SSet.HasCardinalFilteredColimits.of_le C.obj h
  obtain ⟨S, _, hc, hS⟩ := SSet.IsCardinalAccessible.exists_generators (C := C.obj) (κ := κ)
  have hμ (x) (hx : x ∈ S) : IsCardinalCompact x μ := by
    have := hc x hx
    exact IsCardinalCompact.of_le x h
  exact adj.rightAdjoint_preservesCardinalFilteredColimits_of_generators hS μ hμ
    fun x hx ↦ (QCat.preservesCompactObjects_iff _ _).1 hF x (hμ x hx)

/-- For a left adjoint defined on a κ-accessible category, preservation
of compact objects is monotone above κ. -/
theorem preservesCompactObjects_of_le [SSet.HasCardinalFilteredColimits D.obj ν]
    (h : κ ≤ μ) (hF : QCat.PreservesCompactObjects F μ) (h' : μ ≤ ν) :
    QCat.PreservesCompactObjects F ν := by
  have := adj.rightAdjoint_preservesCardinalFilteredColimits_of_le κ h hF
  have := SSet.PreservesCardinalFilteredColimits.of_le G.hom h'
  exact (QCat.preservesCompactObjects_iff _ _).2 fun x _ ↦ adj.isCardinalCompact_obj x ν

/-- A right adjoint into a κ-accessible category is accessible if and only
if its left adjoint takes each κ-compact object to an object compact at
some cardinal, which can depend on the object. -/
theorem isAccessibleFunctor_right_iff (ρ : Cardinal.{w})
    [SSet.HasCardinalFilteredColimits D.obj ρ] :
    SSet.IsAccessibleFunctor.{w} G.hom ↔
      ∀ x : C.obj _⦋0⦌, IsCardinalCompact x κ →
        ∃ μ : Cardinal.{w}, IsCardinalCompact (F.hom.app _ x) μ := by
  constructor
  · intro _ x _
    obtain ⟨μ, -, -, hμ⟩ := adj.exists_isCardinalCompact_obj_of_hasCardinalFilteredColimits ρ x κ
    exact ⟨μ, hμ⟩
  · intro h
    have := SSet.IsCardinalAccessible.hasCardinalFilteredColimits (C := C.obj) (κ := κ)
    obtain ⟨S, _, hc, hS⟩ := SSet.IsCardinalAccessible.exists_generators (C := C.obj) (κ := κ)
    exact adj.isAccessibleFunctor_right_of_generators hS κ
      (fun x hx ↦ ⟨κ, hc x hx⟩) fun x hx ↦ h x (hc x hx)

end CategoryTheory.Bicategory.Adjunction
