/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.AccessibleFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.NaturalEquivalence

/-!
# Naturally equivalent functors preserve the same limits and colimits

The comparison on cone spaces is natural in the diagram and in its restriction to
a subdiagram. This applies to the extension of a diagram by a cone point and gives
invariance of preservation, including preservation of filtered colimits.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet

variable {K L C D : SSet.{u}} [D.Quasicategory]

namespace slice

private lemma isIso_restrictionClass_iff {p q : K ⟶ D} (H : Homotopy p q)
    (h : ∀ k, (H.component k).IsEquivalence) (i : L ⟶ K) {r s : L ⟶ D}
    (hr : i ≫ p = r) (hs : i ≫ q = s) (x : D _⦋0⦌) :
    IsIso (restrictionClass i hr x) ↔ IsIso (restrictionClass i hs x) := by
  subst r s
  have := H.isIso_diagramTransportClass h x
  have := (H.precomp i).isIso_diagramTransportClass
    (fun k ↦ by rw [Homotopy.component_precomp]; exact h _) x
  rw [← isIso_comp_right_iff _ ((H.precomp i).diagramTransportClass x),
    H.restrictionClass_comp_diagramTransportClass_precomp, isIso_comp_left_iff]

/-- A pointwise equivalence between extended diagrams preserves the limiting
property of the cones, allowing the apex and base to vary simultaneously. -/
theorem isLimit_iff_of_pointwiseEquivalence {p q : K ⟶ D}
    (c : (slice p) _⦋0⦌) (d : (slice q) _⦋0⦌)
    (H : Homotopy (objEquiv c).val (objEquiv d).val)
    (h : ∀ k, (H.component k).IsEquivalence) :
    IsLimit p c ↔ IsLimit q d := by
  rw [isLimit_iff_forall_isIso_restrictionClass, isLimit_iff_forall_isIso_restrictionClass]
  exact forall_congr' fun x ↦ isIso_restrictionClass_iff H h _ _ _ x

/-- Naturally equivalent maps preserve the same limit cones. -/
theorem isLimit_map_iff_of_pointwiseEquivalence {f g : C ⟶ D} (H : Homotopy f g)
    (h : ∀ k, (H.component k).IsEquivalence) {p : K ⟶ C}
    {q r : K ⟶ D} (hq : 𝟙 K ≫ p ≫ f = q) (hr : 𝟙 K ≫ p ≫ g = r)
    (c : (slice p) _⦋0⦌) :
    IsLimit q ((map (𝟙 K) f hq).app _ c) ↔ IsLimit r ((map (𝟙 K) g hr).app _ c) := by
  rw [isLimit_iff_forall_isIso_restrictionClass, isLimit_iff_forall_isIso_restrictionClass]
  apply forall_congr'
  intro x
  have aux (s t : join Δ[0] K ⟶ D) (hs : s = (objEquiv c).val ≫ f)
      (ht : t = (objEquiv c).val ≫ g) (a : join.inr _ _ ≫ s = q)
      (b : join.inr _ _ ≫ t = r) :
      IsIso (restrictionClass _ a x) ↔ IsIso (restrictionClass _ b x) := by
    subst s t
    exact isIso_restrictionClass_iff (H.precomp _) (fun k ↦ by
      rw [Homotopy.component_precomp]; exact h _) _ a b x
  apply aux
  · rw [objEquiv_map_app_coe, join.map_id, Category.id_comp]
  · rw [objEquiv_map_app_coe, join.map_id, Category.id_comp]

end slice

section

variable {f g : C ⟶ D} (H : Homotopy f g) (h : ∀ k, (H.component k).IsEquivalence)

include H h in
/-- Naturally equivalent maps preserve the same colimit cocones. -/
theorem coslice.isColimit_map_iff_of_pointwiseEquivalence {p : K ⟶ C}
    {q r : K ⟶ D} (hq : 𝟙 K ≫ p ≫ f = q) (hr : 𝟙 K ≫ p ≫ g = r)
    (c : (coslice p) _⦋0⦌) :
    IsColimit q ((map (𝟙 K) f hq).app _ c) ↔ IsColimit r ((map (𝟙 K) g hr).app _ c) := by
  rw [isColimit_map_iff_isLimit_op _ _ hq (opFunctor.map_id K) rfl,
    isColimit_map_iff_isLimit_op _ _ hr (opFunctor.map_id K) rfl]
  refine (slice.isLimit_map_iff_of_pointwiseEquivalence H.op ?_ _ _ _).symm
  intro k
  rw [Homotopy.component_op]
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).2
    ((Edge.isEquivalence_opEquiv_iff _).2 (h (C.opObjEquiv k)))
  exact (Edge.op_edge _).trans (Edge.opEquiv_edge _).symm

include H h

/-- Preserving filtered colimits at a fixed cardinal is invariant under natural
equivalence. -/
theorem preservesCardinalFilteredColimits_iff_of_pointwiseEquivalence (κ : Cardinal.{w}) :
    PreservesCardinalFilteredColimits f κ ↔ PreservesCardinalFilteredColimits g κ := by
  constructor
  · exact fun hf ↦ ⟨fun K _ _ p q hq c hc ↦
      (coslice.isColimit_map_iff_of_pointwiseEquivalence H h (Category.id_comp _) hq c).1
        (hf.isColimit_map _ hc)⟩
  · exact fun hg ↦ ⟨fun K _ _ p q hq c hc ↦
      (coslice.isColimit_map_iff_of_pointwiseEquivalence H h hq (Category.id_comp _) c).2
        (hg.isColimit_map _ hc)⟩

/-- Accessibility of functors is invariant under natural equivalence. -/
theorem isAccessibleFunctor_iff_of_pointwiseEquivalence :
    IsAccessibleFunctor.{w} f ↔ IsAccessibleFunctor.{w} g := by
  constructor
  · intro hf
    obtain ⟨κ, hκ, he⟩ := hf.exists_cardinal
    exact ⟨κ, hκ, (preservesCardinalFilteredColimits_iff_of_pointwiseEquivalence H h κ).1 he⟩
  · intro hg
    obtain ⟨κ, hκ, he⟩ := hg.exists_cardinal
    exact ⟨κ, hκ, (preservesCardinalFilteredColimits_iff_of_pointwiseEquivalence H h κ).2 he⟩

end

section

variable {C D : SSet.{max w u}} [D.Quasicategory] {f g : C ⟶ D} (H : Homotopy f g)
  (h : ∀ k, (H.component k).IsEquivalence)

include H h

/-- Preserving small limits is invariant under natural equivalence. -/
theorem preservesLimitsOfSize_iff_of_pointwiseEquivalence :
    PreservesLimitsOfSize.{w, u} f ↔ PreservesLimitsOfSize.{w, u} g := by
  constructor
  · exact fun hf ↦ ⟨fun K p q hq c hc ↦
      (slice.isLimit_map_iff_of_pointwiseEquivalence H h (Category.id_comp _) hq c).1
        (hf.isLimit_map _ hc)⟩
  · exact fun hg ↦ ⟨fun K p q hq c hc ↦
      (slice.isLimit_map_iff_of_pointwiseEquivalence H h hq (Category.id_comp _) c).2
        (hg.isLimit_map _ hc)⟩

/-- Preserving small colimits is invariant under natural equivalence. -/
theorem preservesColimitsOfSize_iff_of_pointwiseEquivalence :
    PreservesColimitsOfSize.{w, u} f ↔ PreservesColimitsOfSize.{w, u} g := by
  constructor
  · exact fun hf ↦ ⟨fun K p q hq c hc ↦
      (coslice.isColimit_map_iff_of_pointwiseEquivalence H h (Category.id_comp _) hq c).1
        (hf.isColimit_map _ hc)⟩
  · exact fun hg ↦ ⟨fun K p q hq c hc ↦
      (coslice.isColimit_map_iff_of_pointwiseEquivalence H h hq (Category.id_comp _) c).2
        (hg.isColimit_map _ hc)⟩

end

end SSet
