/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Representatives
import TauCeti.AlgebraicTopology.Quasicategory.SmallClosure

/-!
# Closure of a small set of objects under small colimits and equivalences

Let `C` be a locally small quasicategory with `μ`-small colimits, for a regular cardinal `μ`. The
objects obtained from a small set of objects by `μ`-small colimits and equivalences are, up to
equivalence, the members of a small set.

## Main results

* `SSet.exists_property_closed_under_cardinalSmallColimits`.

## References

* J. Lurie, *Higher Topos Theory*, §5.3.5 and §5.4.2.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe w u

namespace SSet

open HomotopyCategory

/-- **Closure under small colimits and equivalences.** Every small set `S` of vertices of a locally
small quasicategory with `μ`-small colimits generates a property `P` of vertices which is closed
under `μ`-small colimits and under equivalences, is contained in every property with these closure
properties which holds on `S`, and has a small set `T` of representatives. -/
theorem exists_property_closed_under_cardinalSmallColimits {C : SSet.{max w u}} [C.Quasicategory]
    [IsLocallySmall.{w} C] {μ : Cardinal.{w}} [C.HasCardinalSmallColimits μ] (hμ : μ.IsRegular)
    (S : Set (C _⦋0⦌)) [Small.{w} S] :
    ∃ (P : C _⦋0⦌ → Prop) (T : Set (C _⦋0⦌)), Small.{w} T ∧ (∀ x ∈ S, P x) ∧ (∀ x ∈ T, P x) ∧
      (∀ x, P x → ∃ y ∈ T, Nonempty (mk x ≅ mk y)) ∧
      (∀ x y, Nonempty (mk x ≅ mk y) → P y → P x) ∧
      (∀ ⦃K : SSet.{max w u}⦄, HasCardinalLT K.N μ → ∀ φ : join K Δ[0] ⟶ C, IsColimitCocone φ →
        (∀ k : K _⦋0⦌, P ((join.inl K Δ[0] ≫ φ).app _ k)) →
          P (yonedaEquiv (join.inr K Δ[0] ≫ φ))) ∧
      ∀ Q : C _⦋0⦌ → Prop, (∀ x ∈ S, Q x) → (∀ x y, Nonempty (mk x ≅ mk y) → Q y → Q x) →
        (∀ ⦃K : SSet.{max w u}⦄, HasCardinalLT K.N μ → ∀ (p : K ⟶ C) (c : (coslice p) _⦋0⦌),
          (∀ k, Q (p.app _ k)) → coslice.IsColimit p c → Q ((coslice.π p).app _ c)) →
        ∀ x, P x → Q x := by
  classical
  obtain ⟨T, hT, hST, hT', hTmin⟩ :=
    exists_small_closed_under_cardinalSmallColimits.{w, u} hμ S
  refine ⟨fun x ↦ ∃ y ∈ T, Nonempty (mk x ≅ mk y), T, hT, fun x hx ↦ ⟨x, hST hx, ⟨.refl _⟩⟩,
    fun x hx ↦ ⟨x, hx, ⟨.refl _⟩⟩, fun _ ↦ id,
    fun x y ⟨i⟩ ⟨z, hz, ⟨j⟩⟩ ↦ ⟨z, hz, ⟨i ≪≫ j⟩⟩, fun K hK φ hφ h ↦ ?_,
    fun Q hSQ hQ hQ' x ⟨y, hy, i⟩ ↦ hQ _ _ i
      (hTmin {x | Q x} hSQ (fun Y hY p c hp hc ↦ hQ' hY p c hp hc) hy)⟩
  -- Replace the cocone by an equivalent one with vertices in `T`.
  let R (x y : C _⦋0⦌) : Prop := (∃ e : Edge x y, e.IsEquivalence) ∧
    ((∃ z ∈ T, Nonempty (mk x ≅ mk z)) → y ∈ T)
  have hR (x : C _⦋0⦌) : ∃ y, R x y := by
    by_cases hx : ∃ z ∈ T, Nonempty (mk x ≅ mk z)
    · obtain ⟨z, hz, i⟩ := hx
      exact ⟨z, nonempty_iso_mk_iff.1 i, fun _ ↦ hz⟩
    · exact ⟨x, nonempty_iso_mk_iff.1 ⟨.refl _⟩, fun h ↦ (hx h).elim⟩
  choose v hv using fun x ↦ hR (φ.app _ x)
  obtain ⟨ψ, hψ, a, ha⟩ := exists_isEquivalence_of_vertices φ v fun x ↦ (hv x).1
  have hψ' : IsColimitCocone ψ := (isColimitCocone_iff_of_isEquivalence ha).1 hφ
  obtain ⟨c, hc, hcT⟩ := hT' hK (join.inl _ _ ≫ ψ) fun k ↦ by
    have := (hv ((join.inl K Δ[0]).app _ k)).2 (h k)
    rwa [← hψ] at this
  rw [coslice.π_app] at hcT
  obtain ⟨i⟩ := hψ'.nonempty_iso ((isColimitCocone_iff c).2 hc) (coslice.objEquiv c).property.symm
  obtain ⟨j⟩ := nonempty_iso_mk_iff.2 (hv ((join.inr K Δ[0]).app _ (yonedaEquiv (𝟙 _)))).1
  rw [← hψ] at j
  have h₁ (θ : join K Δ[0] ⟶ C) : θ.app _ ((join.inr K Δ[0]).app _ (yonedaEquiv (𝟙 _))) =
      yonedaEquiv (join.inr K Δ[0] ≫ θ) := by
    rw [← NatTrans.comp_app_apply, ← yonedaEquiv_comp, Category.id_comp]
  rw [h₁, h₁] at j
  exact ⟨_, hcT, ⟨j ≪≫ i⟩⟩

end SSet
