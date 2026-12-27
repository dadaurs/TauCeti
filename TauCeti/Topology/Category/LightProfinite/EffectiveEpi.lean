/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Coherent.CoherentTopology
public import Mathlib.Topology.Category.LightProfinite.EffectiveEpi

import Mathlib.CategoryTheory.EffectiveEpi.Extensive

/-!
# Covering sieves of light profinite sets

A finite jointly surjective family of maps of light profinite sets generates a covering sieve of
the coherent topology (`LightProfinite.ofArrows_mem_coherentTopology`): the family is effective
epimorphic, because its induced map out of the coproduct is surjective. Conversely, a finite
effective epimorphic family is jointly surjective
(`LightProfinite.exists_apply_eq_of_effectiveEpiFamily`).
-/

public section

universe u

open CategoryTheory Limits

/-- A finite jointly surjective family of maps of light profinite sets generates a covering sieve
of the coherent topology. -/
lemma LightProfinite.ofArrows_mem_coherentTopology {α : Type} [Finite α] {S : LightProfinite.{u}}
    {T : α → LightProfinite.{u}} (π : (a : α) → T a ⟶ S) (hπ : ∀ s, ∃ a t, π a t = s) :
    Sieve.ofArrows T π ∈ coherentTopology LightProfinite S := by
  have hfam : EffectiveEpiFamily T π := by
    rw [← effectiveEpi_desc_iff_effectiveEpiFamily, LightProfinite.effectiveEpi_iff_surjective]
    intro s
    obtain ⟨a, t, rfl⟩ := hπ s
    exact ⟨Sigma.ι T a t, by rw [← ConcreteCategory.comp_apply, Sigma.ι_comp_desc]⟩
  exact coherentTopology.mem_sieves_of_hasEffectiveEpiFamily _
    ⟨α, inferInstance, T, π, hfam, fun a ↦ Sieve.ofArrows_mk _ _ a⟩

/-- A finite effective epimorphic family of maps of light profinite sets is jointly surjective. -/
lemma LightProfinite.exists_apply_eq_of_effectiveEpiFamily {α : Type} [Finite α]
    {S : LightProfinite.{u}} {T : α → LightProfinite.{u}} (π : (a : α) → T a ⟶ S)
    [EffectiveEpiFamily T π] (s : S) : ∃ a t, π a t = s := by
  have : Epi (CompHausLike.finiteCoproduct.desc T π) := ⟨fun f g h ↦
    EffectiveEpiFamily.hom_ext T π _ _ fun a ↦ congrArg (CompHausLike.finiteCoproduct.ι T a ≫ ·) h⟩
  obtain ⟨p, hp⟩ := (LightProfinite.epi_iff_surjective _).1 this s
  exact ⟨p.1, p.2, hp⟩
