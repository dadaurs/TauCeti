/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.DirectedInverseSystem
public import TauCeti.AlgebraicGeometry.AdicSpace.PatchPresentation
import TauCeti.Algebra.Colimit.DirectLimit
import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.DirectLimit

/-!
# The patch topology of the valuation spectrum: functoriality and directed colimits

The patch topology `TauCeti.ValuationSpectrum.patchTopology` on the valuation spectrum `Spv A` is
compact, and basic opens are clopen for it. This file adds that it is Hausdorff, that every
condition `v a ≤ v b` is clopen, and that pulling back along a ring homomorphism is continuous.

These facts give a compactness statement for a directed system of rings `A i` with colimit `L`.
If nonempty patch-closed subsets `K i` of the spaces `Spv (A i)` are respected by the transition
maps, then a single point of `Spv L` restricts into every `K i`: the space `Spv L` is the inverse
limit of the `Spv (A i)` (`TauCeti.ValuationSpectrum.range_pi_comap`), and an inverse limit of
nonempty compact Hausdorff spaces is nonempty.

## Main results

* `TauCeti.ValuationSpectrum.isClopen_patchTopology_setOf_vle`: the condition `v a ≤ v b` is clopen
  for the patch topology.
* `TauCeti.ValuationSpectrum.t2Space_patchTopology`: the patch topology is Hausdorff.
* `TauCeti.ValuationSpectrum.continuous_patchTopology_comap`: pulling back along a ring
  homomorphism is continuous for the patch topologies.
* `TauCeti.ValuationSpectrum.exists_forall_comap_mem_of_isClosed_patchTopology`: patch
  compactness for the valuation spectrum of a directed colimit.

## References

* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, proof of Proposition 4.7, for the patch topology.
-/

public section

namespace TauCeti.ValuationSpectrum

open Topology

section Patch

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The condition `a ≤ b` is clopen for the patch topology. -/
theorem isClopen_patchTopology_setOf_vle (a b : A) :
    IsClopen[patchTopology A] {v : Spv A | v.toValuativeRel.vle a b} := by
  let : TopologicalSpace (Spv A) := patchTopology A
  have h : {v : Spv A | v.toValuativeRel.vle a b} =
      toPatch ⁻¹' {g : A × A → Bool | g (a, b) = true} := by
    ext v
    simp
  rw [h]
  exact ((isClopen_discrete {true}).preimage (continuous_apply (a, b))).preimage
    isClosedEmbedding_toPatch.continuous

/-- The patch topology is Hausdorff. -/
theorem t2Space_patchTopology : @T2Space (Spv A) (patchTopology A) :=
  let : TopologicalSpace (Spv A) := patchTopology A
  isClosedEmbedding_toPatch.isEmbedding.t2Space

/-- Pulling back along a ring homomorphism is continuous for the patch topologies. -/
theorem continuous_patchTopology_comap (φ : A →+* B) :
    Continuous[patchTopology B, patchTopology A] (comap φ) := by
  let : TopologicalSpace (Spv A) := patchTopology A
  let : TopologicalSpace (Spv B) := patchTopology B
  refine isClosedEmbedding_toPatch.isInducing.continuous_iff.mpr (continuous_pi fun p ↦ ?_)
  have h : (fun v : Spv B ↦ (toPatch ∘ comap φ) v p) = fun v ↦ toPatch v (φ p.1, φ p.2) := by
    funext v
    rw [Bool.eq_iff_iff]
    simp
  rw [h]
  exact (continuous_apply (φ p.1, φ p.2)).comp isClosedEmbedding_toPatch.continuous

end Patch

/-! ### The valuation spectrum of a directed colimit -/

section DirectLimit

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] {A : ι → Type*} [∀ i, CommRing (A i)]
  {t : ∀ i j, i ≤ j → A i →+* A j} [DirectedSystem A fun i j h ↦ t i j h]
  {L : Type*} [CommRing L] {φ : ∀ i, A i →+* L}

/-- **Patch compactness for the valuation spectrum of a directed colimit.** Let `L` be the
colimit of a directed system of rings `A i`, and let `K i` be nonempty patch-closed subsets of
the spaces `Spv (A i)` that the transition maps of the valuation spectra respect. Then some
point of `Spv L` restricts into every `K i`. -/
theorem exists_forall_comap_mem_of_isClosed_patchTopology
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a) (hcover : ∀ x : L, ∃ i a, φ i a = x)
    (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b)
    (K : ∀ i, Set (Spv (A i))) (hK : ∀ i, IsClosed[patchTopology (A i)] (K i))
    (hne : ∀ i, (K i).Nonempty)
    (hmap : ∀ i j (h : i ≤ j), ∀ v ∈ K j, comap (t i j h) v ∈ K i) :
    ∃ v : Spv L, ∀ i, comap (φ i) v ∈ K i := by
  classical
  let : ∀ i, TopologicalSpace (Spv (A i)) := fun i ↦ patchTopology (A i)
  have : ∀ i, CompactSpace (Spv (A i)) := fun i ↦ compactSpace_patchTopology
  have : ∀ i, T2Space (Spv (A i)) := fun i ↦ t2Space_patchTopology
  have hcomap (i j) (h : i ≤ j) : Continuous (comap (t i j h)) :=
    continuous_patchTopology_comap _
  have : Nonempty ι := ⟨(hcover 0).choose⟩
  -- the families that are compatible below `j` and lie in `K j` at `j`
  let C : ι → Set (∀ i, Spv (A i)) := fun j ↦
    {w | w j ∈ K j ∧ ∀ i (h : i ≤ j), comap (t i j h) (w j) = w i}
  have hCcl (j) : IsClosed (C j) := by
    have hC : C j = (fun w ↦ w j) ⁻¹' K j ∩
        ⋂ i, ⋂ (h : i ≤ j), {w | comap (t i j h) (w j) = w i} := by
      ext w
      simp [C]
    rw [hC]
    exact ((hK j).preimage (continuous_apply j)).inter (isClosed_iInter fun i ↦
      isClosed_iInter fun h ↦ isClosed_eq ((hcomap i j h).comp (continuous_apply j))
        (continuous_apply i))
  have hCdir : Directed (· ⊇ ·) C := fun j₁ j₂ ↦ by
    obtain ⟨k, h₁, h₂⟩ := exists_ge_ge j₁ j₂
    have aux : ∀ j, j ≤ k → C k ⊆ C j := fun j hjk w hw ↦ by
      have hwj : w j = comap (t j k hjk) (w k) := (hw.2 j hjk).symm
      refine ⟨hwj ▸ hmap j k hjk _ hw.1, fun i h ↦ ?_⟩
      rw [hwj, comap_comap, TauCeti.DirectedSystem.ringHom_comp, hw.2]
    exact ⟨k, aux j₁ h₁, aux j₂ h₂⟩
  have hCne (j) : (C j).Nonempty := by
    obtain ⟨v, hv⟩ := hne j
    have hself : comap (t j j le_rfl) v = v := by
      rw [TauCeti.DirectedSystem.ringHom_self t, comap_id, id]
    refine ⟨fun i ↦ if h : i ≤ j then comap (t i j h) v else (hne i).some, ?_, fun i h ↦ ?_⟩
    · simp only [dite_eq_left le_rfl, hself]
      exact hv
    · simp only [dite_eq_left le_rfl, dite_eq_left h, hself]
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hCdir
    hCne (fun j ↦ (hCcl j).isCompact) hCcl
  rw [Set.mem_iInter] at hw
  have hwr : w ∈ Set.range fun (v : Spv L) i ↦ comap (φ i) v := by
    rw [range_pi_comap hφt hcover hker]
    exact fun i j h ↦ (hw j).2 i h
  obtain ⟨v, rfl⟩ := hwr
  exact ⟨v, fun i ↦ (hw i).1⟩

end DirectLimit

end TauCeti.ValuationSpectrum
