/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.FrobeniusSystem
public import TauCeti.LinearAlgebra.Basis.SemilinearHom

/-!
# Descent of intertwining matrices

A Frobenius-equivariant map of specialized Witt modules has integral matrix
entries if and only if each entry lifts to the μ-localization with integral
de Rham period. The inverse transition on the target and the forward transition
on the source are taken over the shifted localization.
-/

public section

open Module
open Ideal (span)
open scoped BDeRham

namespace TauCeti.Perfectoid

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {p : ℕ} [Fact p.Prime] {C : Type*} [Field C] [CharZero C] [IsAlgClosed C]
  {R : ValuationSubring C} [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  {ε : PreTilt R p} (hker : RingHom.ker (WittVector.fontaineTheta R p) = span {xi p ε})
  (hR : ∀ ⦃x d : R⦄, ¬IsUnit x → d ≠ 0 → ∃ n, d ∣ x ^ n)
  (hζ : IsPrimitiveRoot (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt R p) p).symm ε)) p)
  {k : Type*} [Field k] [CharP k p] [PerfectRing k p] (f : PreTilt R p →+* k)
  (hf : Function.Injective f) (hne : f ε ≠ 1)
  {M N ι κ : Type*} [AddCommGroup M] [Module (WittVector p k) M]
  [AddCommGroup N] [Module (WittVector p k) N] [Finite ι] [Finite κ]
  (b : Basis ι (WittVector p k) M) (d : Basis κ (WittVector p k) N)
  (F : M ≃ₛₗ[(WittVector.frobeniusEquiv p k : WittVector p k →+* WittVector p k)] M)
  (G : N ≃ₛₗ[(WittVector.frobeniusEquiv p k : WittVector p k →+* WittVector p k)] N)

include hR hf in
/-- The de Rham integrality test for the matrix of a Frobenius intertwiner. -/
theorem intertwiner_mem_range_iff
    (hF : ∀ i j, b.repr (F (b i)) j ∈ Set.range (xiTildeWittMap p f hne))
    (hG : ∀ i j, (d.mapₛₗ G).repr (d i) j ∈ Set.range (xiTildeWittMap p f hne))
    (u : M →ₗ[WittVector p k] N) (hu : ∀ x, G (u x) = u (F x)) :
    (∀ i j, d.repr (u (b i)) j ∈ Set.range (WittVector.map f)) ↔
      ∀ i j, ∃ z, muWittMap p f hne z = d.repr (u (b i)) j ∧
        muPeriodMap (ε.untilt_eq_one_of_isPrimitiveRoot hζ) hker 0 z ∈
          Set.range (algebraMap (BDeRhamPlus R p) (BDeRham R p)) := by
  constructor
  · intro h i j
    obtain ⟨a, ha⟩ := h i j
    refine ⟨algebraMap _ (Localization.Away (mu p ε)) a, ?_, ?_⟩
    · rw [← RingHom.comp_apply, muWittMap_comp, ha]
    · rw [muPeriodMap_algebraMap]
      exact Set.mem_range_self _
  intro h i j
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  obtain ⟨A, hA⟩ := b.exists_system_of_intertwines d F G (xiTildeWittMap p f hne) hF hG
  choose z hz hz₀ using h
  have he (l : ι × κ) : WittVector.frobenius (muWittMap p f hne (z l.1 l.2)) =
      ∑ m : ι × κ, xiTildeWittMap p f hne (A l m) * muWittMap p f hne (z m.1 m.2) := by
    simp only [hz]
    exact hA u hu l
  obtain ⟨a, ha⟩ := mem_range_of_frobenius_eq_of_muPeriodMap
    (ε.untilt_eq_one_of_isPrimitiveRoot hζ) hker f hf hne hR hζ A
    (fun l ↦ z l.1 l.2) he (fun l ↦ hz₀ l.1 l.2) (i, j)
  refine ⟨a, ?_⟩
  rw [← muWittMap_comp p f hne, RingHom.comp_apply, ha]
  exact hz i j

end TauCeti.Perfectoid
