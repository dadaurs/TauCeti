/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.EtaleBasis
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.InvertedBasis

/-!
# The μ-inverted comparison for finite free Breuil–Kisin–Fargues modules

The images of a finite free BKF module and its integral étale realization span
the same module over the localization at μ inside the common integral Witt
specialization. The hypotheses on the coefficient map say that it identifies
the source with the valuation ring of the target field.
-/

public section

noncomputable section

open Module ModuleCat

universe u

namespace TauCeti.Perfectoid

open BKFModule TauCeti.WittVector

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

private theorem span_image_basis {R D B X Y ι : Type*} [CommRing R] [CommRing D] [CommRing B]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module B Y] [Finite ι]
    (r : D →+* B) {c : R →+* B} (hc : ∀ z, c z ∈ Set.range r)
    (l : X →ₛₗ[c] Y) (b : Basis ι R X) (d : Basis ι B Y) (hd : ∀ i, d i = l (b i)) :
    letI := Module.compHom Y r
    Submodule.span D (Set.range l) = Submodule.span D (Set.range d) := by
  let := Module.compHom Y r
  let := Fintype.ofFinite ι
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    obtain ⟨a, ha⟩ := hc (b.repr x i)
    rw [map_smulₛₗ, ← ha, ← hd]
    exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨b i, (hd i).symm⟩

variable {p : ℕ} [Fact p.Prime] {S k : Type u} [CommRing S] [CharP S p] [PerfectRing S p]
  [Field k] [CharP k p] [IsAlgClosed k] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  (f : S →+* k) (hf : Function.Injective f) (v : Valuation k Γ)
  (hv : ∀ z, z ∈ Set.range f ↔ v z ≤ 1) {ε : S} (hε : f ε ≠ 1)
  (M : TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
    (p : WittVector p S)) [Module.Free (WittVector p S) M.carrier]

include hf hv in
/-- The original and étale lattices coincide after inverting μ. -/
theorem span_muWittMap_eq_span_etaleRealization :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let c := j.comp (algebraMap (WittVector p S) (Localization.Away (xiTilde p ε)))
    letI := Module.compHom ((ModuleCat.extendScalars c).obj M.carrier) (muWittMap p f hε)
    Submodule.span (Localization.Away (mu p ε)) (Set.range (ExtendScalars.oneTmul c M.carrier)) =
      Submodule.span (Localization.Away (mu p ε)) (Set.range (etaleRealizationι j hj M)) := by
  intro j hj c
  let W := WittVector p k
  let N := (ModuleCat.extendScalars c).obj M.carrier
  let := Module.compHom N (muWittMap p f hε)
  let b := Module.Free.chooseBasis (WittVector p S) M.carrier
  let t := Module.Free.chooseBasis ℤ_[p] ((etaleRealization j hj).obj M)
  let d := ExtendScalars.basis c b
  let t' := etaleRealizationBasis M j hj t
  let F : N ≃ₛₗ[(WittVector.frobeniusEquiv p k : W →+* W)] N :=
    FrobeniusModuleCat.frobeniusEquiv (σ := WittVector.frobeniusEquiv p k) ((etaleModule j hj).obj M)
  have hc (z) : c z ∈ Set.range (muWittMap p f hε) :=
    ⟨algebraMap _ (Localization.Away (mu p ε)) z,
      (RingHom.congr_fun (muWittMap_comp p f hε) z).trans
        (RingHom.congr_fun (xiTildeWittMap_comp p f hε) z).symm⟩
  have hp (z) : padicConstants p k z ∈ Set.range (muWittMap p f hε) :=
    ⟨algebraMap _ (Localization.Away (mu p ε)) (padicConstants p S z),
      (RingHom.congr_fun (muWittMap_comp p f hε) _).trans (map_padicConstants f z)⟩
  have ht (i) : F (t' i) = t' i :=
    (FrobeniusModuleCat.frobeniusEquiv_apply (σ := WittVector.frobeniusEquiv p k)
      ((etaleModule j hj).obj M) (t' i)).trans (frobenius_etaleRealizationBasis M j hj t i)
  obtain ⟨ha, hb⟩ := etaleModule_basis_transition (ψ := WittVector.frobeniusEquiv p k) j hj M b
  exact (span_image_basis _ hc (ExtendScalars.oneTmul c M.carrier) b d
    (ExtendScalars.basis_apply c b)).trans
      ((span_muWittMap_eq_span_fixed_basis f hf v hv hε F d ha hb t' ht).trans
        (span_image_basis _ hp (etaleRealizationι j hj M) t t'
          (etaleRealizationBasis_apply M j hj t)).symm)

end TauCeti.Perfectoid
