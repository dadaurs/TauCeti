/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.ProcyclicAdic

/-!
# Continuous crossed homomorphisms of the p-adic integers

For a complete adic representation the value at one prescribes a unique
continuous crossed homomorphism, obtained by summation of the orbit.
-/

public noncomputable section

namespace TopRep

open CategoryTheory HomologicalComplex

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [TopologicalSpace k]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : TopRep k G} [T2Space X.V] {I : Ideal k} [IsAdicComplete I X.V]
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2)
  (hM : (inferInstance : TopologicalSpace X.V) = I.adicModuleTopology X.V)
  (hI : I.FG) (hp : (p : k) ∈ I)
  (e : ℤ_[p] ≃ₜ G) (he : ∀ x y, e (x + y) = e x * e y)

local notation "K" => continuousInhomogeneousCochains X hX

omit [IsTopologicalGroup G] in
include hX hM hI hp he in
theorem exists_padic_crossed (v : X.V) :
    ∃ b : C(G, X.V), b (e 1) = v ∧ ∀ x y, b (x * y) = b x + X.ρ x (b y) := by
  let f (t : ℤ_[p]) := X.ρ (e t) v
  have hf : Continuous f := hX.comp (e.continuous.prodMk continuous_const)
  obtain ⟨F, hF, hs⟩ := PadicInt.exists_continuous_sum_adic hM hI hp _ hf
  have h0 : F 0 = 0 := by simpa using hs 0
  have he0 : e 0 = 1 := mul_left_cancel (show e 0 * e 0 = e 0 * 1 by rw [← he, add_zero, mul_one])
  have h1 : F 1 = v := by simpa [f, he0] using hs 1
  have hadd (x y : ℤ_[p]) : F (x + y) = F x + X.ρ (e x) (F y) := by
    refine congrFun (PadicInt.denseRange_natCast.equalizer
      (hF.comp (continuous_const.add continuous_id))
      (continuous_const.add ((X.ρ (e x)).continuous.comp hF)) ?_) y
    funext n
    change F (x + (n : ℤ_[p])) = F x + X.ρ (e x) (F n)
    induction n with
    | zero => rw [Nat.cast_zero, add_zero, h0, map_zero, add_zero]
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, PadicInt.continuous_sum_succ hf hF hs,
        PadicInt.continuous_sum_succ hf hF hs, ih, map_add, add_assoc]
      simp only [f, he, map_mul]
      rfl
  refine ⟨⟨F ∘ e.symm, hF.comp e.symm.continuous⟩, ?_, ?_⟩
  · change F (e.symm (e 1)) = _
    rw [e.symm_apply_apply, h1]
  · intro x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    change F (e.symm (e x * e y)) = F (e.symm (e x)) + X.ρ (e x) (F (e.symm (e y)))
    rw [← he, e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply, hadd]

/-- Evaluate a continuous one-cocycle at the chosen generator. -/
def generatorEval (s : G) : (K).cycles 1 →ₗ[k] X.V where
  toFun z := (K).iCycles 1 z (fun _ ↦ s)
  map_add' x y := by rw [map_add]; rfl
  map_smul' r x := by rw [map_smul]; rfl

omit [T2Space X.V] in
theorem generatorEval_apply (s : G) (z : (K).cycles 1) :
    generatorEval hX s z = (K).iCycles 1 z (fun _ ↦ s) := (rfl)

theorem generatorEval_injective (s : G) (hd : DenseRange fun i : ℕ ↦ s ^ i) :
    Function.Injective (generatorEval hX s) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply (K).moduleCat_iCycles_injective
  rw [map_zero]
  apply continuousCocycle_eq_zero_of_generator hX (n := 0) _
    ((K).moduleCat_d_iCycles_apply 1 2 x) s hd
  intro g
  rw [show (Fin.cons s g : Fin 1 → G) = fun _ ↦ s by funext i; fin_cases i; rfl]
  exact hx

include hM hI hp he in
theorem generatorEval_bijective : Function.Bijective (generatorEval hX (e 1)) := by
  refine ⟨generatorEval_injective hX _ (denseRange_padic_generator e he), fun v ↦ ?_⟩
  obtain ⟨b, hb, hc⟩ := exists_padic_crossed hX hM hI hp e he v
  let c : C(Fin 1 → G, X.V) := ⟨_, b.continuous.comp (continuous_apply 0)⟩
  have hz : (K).d 1 2 c = 0 := by
    apply ContinuousMap.ext
    intro g
    rw [continuousInhomogeneousCochains_d_one_apply]
    change X.ρ (g 0) (b (g 1)) - b (g 0 * g 1) + b (g 0) = 0
    rw [hc]
    abel
  refine ⟨(K).moduleCatCyclesMk c 2 (CochainComplex.next ℕ 1) hz, ?_⟩
  rw [generatorEval_apply, iCycles_moduleCatCyclesMk]
  exact hb

end TopRep
