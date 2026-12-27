/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.Basic
public import TauCeti.NumberTheory.Padics.CocycleAxes
public import TauCeti.NumberTheory.Padics.CocycleSymmetry

/-!
# A boundary criterion for continuous two-cocycles

For a trivial action of a finite p-adic lattice on a complete adic module,
symmetry on the coordinate generators suffices for a continuous primitive.
-/

public section

namespace TopRep

open CategoryTheory Multiplicative

variable {R : Type*} [CommRing R] [TopologicalSpace R]

theorem continuousInhomogeneousCochains_d_two_apply {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {X : TopRep R G}
    (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2) (f : C(Fin 2 → G, X.V))
    (g : Fin 3 → G) :
    ((continuousInhomogeneousCochains X hX).d 2 3).hom f g =
      X.ρ (g 0) (f ![g 1, g 2]) - f ![g 0 * g 1, g 2] +
        f ![g 0, g 1 * g 2] - f ![g 0, g 1] := by
  rw [continuousInhomogeneousCochains_d_apply hX 2, Fin.sum_univ_three]
  have h₀ : Fin.contractNth 0 (· * ·) g = ![g 0 * g 1, g 2] := by
    ext i; fin_cases i <;> simp [Fin.contractNth]
  have h₁ : Fin.contractNth 1 (· * ·) g = ![g 0, g 1 * g 2] := by
    ext i; fin_cases i <;> simp [Fin.contractNth]
  have h₂ : Fin.contractNth 2 (· * ·) g = ![g 0, g 1] := by
    ext i; fin_cases i <;> simp [Fin.contractNth]
  have h₃ : Fin.tail g = ![g 1, g 2] := by
    ext i; fin_cases i <;> rfl
  simp [h₀, h₁, h₂, h₃, sub_eq_add_neg, add_assoc]

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Finite ι] [DecidableEq ι]
  {X : TopRep R (Multiplicative (ι → ℤ_[p]))}
  (hX : Continuous fun q : Multiplicative (ι → ℤ_[p]) × X.V ↦ X.ρ q.1 q.2)
  (ht : ∀ g x, X.ρ g x = x)

local notation "G" => Multiplicative (ι → ℤ_[p])
local notation "K" => continuousInhomogeneousCochains X hX
local notation "e[" i "]" => ofAdd (Pi.single i (1 : ℤ_[p]))

include ht in
theorem exists_padic_boundary_of_symmetric [T2Space X.V] {I : Ideal R}
    [IsAdicComplete I X.V]
    (hM : (inferInstance : TopologicalSpace X.V) = I.adicModuleTopology X.V)
    (hI : I.FG) (hp : (p : R) ∈ I)
    (f : C(Fin 2 → G, X.V)) (hf : (K).d 2 3 f = 0)
    (he : ∀ i j, f ![e[i], e[j]] = f ![e[j], e[i]]) :
    ∃ b : C(Fin 1 → G, X.V), (K).d 1 2 b = f := by
  let z (x y : ι → ℤ_[p]) := f ![ofAdd x, ofAdd y]
  have hz : Continuous (Function.uncurry z) := by
    apply f.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_ofAdd.comp continuous_fst
    · exact continuous_ofAdd.comp continuous_snd
  have hc (x y t) : z x y + z (x + y) t = z y t + z x (y + t) := by
    have h := DFunLike.congr_fun hf ![ofAdd x, ofAdd y, ofAdd t]
    rw [continuousInhomogeneousCochains_d_two_apply, ht] at h
    change z y t - z (x + y) t + z x (y + t) - z x y = 0 at h
    rw [add_comm, ← sub_eq_zero]
    exact neg_eq_zero.mp (by convert h using 1; abel)
  have hs := PadicInt.cocycle_symmetric_of_single z hz hc he
  obtain ⟨b, hb, eq⟩ := PadicInt.exists_continuous_primitive_pi_adic hM hI hp z hz hc hs
  refine ⟨⟨fun g ↦ -b (g 0).toAdd, (hb.comp (continuous_toAdd.comp (continuous_apply 0))).neg⟩,
    ContinuousMap.ext fun g ↦ ?_⟩
  rw [continuousInhomogeneousCochains_d_one_apply, ht]
  change -b (g 1).toAdd - -b ((g 0).toAdd + (g 1).toAdd) + -b (g 0).toAdd = f g
  rw [eq, show z (g 0).toAdd (g 1).toAdd = f g from
    congrArg f (by ext i; fin_cases i <;> rfl)]
  abel

end TopRep
