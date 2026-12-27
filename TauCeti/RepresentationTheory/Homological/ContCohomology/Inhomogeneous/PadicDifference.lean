/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.Basic
public import TauCeti.NumberTheory.Padics.ParametricSum

/-!
# Twisted differences for a continuous p-adic action

Conjugating by the action reduces a twisted difference along a topological
generator to ordinary p-adic summation with parameters. Normalization at the
generator permits application to arbitrary inhomogeneous cochain degrees.
-/

public section

namespace TopRep

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [TopologicalSpace k]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : TopRep k G} [T2Space X.V] {I : Ideal k} [IsAdicComplete I X.V]
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2)
  (hM : (inferInstance : TopologicalSpace X.V) = I.adicModuleTopology X.V)
  (hI : I.FG) (hp : (p : k) ∈ I)
  (e : ℤ_[p] ≃ₜ G) (he : ∀ x y, e (x + y) = e x * e y)

include hX hM hI hp he in
theorem exists_padic_twisted_difference {T : Type*} [TopologicalSpace T] [CompactSpace T]
    [T2Space T] (f : C(G × T, X.V)) :
    ∃ b : C(G × T, X.V), (∀ t, b (e 1, t) = 0) ∧
      ∀ x t, X.ρ (e 1) (b (x, t)) - b (e 1 * x, t) = f (x, t) := by
  let u : C(ℤ_[p] × T, X.V) :=
    ⟨fun q ↦ -X.ρ (e 1 * e q.1)⁻¹ (f (e q.1, q.2)),
      (hX.comp ((continuous_const.mul (e.continuous.comp continuous_fst)).inv.prodMk
        (f.continuous.comp ((e.continuous.comp continuous_fst).prodMk continuous_snd)))).neg⟩
  obtain ⟨F, h0, hs⟩ := PadicInt.exists_continuous_diff_param_adic hM hI hp u
  let b : C(G × T, X.V) := ⟨fun q ↦ X.ρ q.1 (F (e.symm q.1, q.2)), hX.comp
    (continuous_fst.prodMk (F.continuous.comp
      ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd)))⟩
  have hb (x t) : b (e x, t) = X.ρ (e x) (F (x, t)) := by simp [b]
  refine ⟨b, fun t ↦ by rw [hb, h0, map_zero], fun x t ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [← he, hb, hb, add_comm (1 : ℤ_[p]), hs, add_comm x, he, map_add]
  have hρ (g h : G) (v : X.V) : X.ρ g (X.ρ h v) = X.ρ (g * h) v := by
    rw [map_mul]; rfl
  rw [hρ, show u (x, t) = -X.ρ (e 1 * e x)⁻¹ (f (e x, t)) from rfl,
    map_neg, hρ, mul_inv_cancel, map_one X.ρ]
  change _ - (_ + -f (e x, t)) = _
  abel

end TopRep
