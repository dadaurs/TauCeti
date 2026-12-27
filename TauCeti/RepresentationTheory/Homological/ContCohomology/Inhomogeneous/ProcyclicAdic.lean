/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.Generator
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.PadicDifference
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Continuous cohomological dimension one of the p-adic integers

For an arbitrary jointly continuous action on a complete adic module, subtract
a coboundary agreeing with the cocycle on tuples starting at the generator.
The residual cocycle vanishes by density of the powers of the generator.
-/

public section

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

include he in
omit [IsTopologicalGroup G] in
theorem denseRange_padic_generator : DenseRange fun i : ℕ ↦ e 1 ^ i := by
  have h (n : ℕ) : e n = e 1 ^ n := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, pow_zero]
      exact mul_left_cancel (show e 0 * e 0 = e 0 * 1 by rw [← he, add_zero, mul_one])
    | succ n ih => rw [Nat.cast_succ, he, ih, pow_succ]
  have H := e.surjective.denseRange.comp PadicInt.denseRange_natCast e.continuous
  simpa only [Function.comp_def, h] using H

variable [CompactSpace G] [T2Space G]

include hM hI hp he in
theorem exists_padic_boundary (n : ℕ) (f : C(Fin (n + 2) → G, X.V))
    (hf : (K).d (n + 2) (n + 3) f = 0) :
    ∃ b : C(Fin (n + 1) → G, X.V), (K).d (n + 1) (n + 2) b = f := by
  let F : C(G × (Fin n → G), X.V) :=
    ⟨fun q ↦ f (Fin.cons (e 1) (Fin.cons q.1 q.2)), f.continuous.comp
      (continuous_const.finCons (A := fun _ ↦ G)
        (continuous_fst.finCons (A := fun _ ↦ G) continuous_snd))⟩
  obtain ⟨B, hB, hdiff⟩ := exists_padic_twisted_difference hX hM hI hp e he F
  let b : C(Fin (n + 1) → G, X.V) :=
    ⟨fun t ↦ B (t 0, Fin.tail t), B.continuous.comp
      ((continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ))⟩
  have hb (x : G) (g : Fin n → G) : b (Fin.cons x g) = B (x, g) := by simp [b]
  have h0 (g : Fin n → G) : b (Fin.cons (e 1) g) = 0 := (hb _ _).trans (hB g)
  refine ⟨b, sub_eq_zero.mp (continuousCocycle_eq_zero_of_generator hX _ ?_ _
    (denseRange_padic_generator e he) ?_)⟩
  · erw [map_sub, ← ModuleCat.comp_apply, HomologicalComplex.d_comp_d, hf, sub_zero]
    rfl
  · intro t
    rw [sub_apply, sub_eq_zero]
    have et : t = Fin.cons (t 0) (Fin.tail t) := (Fin.cons_self_tail t).symm
    rw [et]
    erw [continuousInhomogeneousCochains_d_cons_of_zero hX b _ h0, hb, hb, hdiff]
    rfl

include hM hI hp he in
theorem exactAt_padic_succ_succ (n : ℕ) : (K).ExactAt (n + 2) := by
  rw [exactAt_iff_range_eq_ker _ (i := n + 1) (k := n + 3) (by simp) (by simp)]
  apply le_antisymm
  · rintro _ ⟨b, rfl⟩
    exact ConcreteCategory.congr_hom ((K).d_comp_d (n + 1) (n + 2) (n + 3)) b
  · intro f hf
    exact exists_padic_boundary hX hM hI hp e he n f hf

end TopRep
