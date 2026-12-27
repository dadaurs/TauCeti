/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardKernelGenerators

/-!
# Residue generators of an extended convolution

A dense algebra map into the ambient ring preserves the span of a
filtration step modulo the next step and parameter multiples. For the
tensor product filtration it suffices to test products of the two
families of residue generators, in all splittings of the total degree.
-/

public noncomputable section

open Ideal TensorProduct
open scoped Pointwise

namespace TauCeti.Prismatic.Nygaard

variable {R A B D : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing D]
  [Algebra R A] [Algebra R B] [Algebra R D]

/-- A coefficient approximation modulo an ideal suffices if that ideal
times the extended module lies in the error term. -/
theorem map_le_of_dense (f : A →ₐ[R] D) (J : Ideal D)
    (hd : ∀ y : D, ∃ x : A, y - f x ∈ J)
    (K : Ideal A) (P : Submodule R D) (h : ∀ x ∈ K, f x ∈ P)
    (herr : ∀ y ∈ J, ∀ z ∈ K.map f, y * z ∈ P) :
    (K.map f).restrictScalars R ≤ P := by
  intro z hz
  change z ∈ Submodule.span D (f '' (K : Set A)) at hz
  suffices ∀ t : D, t * z ∈ P by simpa using this 1
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    intro t
    obtain ⟨a, ha⟩ := hd t
    change x ∈ K at hx
    have hx' : f x ∈ K.map f := Submodule.subset_span ⟨x, hx, rfl⟩
    have hm := herr _ ha (f x) hx'
    rw [sub_mul] at hm
    have hh := P.add_mem hm (h _ (K.mul_mem_left a hx))
    rwa [map_mul, sub_add_cancel] at hh
  | zero => simp
  | add x y _ _ hx hy =>
    intro t
    rw [mul_add]
    exact P.add_mem (hx t) (hy t)
  | smul a x _ hx =>
    intro t
    rw [smul_eq_mul, ← mul_assoc]
    exact hx _

/-- A family generating the residue of a step. -/
@[expose] def SpansStep (R : Type*) [CommRing R] [Algebra R A] (F : AlgFiltration A)
    (r : A) (n : ℕ) {ι : Type*} (v : ι → A) : Prop :=
  (F.ideal n).restrictScalars R ≤
    Submodule.span R (Set.range v) ⊔ (stepError F.ideal r n).restrictScalars R

theorem SpansStep.test {F : AlgFiltration A} {r : A} {n : ℕ} {ι : Type*} {v : ι → A}
    (h : SpansStep R F r n v) (l : A →ₗ[R] D) (P : Submodule R D)
    (hv : ∀ i, l (v i) ∈ P)
    (hnext : ∀ x ∈ F.ideal (n + 1), l x ∈ P)
    (hmul : ∀ x ∈ F.ideal n, l (r * x) ∈ P)
    (x : A) (hx : x ∈ F.ideal n) : l x ∈ P := by
  suffices Submodule.span R (Set.range v) ⊔
      (stepError F.ideal r n).restrictScalars R ≤ P.comap l from this (h hx)
  refine sup_le (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact hv i
  · intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_stepError_iff F.ideal n).mp hy
    rw [Submodule.mem_comap, map_add]
    exact P.add_mem (hnext _ ha) (hmul _ hb)

variable (F : AlgFiltration A) (G : AlgFiltration B) (g : A ⊗[R] B →ₐ[R] D)

/-- The linear span of pure tensors already fills the underlying module
of the algebraic convolution ideal. -/
theorem tensor_ideal_le_submodule (n : ℕ) (P : Submodule R D)
    (hp : ∀ i j, i + j = n → ∀ x ∈ F.ideal i, ∀ y ∈ G.ideal j, g (x ⊗ₜ[R] y) ∈ P)
    (z : A ⊗[R] B) (hz : z ∈ (F.tensorProduct R G).ideal n) : g z ∈ P := by
  rw [AlgFiltration.mem_tensorProduct_ideal_iff] at hz
  suffices tensorFiltrationTail (fun i ↦ (F.ideal i).restrictScalars R)
      (fun j ↦ (G.ideal j).restrictScalars R) n ≤ P.comap g.toLinearMap from this hz
  rw [tensorFiltrationTail_eq_iSup_add_eq (fun i ↦ (F.ideal i).restrictScalars R)
    (fun j ↦ (G.ideal j).restrictScalars R) (fun _ _ hij _ hx ↦ F.antitone hij hx)
    (fun _ _ hij _ hy ↦ G.antitone hij hy)]
  simp only [iSup_le_iff, Submodule.map₂_le, TensorProduct.mk_apply]
  exact hp

/-- The extended tensor filtration before taking closure. -/
@[expose] def tensorIdeal (n : ℕ) : Ideal D := ((F.tensorProduct R G).ideal n).map g

theorem pure_mem_tensorIdeal {i j n : ℕ} {x : A} {y : B} (h : n ≤ i + j)
    (hx : x ∈ F.ideal i) (hy : y ∈ G.ideal j) :
    g (x ⊗ₜ[R] y) ∈ tensorIdeal F G g n :=
  Ideal.mem_map_of_mem g.toRingHom (I := (F.tensorProduct R G).ideal n) (x := x ⊗ₜ[R] y)
    (F.tmul_mem_tensorProduct_ideal R G h hx hy)

theorem smul_mem_tensorIdeal {e : R} (he : algebraMap R A e ∈ F.ideal 1)
    (n : ℕ) (x : D) (hx : x ∈ tensorIdeal F G g n) :
    e • x ∈ tensorIdeal F G g (n + 1) := by
  have he' : algebraMap R D e ∈ tensorIdeal F G g 1 := by
    rw [← g.commutes]
    apply Ideal.mem_map_of_mem
    rw [← (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B).commutes]
    exact F.ideal_le_comap_includeLeft R G 1 he
  rw [Algebra.smul_def, mul_comm]
  have h : tensorIdeal F G g n * tensorIdeal F G g 1 ≤ tensorIdeal F G g (n + 1) := by
    rw [tensorIdeal, tensorIdeal, tensorIdeal, ← Ideal.map_mul]
    exact Ideal.map_mono ((F.tensorProduct R G).ideal_mul_le n 1)
  exact h (Ideal.mul_mem_mul hx he')

theorem mul_mem_stepError {e s : R} (he : algebraMap R A e ∈ F.ideal 1)
    (n : ℕ) (y : D) (hy : y ∈ span {algebraMap R D s} ⊔ span {algebraMap R D e})
    (z : D) (hz : z ∈ tensorIdeal F G g n) :
    y * z ∈ stepError (tensorIdeal F G g) (algebraMap R D s) n := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨u, rfl⟩ := mem_span_singleton.mp ha
  obtain ⟨v, rfl⟩ := mem_span_singleton.mp hb
  rw [add_mul, mul_assoc, mul_assoc, ← Algebra.smul_def e]
  exact (mem_stepError_iff _ _).mpr
    ⟨_, smul_mem_tensorIdeal F G g he _ _ ((tensorIdeal F G g n).mul_mem_left v hz),
      _, (tensorIdeal F G g n).mul_mem_left u hz, add_comm _ _⟩

variable {s e : R}

/-- By density and tensor balancing, two families of residue generators
produce residue generators of the extended convolution. -/
theorem tensorIdeal_test (he : algebraMap R A e ∈ F.ideal 1)
    (hd : ∀ y : D, ∃ t, y - g t ∈ span {algebraMap R D s} ⊔ span {algebraMap R D e})
    {ι κ : ℕ → Type*} (u : ∀ i, ι i → A) (v : ∀ j, κ j → B)
    (hu : ∀ i, SpansStep R F (algebraMap R A s) i (u i))
    (hv : ∀ j, SpansStep R G (algebraMap R B s) j (v j))
    (hmem : ∀ i a, u i a ∈ F.ideal i) (n : ℕ) (P : Submodule R D)
    (herr : (stepError (tensorIdeal F G g) (algebraMap R D s) n).restrictScalars R ≤ P)
    (hpure : ∀ i j, i + j = n → ∀ a b, g (u i a ⊗ₜ[R] v j b) ∈ P) :
    (tensorIdeal F G g n).restrictScalars R ≤ P := by
  refine map_le_of_dense g _ hd _ P (tensor_ideal_le_submodule F G g n P ?_)
    (fun y hy z hz ↦ herr (mul_mem_stepError F G g he n y hy z hz))
  intro i j hij x hx y hy
  have next (z : D) (hz : z ∈ tensorIdeal F G g (n + 1)) : z ∈ P :=
    herr ((mem_stepError_iff _ _).mpr ⟨z, hz, 0, Ideal.zero_mem _, by simp⟩)
  have mult (z : D) (hz : z ∈ tensorIdeal F G g n) : s • z ∈ P :=
    herr ((mem_stepError_iff _ _).mpr ⟨0, Ideal.zero_mem _, z, hz, by
      rw [zero_add, Algebra.smul_def]⟩)
  refine (hu i).test (g.toLinearMap.comp ((TensorProduct.mk R A B).flip y)) P ?_ ?_ ?_ x hx
  · intro a
    refine (hv j).test (g.toLinearMap.comp (TensorProduct.mk R A B (u i a))) P
      (hpure i j hij a) ?_ ?_ y hy
    · intro b hb
      exact next _ (pure_mem_tensorIdeal F G g (by omega) (hmem i a) hb)
    · intro b hb
      change g (u i a ⊗ₜ[R] (algebraMap R B s * b)) ∈ P
      rw [← Algebra.smul_def, TensorProduct.tmul_smul, map_smul]
      exact mult _ (pure_mem_tensorIdeal F G g hij.ge (hmem i a) hb)
  · intro a ha
    exact next _ (pure_mem_tensorIdeal F G g (by omega) ha hy)
  · intro a ha
    change g ((algebraMap R A s * a) ⊗ₜ[R] y) ∈ P
    rw [← Algebra.smul_def, ← TensorProduct.smul_tmul', map_smul]
    exact mult _ (pure_mem_tensorIdeal F G g hij.ge ha hy)

end TauCeti.Prismatic.Nygaard
