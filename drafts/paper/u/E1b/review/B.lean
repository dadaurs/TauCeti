import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.FirstStep
import Mathlib
open CategoryTheory Finset TauCeti TauCeti.AffineGrassmannian TauCeti.ProjectiveLattice TensorProduct
universe u
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A B C : PerfAlg.{u} p}
local notation "𝕎" => WittVector p
example (φ : A ⟶ B) (g : B ⟶ C) (Λ : WittLattice n A) :
    (perfectWittLatticeFunctor p n).map (φ ≫ g) Λ =
      (perfectWittLatticeFunctor p n).map g ((perfectWittLatticeFunctor p n).map φ Λ) :=
  FunctorToTypes.map_comp_apply _ _ _ _
example (φ : A ⟶ B) (g : B ⟶ C) (Λ : WittLattice n A) :
    (perfectWittLatticeFunctor p n).map (φ ≫ g) Λ =
      (perfectWittLatticeFunctor p n).map g ((perfectWittLatticeFunctor p n).map φ Λ) := by
  rw [Functor.map_comp_apply]
example (φ : A ⟶ B) (g : B ⟶ C) (Λ : WittLattice n A) :
    (perfectWittLatticeFunctor p n).map (φ ≫ g) Λ =
      (perfectWittLatticeFunctor p n).map g ((perfectWittLatticeFunctor p n).map φ Λ) := by
  exact?
example (Λ : WittLattice n A) :
    (perfectWittLatticeFunctor p n).map (𝟙 A) Λ = Λ := by exact?
example (φ : A ⟶ B) (Λ₀ : WittLattice n A) (Λ₁ : WittLattice n B) : Prop :=
  IsModification (p : 𝕎 B.obj) 3 ((perfectWittLatticeFunctor p n).map φ Λ₀) Λ₁

theorem X {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Type*) [CommRing S] [Algebra R S] (I : Ideal R) (N : Submodule R M) :
    (I • N).baseChange S = I.map (algebraMap R S) • N.baseChange S := by
  refine le_antisymm ?_ (Submodule.smul_le.mpr fun s hs x hx ↦ ?_)
  · rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    refine Submodule.smul_induction_on hx (fun r hr m hm ↦ ?_) fun y z hy hz ↦ ?_
    · rw [SetLike.mem_coe, mk_apply, tmul_smul, ← algebraMap_smul S r ((1 : S) ⊗ₜ[R] m)]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr)
        (Submodule.tmul_mem_baseChange_of_mem _ hm)
    · rw [map_add]
      exact add_mem hy hz
  · suffices I.map (algebraMap R S) ≤ ((I • N).baseChange S).colon (N.baseChange S) from
      Submodule.mem_colon.mp (this hs) x hx
    refine Ideal.map_le_iff_le_comap.mpr fun r hr ↦ ?_
    rw [Ideal.mem_comap, Submodule.mem_colon]
    intro x hx
    have : N.baseChange S ≤ ((I • N).baseChange S).comap
        (LinearMap.lsmul S (S ⊗[R] M) (algebraMap R S r)) := by
      rw [Submodule.baseChange_eq_span, Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.lsmul_apply, mk_apply,
        algebraMap_smul, ← tmul_smul]
      exact Submodule.tmul_mem_baseChange_of_mem _ (Submodule.smul_mem_smul hr hm)
    exact this hx
example {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {S T : Submodule K V} [Module.Finite K (V ⧸ S)]
    (h : S < T) : Module.finrank K (V ⧸ T) < Module.finrank K (V ⧸ S) := by exact?
