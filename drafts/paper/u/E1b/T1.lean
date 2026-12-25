module
public import TauCeti.RingTheory.WittVector.TypeLocus
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.Length
import TauCeti.LinearAlgebra.TensorProduct.Kernel
open TensorProduct
open scoped TensorProduct
open IsLocalRing

/-- -/
private theorem baseChange_smul_top {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Type*) [CommRing S] [Algebra R S] (I : Ideal R) :
    (I • (⊤ : Submodule R M)).baseChange S = I.map (algebraMap R S) • ⊤ := by
  refine le_antisymm ?_ (Submodule.smul_le.mpr fun s hs x _ ↦ ?_)
  · rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    refine Submodule.smul_induction_on hx (fun r hr m _ ↦ ?_) fun y z hy hz ↦ ?_
    · rw [SetLike.mem_coe, mk_apply, tmul_smul, ← algebraMap_smul S r ((1 : S) ⊗ₜ[R] m)]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr) trivial
    · rw [map_add]
      exact add_mem hy hz
  · suffices I.map (algebraMap R S) ≤ ((I • (⊤ : Submodule R M)).baseChange S).colon ⊤ from
      Submodule.mem_colon.mp (this hs) x trivial
    refine Ideal.map_le_iff_le_comap.mpr fun r hr ↦ Submodule.mem_colon.mpr fun x _ ↦ ?_
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [smul_add]
      exact add_mem (hx trivial) (hy trivial)
    | tmul a m =>
      rw [algebraMap_smul, ← tmul_smul]
      exact Submodule.tmul_mem_baseChange_of_mem _ (Submodule.smul_mem_smul hr trivial)

variable {R S M : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] [Algebra R S]
  [Module.Flat R S] [AddCommGroup M] [Module R M]

theorem foo (h : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) (k : ℕ) :
    Module.length S ((S ⊗[R] M) ⧸ maximalIdeal S ^ k • (⊤ : Submodule S (S ⊗[R] M))) = Module.length R (M ⧸ maximalIdeal R ^ k • (⊤ : Submodule R M)) := by
  have : IsLocalHom (algebraMap R S) := ((local_hom_tfae _).out 1 3).mpr h.le
  rw [← h, ← Ideal.map_pow, ← baseChange_smul_top]
  refine (AlgebraTensorModule.tensorQuotientEquiv (R := R) S R S _).symm.length_eq.trans ?_
  rw [IsLocalRing.length_baseChange, h, Ideal.length_quotient_eq_one, mul_one]
