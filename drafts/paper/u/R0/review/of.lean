module
public import TauCeti.RingTheory.Flat.BaseChangeSubmodule
public section
open TensorProduct
variable {A P : Type*} [CommRing A] [AddCommGroup P] [Module A P] [Module.Flat A P]
theorem Y {B : Type*} [CommRing B] [Algebra A B] {x : P} (h : (1 : B) ⊗ₜ[A] x = 0) :
    x ∈ RingHom.ker (algebraMap A B) • (⊤ : Submodule A P) :=
  Module.Flat.mem_smul_top_of_one_tmul_mem (S := B)
    (Ideal.comap_mono ((Ideal.map_eq_bot_iff_le_ker _).mpr le_rfl).le) (h ▸ zero_mem _)
