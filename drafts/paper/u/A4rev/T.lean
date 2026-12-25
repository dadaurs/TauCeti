module
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.SMulTop
import Mathlib.Algebra.Module.Submodule.Pointwise
open scoped Pointwise
theorem X {A M N : Type*} [Ring A] [AddCommGroup M]
    [Module A M] [AddCommGroup N] [Module A N] (f : M →ₗ[A] N) (P : Submodule A M)
    (Q : Submodule A N) :
    Module.length A (↥(P.map f) ⧸ Q.comap (P.map f).subtype) =
      Module.length A (↥P ⧸ (Q.comap f).comap P.subtype) :=
  ((f.submoduleMap P).length_quotient_comap_of_surjective (f.submoduleMap_surjective P) _).symm
example {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (a : R) (N : Submodule R M) :
  N.map (a • LinearMap.id) = a • N := TauCeti.map_lsmul_eq_smul N a
example {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (a : R) (N : Submodule R M) :
  N.map (a • LinearMap.id) = a • N := by rw [← TauCeti.map_lsmul_eq_smul]; rfl
example {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (a : R) (N : Submodule R M) :
  N.map (a • LinearMap.id) = a • N := rfl
