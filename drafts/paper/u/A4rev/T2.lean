module
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.RingTheory.Length
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.SMulTop
public section
namespace TauCeti
open scoped Pointwise
theorem length_quotient_smul_top_add_length_quotient {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (a : R) {K P : Submodule R M} (h : K ≤ P) :
    Module.length R (↥P ⧸ a • (⊤ : Submodule R P)) + Module.length R (M ⧸ K) =
      Module.length R (M ⧸ a • K) +
        Module.length R (↥(P ⊓ (a • K).comap (a • LinearMap.id)) ⧸
          K.comap (P ⊓ (a • K).comap (a • LinearMap.id)).subtype) := by
  have hP := length_quotient_smul_eq_length_quotient_smul_top_add (Ideal.span {a}) P
  rw [Submodule.ideal_span_singleton_smul, Submodule.ideal_span_singleton_smul] at hP
  have hK : K ≤ P ⊓ (a • K).comap (a • LinearMap.id) :=
    le_inf h (Submodule.map_le_iff_le_comap.1 (map_lsmul_eq_smul K a).le)
  have hker : Module.length R (↥(a • P) ⧸ (a • K).comap (a • P).subtype) =
      Module.length R (↥P ⧸ ((a • K).comap (a • LinearMap.id)).comap P.subtype) :=
    (((a • LinearMap.id).submoduleMap P).length_quotient_comap_of_surjective
      (LinearMap.submoduleMap_surjective _ P) _).symm
  rw [length_quotient_eq_length_quotient_comap_subtype_add h,
    length_quotient_comap_subtype_eq_add hK inf_le_left, Submodule.comap_inf,
    Submodule.comap_subtype_self, top_inf_eq, ← hker,
    length_quotient_eq_length_quotient_comap_subtype_add (smul_mono_right a h), hP]
  abel
end TauCeti
