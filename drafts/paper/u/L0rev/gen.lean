module
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.TypeUnion
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.WittVector.MapEquiv
public section
namespace TauCeti.AffineGrassmannian
open ProjectiveLattice
variable {p : ℕ} [Fact p.Prime] 
local notation "𝕎" => WittVector p
/-- general: any finite index type, independent universes -/
theorem gen {ι : Type*} [Fintype ι] {K K' : Type*} [Field K] [CharP K p] [PerfectRing K p] [Field K'] [CharP K' p]
    [PerfectRing K' p] (φ : K →+* K') (μ : ι → ℕ)
    (Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (ι → Localization.Away (p : 𝕎 K))) :
    (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ ↔
      Λ.HasQuotientTypeLE μ := by
  classical
  have hle : Λ.awayNatCastBaseChange (WittVector.map φ) ≤ standard _ _ ι ↔
      Λ ≤ standard (𝕎 K) (Localization.Away (p : 𝕎 K)) ι := by
    have h1 := wittIncidenceIdeal_le_ker_iff (Λ := Λ) (Λ' := standard _ _ ι)
      (CharP.cast_eq_zero K' p) φ
    have h2 := wittIncidenceIdeal_le_ker_iff (Λ := Λ) (Λ' := standard _ _ ι)
      (CharP.cast_eq_zero K p) (RingHom.id K)
    rw [awayNatCastBaseChange_standard, (RingHom.injective_iff_ker_eq_bot φ).mp φ.injective] at h1
    rw [WittVector.map_id, awayNatCastBaseChange_id, awayNatCastBaseChange_id,
      (RingHom.injective_iff_ker_eq_bot _).mp (RingHom.id K).injective] at h2
    exact h1.symm.trans h2
  by_cases hΛ : Λ ≤ standard (𝕎 K) (Localization.Away (p : 𝕎 K)) ι
  · obtain ⟨_, ⟨m, rfl⟩, hm⟩ := exists_smul_mem (Submonoid.powers (p : 𝕎 K))
      (standard (𝕎 K) (Localization.Away (p : 𝕎 K)) ι) Λ
    have hm' := (diagonal_const_natCast_le_iff m
      (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))).mpr hm
    have h1 := hasQuotientTypeLE_awayNatCastBaseChange_iff (μ := μ) hΛ hm' φ
    have h2 := hasQuotientTypeLE_awayNatCastBaseChange_iff (μ := μ) hΛ hm' (RingHom.id K)
    rw [WittVector.map_id, awayNatCastBaseChange_id] at h2
    rw [h1, h2, (RingHom.injective_iff_ker_eq_bot φ).mp φ.injective,
      (RingHom.injective_iff_ker_eq_bot _).mp (RingHom.id K).injective]
  · exact iff_of_false (fun h ↦ hΛ (hle.mp h.le_standard)) fun h ↦ hΛ h.le_standard
#print axioms gen
end TauCeti.AffineGrassmannian
