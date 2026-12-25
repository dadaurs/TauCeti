module
public import TauCeti.RingTheory.Perfect.PointModule.Basic
import TauCeti.RingTheory.Flat.Reduced.PrimeDetection
import TauCeti.RingTheory.Perfect.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public section
open CategoryTheory TensorProduct
universe u
namespace TauCeti
variable {p : ℕ}

/-- every prime contains the kernel of a map to a field of PerfAlg -/
theorem PerfAlg.exists_field (A : PerfAlg.{u} p) (P : Ideal A.obj) [P.IsPrime] :
    ∃ (K : PerfAlg.{u} p) (_ : IsField K.obj) (φ : A ⟶ K), RingHom.ker φ.hom.hom ≤ P := by
  obtain ⟨q, hq, hqP⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A.obj)) (J := P) bot_le
  have := hq.1.1
  have hf : IsField (Localization.AtPrime q) := by
    have := IsLocalization.isReduced_of_isReduced
    sorry
  let K := Localization.AtPrime q
  have hK : PerfectRing K p := sorry
  sorry
end TauCeti
