import Mathlib.Tactic.Linter
import Batteries.Tactic.Lint
import TauCeti.RingTheory.RingHom.VCover.ValuationRing
#lint in TauCeti.RingTheory.RingHom.VCover.ValuationRing
#print axioms TauCeti.exists_isVCover_pi_valuationRing
#print axioms RingHom.IsVCover.pi_residuePlace
universe u
example {p : ℕ} [Fact p.Prime] (A : Type u) [CommRing A] [PerfectRing A p]
    (hA : (p : A) = 0) :
    ∃ (ι : Type u) (V : ι → Type u) (_ : ∀ i, CommRing (V i)) (_ : ∀ i, IsDomain (V i))
      (_ : ∀ i, ValuationRing (V i)) (_ : ∀ i, CharP (V i) p) (_ : ∀ i, PerfectRing (V i) p)
      (f : A →+* ∀ i, V i), f.IsVCover := TauCeti.exists_isVCover_pi_valuationRing A hA
