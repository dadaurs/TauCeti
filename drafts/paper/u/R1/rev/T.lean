import TauCeti.RingTheory.RingHom.VCover.ValuationRing
universe u
#print axioms RingHom.IsVCover.pi_residuePlace
#print axioms TauCeti.exists_isVCover_pi_valuationRing
#check @TauCeti.exists_isVCover_pi_valuationRing
example {p : ℕ} [Fact p.Prime] (A : Type u) [CommRing A] [PerfectRing A p]
    (hA : (p : A) = 0) :
    ∃ (ι : Type u) (V : ι → Type u) (_ : ∀ i, CommRing (V i)) (_ : ∀ i, IsDomain (V i))
      (_ : ∀ i, ValuationRing (V i)) (_ : ∀ i, CharP (V i) p) (_ : ∀ i, PerfectRing (V i) p)
      (f : A →+* ∀ i, V i), f.IsVCover := TauCeti.exists_isVCover_pi_valuationRing A hA
