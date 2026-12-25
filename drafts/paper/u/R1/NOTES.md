# R1: DONE
File in tree: TauCeti/RingTheory/RingHom/VCover/ValuationRing.lean. Builds, #lint clean, standard axioms only.
Quality pass:
- Q1/Q2: searched IsVCover, ValuationSubring + ResidueField, ResiduePlace, equivInteger, PerfectRing of integrally closed subrings.
  Index type reuses `TauCeti.ResiduePlace (RingHom.id A)`. Perfectness reuses `Subring.perfectRing_of_isIntegrallyClosedIn` and
  `PerfectRing.perfectField_residueField`.
- Q3: `hA` kept: p = 3, A = F_2 (cubing is bijective) has no map to a nonzero ring of char 3, and A -> 0 is not a v-cover.
  `Fact p.Prime` kept: p = 4, A = F_4 (x^4 = x, 4 = 0), no domain has characteristic 4.
  `PerfectRing A p` DROPPED: pass to the colimit perfection first (p-radical, so a v-cover).
- Q4 none. Q5 both proofs under 25 lines.
DEFERRED (needs edits to existing files):
- VCover/Stage.lean: private `exists_valuationSubring_fractionRing_quotient` proves a factorization of phi through a valuation
  subring of FractionRing (R / ker phi) (injective and local). A public version for residue fields could serve both files.
