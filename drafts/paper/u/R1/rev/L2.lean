module
public import TauCeti.RingTheory.RingHom.VCover.ValuationRing
import Mathlib.RingTheory.Valuation.ValuationSubring
example {K : Type*} [Field K] (A : ValuationSubring K) (p : ℕ) [Fact p.Prime] [CharP K p]: CharP A p := inferInstance
example {K : Type*} [Field K] (A : ValuationSubring K) : A.valuation.Integers A := by exact?
