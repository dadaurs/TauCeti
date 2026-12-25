import Mathlib.Tactic.Linter
import Batteries.Tactic.Lint
import TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Quotient
import TauCeti.RingTheory.Filtration.DeterminantLine.Adic.BaseChange
open TensorProduct TauCeti
variable {A : Type*} [CommRing A] {I : Ideal A} {ι : Type*} [Fintype ι] {μ : ι → ℕ}
  {M : Type*} [AddCommGroup M] [Module A M] {A' : Type*} [CommRing A'] [Algebra A A']
  [Module.Flat A A'] [I.IsMaximal] [(I.map (algebraMap A A')).IsMaximal] 
example (F : I.DemazureFiltration μ M) (hI : Function.Injective (I.subtype.lTensor A')) (x : F.detLine) :
  (F.baseChange A' hI).detLineAdicEquiv (F.detLineBaseChangeEquiv A' hI (1 ⊗ₜ x)) =
   Ideal.adicDetBaseChangeEquiv (I := I) (M := M) rfl (.refl A' (A' ⊗[A] M)) (1 ⊗ₜ F.detLineAdicEquiv x) := 
  Ideal.Filtration.detLineAdicEquiv_baseChange (I := I) (M := M) rfl (.refl A' (A' ⊗[A] M)) _ _ _ x
