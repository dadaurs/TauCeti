import re
S='/tmp/claude-0/s/646376591868/scratchpad/paper/u/D2b-review/T.lean'
P='TauCeti/RingTheory/WittVector/DeterminantLine/Existence.lean'
t=open(S).read()
def r(t,a,b,n=1):
    assert t.count(a)==n,(a,t.count(a)); return t.replace(a,b)
t=r(t,"""is the `l`-th step of `F`, for some `l ≥ j`,
if this holds for the base changes to all `W(K i)`.""","""is the `l`-th step of `F` if this holds for
the base changes to all `W(K i)`.""")
t=r(t,"""  let ε := AlgebraTensorModule.cancelBaseChange A B C C M
  have hε (N : Submodule A M) :
      ((N.baseChange B).baseChange C).map ε.toLinearMap = N.baseChange C := by simp [ε]
  apply Submodule.map_injective_of_injective ε.injective
  rw [Submodule.map_inf _ ε.injective, hε, hε, hε, h]
""","""  have hε := (AlgebraTensorModule.cancelBaseChange A B C C M).injective
  apply Submodule.map_injective_of_injective hε
  simpa [Submodule.map_inf _ hε] using h
""")
open(P,'w').write(t)
P='TauCeti/Order/ModularLattice/CovByChain.lean'
t=open(P).read()
t=r(t,"""/-- In a semimodular lattice, two different elements which cover `a` are covered by their
supremum. -/
private theorem covBy_sup_of_covBy (hb : a ⋖ b) (hc : a ⋖ c) (h : b ≠ c) : b ⋖ b ⊔ c := by
  have hinf := hb.wcovBy.inf_eq hc.wcovBy h
  exact covBy_sup_of_inf_covBy_of_inf_covBy_left (hinf ▸ hb) (hinf ▸ hc)

""","")
t=r(t,"""public section

namespace TauCeti
""","""public section

/-- In a semimodular lattice, two different elements which cover `a` are covered by their
supremum. This is stated for the first of them; for the second one, exchange the two and use
`sup_comm`. -/
theorem CovBy.covBy_sup_of_ne {α : Type*} [Lattice α] [IsWeakUpperModularLattice α] {a b c : α}
    (hb : a ⋖ b) (hc : a ⋖ c) (h : b ≠ c) : b ⋖ b ⊔ c := by
  have hinf := hb.wcovBy.inf_eq hc.wcovBy h
  exact covBy_sup_of_inf_covBy_of_inf_covBy_left (hinf ▸ hb) (hinf ▸ hc)

namespace TauCeti
""")
t=re.sub(r"covBy_sup_of_covBy (\w+) ",r"\1.covBy_sup_of_ne ",t)
assert "covBy_sup_of_covBy" not in t
t=r(t,"""## Main results

""","""## Main results

* `CovBy.covBy_sup_of_ne`: in a semimodular lattice, two different elements which cover the same
  element are covered by their supremum.
""")
t=r(t,"""  one step.

## References
""","""  one step.

## Implementation notes

Saturated chains of length `n` from `a` to `b` are also the series
`s : RelSeries {(x, y) : α × α | x ⋖ y}` with `s.length = n`, `s.head = a` and `s.last = b`, as in
`Order.krullDim_Icc_eq_length_of_covBy`. A sequence `f` with `TauCeti.IsCovByChain f n a b` is such
a series extended by the constant value `b`. Sequences on `ℕ` are used here because the main result
compares the members with the same index of chains in different lattices. The members of a
`RelSeries` are indexed by `Fin (s.length + 1)`, which depends on the series, so this would require
casts along equalities of lengths. Moreover, the steps of a filtration are indexed by `ℕ` as well.

## References
""")
t=r(t,"""`b`. The values after `f n` are required to be `b`, so that `f` is determined by the chain. -/""",
"""`b`. The values after `f n` are required to be `b`, so that `f` is determined by the chain.

Thus `f` is a series `RelSeries {(x, y) : α × α | x ⋖ y}` of length `n` with head `a` and last
element `b`, extended by the constant value `b`. In contrast to such series, chains of length `n`
in different lattices have the same index type `ℕ`, which is also that of the steps of a
filtration. -/""")
open(P,'w').write(t)
