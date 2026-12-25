s=open('NatFun.lean').read()
def r(a,b,c=1):
    global s
    assert s.count(a)==c,(s.count(a),a)
    s=s.replace(a,b)
r('''  have htail {c : ℕ → WittLattice n T} (hc : IsChain μ Λ₀ Λ φ c) (L : PerfAlg.{u} p)
      (ψ : T ⟶ L) := hfields.mp (Category.id_comp ψ ▸ hc.tail.map ψ)
''','')
r('''(fun L _ ψ ↦ ⟨_, htail hc L ψ⟩) fun L _ ψ ↦ ⟨_, htail hc' L ψ⟩''','''(fun _ _ ψ ↦ (hc.exists_tail ψ).imp fun _ ↦ hfields.mp)
    fun _ _ ψ ↦ (hc'.exists_tail ψ).imp fun _ ↦ hfields.mp''')
r('''/-- There is at most one chain of type zero. -/''','''/-- The base change of the tail of a chain is a chain from the base change of its second lattice. -/
private theorem exists_tail {c : ℕ → WittLattice n B} (h : IsChain μ Λ₀ Λ φ c) (g : B ⟶ C) :
    ∃ d, IsChain (μ - 1) (c 1) ((perfectWittLatticeFunctor p n).map φ Λ) g d :=
  ⟨_, Category.id_comp g ▸ h.tail.map g⟩

/-- There is at most one chain of type zero. -/''')
r('''(hc.zero ▸ hc.chain 0) fun _ _ ψ ↦
    ⟨_, Category.id_comp ψ ▸ hc.tail.map ψ⟩''','''(hc.zero ▸ hc.chain 0) fun _ _ ↦
    hc.exists_tail''')
open('NatFun.lean','w').write(s)
for f in ('WFirst.lean','NatFun.lean'):
 for n,l in enumerate(open(f).read().split('\n')):
  if len(l)>100: print(n+1,l)
