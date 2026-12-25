f='/home/user/TauCeti/TauCeti/RingTheory/WittVector/DeterminantLine/Canonical.lean'; s=open(f).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
r('''(hh : H.N h = ⊥) (hh' : H.N (h + 1) = ⊥)
    (hF : ∀ i < h, ∃ j, H.N i = F.N j) :
''','''(hh : H.N h = ⊥) (hF : ∀ i < h, ∃ j, H.N i = F.N j) :
''')
r('''          Ideal.Filtration.detLineBaseChangeAdicEquiv hI h₀ hh' (1 ⊗ₜ x) := by
''','''          Ideal.Filtration.detLineBaseChangeAdicEquiv (h := h + 1) hI h₀
            (eq_bot_iff.2 (hh ▸ H.mono h)) (1 ⊗ₜ x) := by
  have hh' : H.N (h + 1) = ⊥ := eq_bot_iff.2 (hh ▸ H.mono h)
''')
r('''  have hh' : H.N (h + 1) = ⊥ := eq_bot_iff.2 (hh ▸ H.mono h)
  obtain ⟨e, he⟩ := exists_detLineEquiv_of_refinement F h₀ hh hh' hF
  obtain ⟨e', he'⟩ := exists_detLineEquiv_of_refinement G h₀ hh hh' hG
''','''  obtain ⟨e, he⟩ := exists_detLineEquiv_of_refinement F h₀ hh hF
  obtain ⟨e', he'⟩ := exists_detLineEquiv_of_refinement G h₀ hh hG
''')
r('''The step `h + 1` is added since `H.N h` can be zero for an index of `F` before the last one. -/''',
'''The index of `H.N h` can be smaller than `univ.sup μ`, if `F` has several zero steps; so this last
index is assigned to the step `h + 1`, which is zero as well. -/''')
open(f,'w').write(s)
f=__import__('sys').argv[1]+'/lint.lean'; s=open(f).read()
r('  let (k) := (','  let (k : ι) : Algebra (WittVector p A) (WittVector p (B k)) := (')
open(f,'w').write(s)
