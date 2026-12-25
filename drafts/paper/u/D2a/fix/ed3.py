f='/home/user/TauCeti/TauCeti/RingTheory/WittVector/DeterminantLine/Canonical.lean'; s=open(f).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
r('''  · rw [if_pos (Nat.lt_succ_iff.1 hi)]
    split_ifs
''','''  · simp only [Nat.lt_succ_iff.1 hi, if_true]
    split_ifs
''')
r('''  · split_ifs with hi'
''','''  · beta_reduce
    split_ifs with hi'
''')
r('''  have (k : ι) := perfectRing_quotient (hB k) (map_eq_span_p hI (B k))
''','''  have (k : ι) : IsReduced (𝕎 (B k) ⧸ I.map (algebraMap (𝕎 A) (𝕎 (B k)))) :=
    have := perfectRing_quotient (hB k) (map_eq_span_p hI (B k))
    isReduced_of_perfectRing_of_natCast_eq_zero (p := p)
      (natCast_quotient_eq_zero (map_eq_span_p hI (B k)))
''')
open(f,'w').write(s)
