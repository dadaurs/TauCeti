s=open('Alg3.lean').read()
s=s.replace("simp only [map_add, Prod.fst_add, ha, hb]","rw [map_add, Prod.fst_add, ha, hb]; exact (map_add (π₁ n) a b).symm")
s=s.replace("simp only [map_add, Prod.snd_add, ha, hb]","rw [map_add, Prod.snd_add, ha, hb]; exact (map_add (π₂ n) a b).symm")
s=s.replace('''    | tmul v x => simp [π₁]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hd₂''','''    | tmul v x =>
      obtain ⟨x, y⟩ := x
      exact congrArg (v ⊗ₜ[A] ·) (congrArg Prod.fst (cone_d L _ _ (L.quotMk_d I) n x y))
    | add a b ha hb => simp only [map_add, ha, hb]
  have hd₂''')
s=s.replace('''    | tmul v x => simp [π₁, π₂, q, tmul_sub]
''','''    | tmul v x =>
      obtain ⟨x, y⟩ := x
      exact (congrArg (v ⊗ₜ[A] ·) (congrArg Prod.snd (cone_d L _ _ (L.quotMk_d I) n x y))).trans
        (tmul_sub _ _ _)
''')
s=s.replace('''    | tmul v x => simp [q, quotMk_d]
''','''    | tmul v x => rfl
''')
open('Alg3.lean','w').write(s)
