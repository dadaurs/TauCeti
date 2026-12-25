s=open('Alg3.lean').read()
s=s.replace('''  · rw [hd₁, hi₁, map_add, hue, map_pow, (L.baseChange V).d_pow hpV]
''','''  · rw [hd₁, hi₁, map_add, hue, (L.baseChange V).d_pow hpV, map_pow]
''')
a=s.index("    have hmap (n) :"); b=s.index("    have hax :")
s=s[:a]+'''    have hmap (n) : (I.map (algebraMap A (V ⊗[A] L.K n))).map (a n).toRingHom =
        (I.map (algebraMap A V)).map (algebraMap V (S.K n)) := by
      rw [IsScalarTower.algebraMap_eq A V (V ⊗[A] L.K n), ← Ideal.map_map]
      refine (Ideal.map_map (algebraMap V (V ⊗[A] L.K n)) (a n).toRingHom).trans ?_
      congr 1
      exact (a n).comp_algebraMap
'''+s[b:]
s=s.replace("hmap _ ▸ Ideal.mem_map_of_mem _ hx","hmap _ ▸ Ideal.mem_map_of_mem (a (n + 1)).toRingHom hx")
s=s.replace("rw [← hmap, ← Ideal.map_coe, Ideal.mem_map_iff_of_surjective _ (ha n)] at hsx","rw [← hmap, Ideal.mem_map_iff_of_surjective (a n).toRingHom (ha n)] at hsx")
s=s.replace("obtain ⟨u, hu, hus⟩ := hsx","obtain ⟨u, hu, hus⟩ := hsx\n    change a n u = _ at hus")
s=s.replace("obtain ⟨m, hm⟩ := (hrad (n + 2)).ker_le' this\n","obtain ⟨m, hm⟩ := mem_pNilradical.mp ((hrad (n + 2)).ker_le' this)\n").replace("exact ⟨m, pow_eq_zero_of_le hle hm⟩\n  obtain ⟨l","exact ⟨m, hm⟩\n  obtain ⟨l")
a=s.index("  obtain ⟨e, u, hu, hue⟩ := h n (x ^ p ^ (l + m))"); b=s.index("  obtain ⟨y, hy⟩ := (hpow n (k")
s=s[:a]+'''  have hxI : x ^ p ^ (l + m) ∈ I.map (algebraMap A (L.K (n + 1))) :=
    Ideal.pow_mem_of_pow_mem _ hl (hle.trans (Nat.pow_le_pow_right hp0 (Nat.le_add_right l m)))
  obtain ⟨e, u, hu, hue⟩ := h n (x ^ p ^ (l + m)) hxI (by
    rw [L.d_pow hp, Nat.pow_add p l m, mul_comm, pow_mul, hm, zero_pow (pow_pos hp0 _).ne'])
'''+s[b:]
open('Alg3.lean','w').write(s)
