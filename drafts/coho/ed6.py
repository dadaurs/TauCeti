s=open('Alg3.lean').read()
a=s.index("    obtain ⟨e, he⟩ := exists_d_pow_eq_pow_of_isNilpotent"); b=s.index("  have : Subsingleton ((L.quotCone I).K 0) :=")
s=s[:a]+'''    have hdu : (L.baseChange V).d n u ∈ I.map (algebraMap A (V ⊗[A] L.K (n + 1))) := by
      rw [IsScalarTower.algebraMap_eq A V, ← Ideal.map_map] at hu ⊢
      exact (L.baseChange V).d_mem_idealK _ _ hu
    have hau : a (n + 1) (x - (L.baseChange V).d n u) = 0 := by
      have := hs n (a (n + 1) x)
      rw [← had, hdx, map_zero, map_zero, add_zero] at this
      rw [map_sub, had, hus, sub_eq_zero, this]
    obtain ⟨e, he⟩ := exists_d_pow_eq_pow_of_isNilpotent (L := L.baseChange V) hpV
      (hnil _ _ (sub_mem hx hdu) hau)
    exact ⟨e, u ^ p ^ e, Ideal.pow_mem_of_mem _ hu _ (pow_pos (Fact.out : p.Prime).pos _), he⟩
'''+s[b:]
open('Alg3.lean','w').write(s)
