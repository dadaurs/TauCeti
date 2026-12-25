s=open('Alg3.lean').read()
s=s.replace("RingHom.ker (q n) :=","RingHom.ker (q n).toRingHom :=")
a=s.index("  refine ⟨e, (LinearMap.inl A (L.K n)")
b=s.index("  apply hinj\n")
s=s[:a]+'''  let j : V ⊗[A] L.K n →ₗ[V] V ⊗[A] (L.quotCone I).K n :=
    (LinearMap.inl A (L.K n) ((L.quotShift I).K n)).baseChange V
  have hi₁ (a : V ⊗[A] L.K n) : π₁ n (j a) = a := by
    induction a with
    | tmul v x => rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  have hi₂ (a : V ⊗[A] L.K n) : π₂ n (j a) = 0 := by
    induction a with
    | tmul v x => exact tmul_zero _ _
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  refine ⟨e, j (u + y ^ p ^ e), ?_⟩
'''+s[b:]
s=s.replace('''    simpa using TensorProduct.quotTensorEquivQuotSMul_mk_tmul I (1 : A) x''','''    simp''')
open('Alg3.lean','w').write(s)
