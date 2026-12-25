D='TauCeti/RingTheory/Filtration/DeterminantLine/Adic/'
def ed(f,rs):
    s=open(f).read()
    for a,b,n in rs:
        assert s.count(a)==n,(f,a,s.count(a)); s=s.replace(a,b)
    open(f,'w').write(s)
ed(D+'Graded.lean',[
("""For `I` maximal and `M` of finite length, `I.AdicGraded M` is a vector space over `A ⧸ I` whose
dimension is the length of `M`. Its determinant `I.AdicDet M` is a line that depends only on `M`.
""","""For `I` maximal and `M` of finite length with `I ^ n M = 0` for some `n`, `I.AdicGraded M` is a
vector space over `A ⧸ I` whose dimension is the length of `M`. Its determinant `I.AdicDet M` is a
line that depends only on `M`.
""",1),
("""  I.adicGradedMap_adicSymbol e.toLinearMap m x

""","""  I.adicGradedMap_adicSymbol e.toLinearMap m x

variable (M) in
/-- The identity induces the identity on `I`-adic graded modules. -/
@[simp]
theorem adicGradedCongr_refl : I.adicGradedCongr (.refl A M) = .refl (A ⧸ I) _ :=
  LinearEquiv.toLinearMap_injective (by simp)

/-- Isomorphisms of `I`-adic graded modules compose as the isomorphisms of modules inducing them. -/
@[simp]
theorem adicGradedCongr_trans (e : M ≃ₗ[A] M') (e' : M' ≃ₗ[A] M'') :
    I.adicGradedCongr e ≪≫ₗ I.adicGradedCongr e' = I.adicGradedCongr (e ≪≫ₗ e') :=
  LinearEquiv.toLinearMap_injective (by simp)

/-- The inverse of the isomorphism of `I`-adic graded modules induced by `e` is induced by
`e⁻¹`. -/
@[simp]
theorem adicGradedCongr_symm (e : M ≃ₗ[A] M') :
    (I.adicGradedCongr e).symm = I.adicGradedCongr e.symm :=
  (rfl)

""",1)])
ed(D+'Adapted.lean',[
("Adapted families exist (`Ideal.Filtration.nonempty_adaptedFamily`). For an adapted family the\n",
 "Adapted families exist (`Ideal.Filtration.nonempty_adaptedFamily`); this uses only `F.N 0 = M`, not\n`F.N h = 0`. For an adapted family the\n",1),
("""/-- If the symbols of the `y j ∈ F.N a` span those of `F.N a` modulo those of `F.N (a + 1)`, and
some `I ^ n M` vanishes, the classes of the `y j` span the graded piece `F.N a ⧸ F.N (a + 1)`. -/
""","""/-- If the symbols of the `y j ∈ F.N a` span those of `F.N a` modulo those of `F.N (a + 1)`, and
some `I ^ n M` is contained in `F.N (a + 1)`, the classes of the `y j` span the graded piece
`F.N a ⧸ F.N (a + 1)`. -/
""",1),
(".N n = ⊥) :\n    Submodule.span",".N n ≤ F.N (a + 1)) :\n    Submodule.span",1),
("""    obtain rfl : x = 0 := Subtype.ext <| (Submodule.mem_bot A).1 (hn ▸ hx)
    simp
""","""    rw [(Submodule.one_tmul_subquotient_mk_eq_zero_iff (F.smul_le a) x).2 (hn hx)]
    exact zero_mem _
""",1),
("""/-- If the filtration goes from `M` to zero in `h` steps, then `I ^ h M = 0`. -/
private theorem stableFiltration_top_N_eq_bot (h₀ : F.N 0 = ⊤) (hh : F.N h = ⊥) :
    (I.stableFiltration (⊤ : Submodule A M)).N h = ⊥ := by
  rw [stableFiltration_N, eq_bot_iff, ← h₀, ← hh]
  exact F.pow_smul_le h 0

/-- In each step there are elements, as many""","""/-- If the filtration begins with `M`, in each step there are elements, as many""",1),
(" (h₀ : F.N 0 = ⊤) (hh : F.N h = ⊥) (a : ℕ) :"," (h₀ : F.N 0 = ⊤) (a : ℕ) :",1),
("""  have hspan' := span_one""","""  -- As the filtration begins with `M`, its step `a + 1` contains `I ^ (a + 1) M`.
  have hI : (I.stableFiltration (⊤ : Submodule A M)).N (a + 1) ≤ F.N (a + 1) := by
    simpa [h₀] using F.pow_smul_le (a + 1) 0
  have hspan' := span_one""",1),
("?_ (stableFiltration_top_N_eq_bot h₀ hh)","?_ hI",1),
("""For `I` maximal, a filtration from `M` to `0` with finite
projective graded pieces has an adapted family. -/""","""For `I` maximal, a filtration with `F.N 0 = M` and finite
projective graded pieces has a family adapted to its first `h` steps. -/""",1),
("    (h₀ : F.N 0 = ⊤) (hh : F.N h = ⊥) : Nonempty","    (h₀ : F.N 0 = ⊤) : Nonempty",1),
("mkQ_adicSymbol h₀ hh\n","mkQ_adicSymbol h₀\n",1)])
s=open(D+'Basic.lean').read()
i=s.index("/-- The tensor product of nonzero elements of the determinants of the graded pieces is not zero"); j=s.index("/-- There is an isomorphism with the prescribed")
s=s[:i]+s[j:]
i=s.index("/-- Appending the next factor"); j=s.index("namespace AdaptedFamily",i); s=s[:i]+s[j:]
open(D+'Basic.lean','w').write(s)
ed(D+'Basic.lean',[
("import TauCeti.LinearAlgebra.Exact\n","import TauCeti.LinearAlgebra.Exact\nimport TauCeti.LinearAlgebra.PiTensorProduct.Dual\n",1),
("(tprod_ne_zero_of_forall_ne_zero (","(PiTensorProduct.tprod_ne_zero (",1),
("nonempty_adaptedFamily h₀ hh","nonempty_adaptedFamily h₀",1),
("nonempty_adaptedFamily hF₀ hFh","nonempty_adaptedFamily hF₀",1),
("nonempty_adaptedFamily hG₀ hGh","nonempty_adaptedFamily hG₀",1),
("ih (b.le_succ.trans hb) hI' hv, detLineSuccEquiv_tprod]","ih (b.le_succ.trans hb) hI' hv, ← LinearEquiv.eq_symm_apply]\n    exact (F.detLineSuccEquiv_symm_tprod b fun c ↦ x c).symm",1),
("rw [← detLineSuccEquiv_tprod, detLineRefine_succ_tmul,","rw [← (LinearEquiv.symm_apply_eq _).1 (F.detLineSuccEquiv_symm_tprod k fun i ↦ z i),\n      detLineRefine_succ_tmul,",1)])
W='TauCeti/LinearAlgebra/Matrix/Determinant/WeightTriangular.lean'
ed(W,[
("""Give the rows and the columns of a square matrix `M` weights `r i` and `c j` in a linearly ordered
group, and let `M i j = 0` unless `r i ≤ c j`. This is block triangularity, except that the rows and
the columns may have different weights. If `det M ≠ 0`, then `∑ i, r i ≤ ∑ j, c j`
(`Matrix.sum_le_sum_of_det_ne_zero`). If both sums agree, only the entries with `r i = c j`
contribute to the determinant (`Matrix.det_eq_det_ite_of_sum_eq`).
""","""Give the rows and the columns of a square matrix `M` weights `r i` and `c j` in a linearly ordered
commutative additive monoid, such as `ℕ`, and let `M i j = 0` unless `r i ≤ c j`. This is block
triangularity, except that the rows and the columns may have different weights. If `det M ≠ 0`, then
`∑ i, r i ≤ ∑ j, c j` (`Matrix.sum_le_sum_of_det_ne_zero`). If both sums agree and the monoid is
cancellative, only the entries with `r i = c j` contribute to the determinant
(`Matrix.det_eq_det_ite_of_sum_eq`).
""",1),
("  [IsOrderedCancelAddMonoid Γ] {M :","  {M :",1),
("theorem sum_le_sum_of_det_ne_zero (hM : ∀ i j, c j < r i → M i j = 0) (hdet : M.det ≠ 0) :\n    ∑",
 "theorem sum_le_sum_of_det_ne_zero [IsOrderedAddMonoid Γ] (hM : ∀ i j, c j < r i → M i j = 0)\n    (hdet : M.det ≠ 0) : ∑",1),
("theorem det_eq_det_ite_of_sum_eq (hM : ∀ i j, c j < r i → M i j = 0)\n    (hsum",
 "theorem det_eq_det_ite_of_sum_eq [IsOrderedCancelAddMonoid Γ]\n    (hM : ∀ i j, c j < r i → M i j = 0) (hsum",1)])
C='/tmp/claude-0/s/646376591868/scratchpad/paper/CHANGES.md'
ed(C,[("* `nonempty_adaptedFamily h₀ hh`: `F` implicit.\n","* `nonempty_adaptedFamily h₀`: `F` implicit, the condition `F.N h = ⊥` is not needed and was dropped.\n* `Ideal.adicGradedCongr_refl`, `_symm`, `_trans` are simp lemmas, so `adicDetCongr` simplifies through `LinearEquiv.detLineCongr_refl` etc.\n",1)])
