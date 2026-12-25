D='/home/user/TauCeti/TauCeti/RingTheory/Filtration/DeterminantLine/Adic/'
def go(f,rs):
    s=open(D+f).read()
    for a,b in rs:
        assert s.count(a)==1,(f,a,s.count(a)); s=s.replace(a,b)
    open(D+f,'w').write(s)
go('BaseChange.lean',[
("public import TauCeti.RingTheory.Filtration.DeterminantLine.BaseChange\n",""),
("""the `I`-adic graded module of `M` (`Ideal.adicGradedBaseChangeEquiv`). For `I` maximal the same
holds for the determinants (`Ideal.adicDetBaseChangeEquiv`).
""","""the `I`-adic graded module of `M` (`Ideal.adicGradedBaseChangeEquiv`). For `I` maximal and `J ≠ A'`
the same holds for the determinants (`Ideal.adicDetBaseChangeEquiv`).
"""),
("""/-- **The determinant of the adic graded module commutes with flat base change.** This is
`LinearEquiv.detLineBaseChange` for `Ideal.adicGradedBaseChangeEquiv`, written as the base change of
the determinant line and the transport along the isomorphism; both are given by maps of exterior
algebras. -/
""","""/-- **The determinant of the adic graded module commutes with flat base change**: for `A'` flat over
`A`, `I` maximal, `J = I A' ≠ A'` and `M' ≃ A' ⊗[A] M`, the determinant of the `J`-adic graded module
of `M'` is the base change along `A ⧸ I → A' ⧸ J` of that of the `I`-adic graded module of `M`. -/
"""),
("""  detLineBaseChangeEquiv (A' ⧸ J) (I.AdicGraded M) ≪≫ₗ
    (adicGradedBaseChangeEquiv hJ e).detLineCongr
""","""  (adicGradedBaseChangeEquiv hJ e).detLineBaseChange
"""),
("""  let := Ideal.Quotient.field I
  simp [adicDetBaseChangeEquiv]
""","""  let := Ideal.Quotient.field I
  rw [adicDetBaseChangeEquiv]
  have hx : x ∈ Submodule.span (A ⧸ I) (Set.range (exteriorPower.ιMulti (A ⧸ I) _)) :=
    (exteriorPower.ιMulti_span (A ⧸ I) _ _).ge Submodule.mem_top
  induction hx using Submodule.span_induction generalizing r with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [LinearEquiv.coe_detLineBaseChange_tmul_of_coe_eq_ιMulti _ r rfl]
    simp [ExteriorAlgebra.map_apply_ιMulti, Function.comp_def]
  | zero => simp
  | add x y _ _ hx hy => simp [tmul_add, hx, hy]
  | smul t x _ hx => rw [← smul_tmul, hx, Submodule.coe_smul, smul_tmul]
"""),
("""/-- The determinant of the `I`-adic graded module of `M` embeds into that of the `J`-adic graded
module of the base change of `M`. -/
""","""/-- For `I` maximal and `J = I A' ≠ A'`, the determinant of the `I`-adic graded module of `M` embeds
into that of the `J`-adic graded module of the flat base change `M'` of `M`. For `J = A'` the target
is zero, while the determinant of the `I`-adic graded module of `M` is a line. -/
"""),
])
go('Quotient.lean',[
("import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant.ShortExact\n",""),
("""Let `P` be a submodule of a module `M` over a commutative ring `A`, and `I` an ideal of `A`. The
`I`-adic graded module of `M ⧸ P` is the quotient of that of `M` by the symbols of the elements of
`P` (`Ideal.adicGradedMap_surjective`, `Ideal.ker_adicGradedMap_mkQ`).
""","""Let `I` be an ideal of a commutative ring `A`. For a surjective linear map `f : M → M'` of
`A`-modules the `I`-adic graded module of `M'` is the quotient of that of `M` by the symbols of the
elements of `ker f` (`Ideal.adicGradedMap_surjective`, `Ideal.ker_adicGradedMap`). In particular
this describes the `I`-adic graded module of the quotient `M ⧸ P` by a submodule `P` of `M`.
"""),
("""* `Ideal.ker_adicGradedMap_mkQ`: the kernel of the map of `I`-adic graded modules for `M → M ⧸ P` is
  the span of the symbols of `P`.
""","""* `Ideal.ker_adicGradedMap`: the kernel of the map of `I`-adic graded modules induced by a
  surjective linear map `f` is the span of the symbols of `ker f`.
"""),
("""variable {A : Type*} [CommRing A] (I : Ideal A) {M : Type*} [AddCommGroup M] [Module A M]

/-- A surj""","""variable {A : Type*} [CommRing A] (I : Ideal A) {M : Type*} [AddCommGroup M] [Module A M]
  {M' : Type*} [AddCommGroup M'] [Module A M']

/-- A surj"""),
("""theorem adicGradedMap_surjective {M' : Type*} [AddCommGroup M'] [Module A M'] {f : M →ₗ[A] M'}
    (hf : Function.Surjective f) : Function.Surjective (I.adicGradedMap f) := by
""","""theorem adicGradedMap_surjective {f : M →ₗ[A] M'} (hf : Function.Surjective f) :
    Function.Surjective (I.adicGradedMap f) := by
"""),
("""/-- **The `I`-adic graded module of a quotient**: the kernel of the map induced by `M → M ⧸ P` is
the span of the symbols of `P`. -/
@[simp]
theorem ker_adicGradedMap_mkQ (P : Submodule A M) :
    (I.adicGradedMap P.mkQ).ker = I.adicSymbolSpan P := by
""","""/-- **The `I`-adic graded module of a quotient**: the kernel of the map of `I`-adic graded modules
induced by a surjective linear map `f` is the span of the symbols of the kernel of `f`. -/
theorem ker_adicGradedMap {f : M →ₗ[A] M'} (hf : Function.Surjective f) :
    (I.adicGradedMap f).ker = I.adicSymbolSpan f.ker := by
"""),
("""    have h : I.adicComponent (M ⧸ P) m
        (I.adicGradedMap P.mkQ (∑""","""    have h : I.adicComponent M' m
        (I.adicGradedMap f (∑"""),
("""    have hm : (I.stableFiltration (⊤ : Submodule A (M ⧸ P))).N (m + 1) =
        ((I.stableFiltration (⊤ : Submodule A M)).N (m + 1)).map P.mkQ := by
      simp [Submodule.map_smul'']
""","""    have hm : (I.stableFiltration (⊤ : Submodule A M')).N (m + 1) =
        ((I.stableFiltration (⊤ : Submodule A M)).N (m + 1)).map f := by
      simp [Submodule.map_smul'', LinearMap.range_eq_top.2 hf]
"""),
("    -- So `x m` lies in `P` modulo","    -- So `x m` lies in the kernel of `f` modulo"),
("((Submodule.Quotient.eq P).1 hxy.symm)","(LinearMap.sub_mem_ker_iff.2 hxy.symm)"),
("""    simp [(Submodule.Quotient.mk_eq_zero P).2 hx]
""","""    simp [LinearMap.mem_ker.1 hx]

/-- The kernel of the map of `I`-adic graded modules induced by `M → M ⧸ P` is the span of the
symbols of `P`. -/
@[simp]
theorem ker_adicGradedMap_mkQ (P : Submodule A M) :
    (I.adicGradedMap P.mkQ).ker = I.adicSymbolSpan P := by
  rw [I.ker_adicGradedMap P.mkQ_surjective, P.ker_mkQ]
"""),
])
