s=open('PLAN.rev3.md').read()
def rep(old,new):
    global s
    assert s.count(old)==1,(old[:80],s.count(old)); s=s.replace(old,new)
def sec(a,b,new):
    global s
    assert s.count(a)==1,(a,s.count(a)); i=s.index(a); j=s.index(b,i+len(a)); s=s[:i]+new.strip()+"\n\n"+s[j:]
# header
i=s.index("# Theorem 8.3"); j=s.index("What is new against revision 2:")
s='''# Theorem 8.3 of Bhatt–Scholze and coverage of the whole paper (revision 4)

Paper: B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, arXiv v3 (text
`scratchpad/roadmap/paper/bs17.txt`). Written 24 December 2026, for the branch `bs17/vdescent-sync` at
`6f0e7cf3146` (Tau Ceti main `f55e3bd6b47` merged, Lean 4.38.0-rc2). Revision 3 is `PLAN.rev3.md`.

Lean companions, checked with `paper/run.sh <file>`:

* `paper/Stmts83.lean`: definitions and statements of all units (1 780 lines, no error, `autoImplicit` off).
  Proofs are `sorry`, except the parts that test the interfaces, which are **proved** there from the statements of
  other units: the induction on types and Theorem 8.3 (P8c), and generation and separation of points (P7b).
* `paper/t4/CheckD2.lean`: the step of D2 that the third referee showed to be broken, proved from the statements of D1.
* `paper/Names83.lean`: `#check` of the library names on which the units rest. All resolve.

**Summary.** The route to 8.3 has 32 units, about 11 250 lines as listed in §4. The measured ratio of committed to
planned lines for P2–P4 is 1.4, so expect about 16 000 lines, up to 21 000 if APIs grow as in P1. No unit depends
on unfinished work of others; W3 becomes shorter if W2 lands first. Ten units can start today.

What is new against revision 3 (the mathematics is unchanged; statements and units are):

1. D1 is stated for **every** filtration of `M` with finite projective graded pieces that goes from `M` to `0`. The
   coarse filtration of D2 has ranks `1, …, 1, 2`, so it has no Demazure type.
2. D1 has the statements that D2 uses: values on adapted families, isomorphisms, flat base change, the quotient by a step,
   the common bottom step.
3. D2 is stated for an ideal `I = (p)` that is a variable. Revision 3 fixed the ideal `Ideal.span {p}`, but the base change of a
   filtration is one for `I.map _`, so the statement could not be applied to its own base changes.
4. N1 gives the pullback isomorphism, its values and its effect on sections, and tensor products and powers as data.
5. Base change is stated for `latticeReductionMk`, `modificationEquiv`, `demazureChainEquiv` and `wittDetLineMap`.
6. E1, P7 and P8 are divided; D1, D2 and N1b too.

'''+s[j:]
rep("What is new against revision 2:","What was new in revision 3 against revision 2:")
# 1.1
rep("gives the module `x ↦ Γ(Spec A, x^*E)` on it (`pointModuleFunctor`).","""gives the module `x ↦ Γ(Spec A, x^*E)` on it (`pointModuleFunctor`). For `a ∈ M_x` there is the power `pow a m` in the value of
`M^{⊗m}`, and for a section `s` the section `sectionPow s m`; pullback of modules and of sections commutes with them.""")
rep("by the canonical isomorphism of D2. This is BS 8.8 with its uniqueness.","""by the canonical isomorphism of D2. For `f : A → B` the transition map is the base change of the determinant line of any
filtration (`wittDetLineMap_restrict`). This is BS 8.8 with its uniqueness.""")
rep("compatible with all `A → B`. Hypotheses","compatible with all `A → B`, by\n`bijective_wittDetLineMap` and `wittDetLineMap_restrict`. Hypotheses")
# L
rep("(`modificationEquiv`). `demazureGraded μ i`","""(`modificationEquiv`). Both constructions commute with base change: the transition map of `Λ/pΛ` is the coordinatewise map
(`restrict_latticeReductionMk`), so it carries the class of `p^i e_j` to the class of `p^i e_j`, and the subspace of a
base-changed modification is the span of the image (`toSubmodule_modificationEquiv_map`, right exactness). The filtration of a
base-changed chain is the base change of its filtration (`map_baseChange_demazureChainEquiv_N`). `demazureGraded μ i`""")
# A3
rep("are free over `R`.)","""are free over `R`.)

*Uniqueness.* If `G` is a Demazure filtration of `Q`, of any type, then `Q/G_j` is again `p`-power torsion and `1`-fpd, so it embeds into
`∏ (Q/G_j)_{K_i}`. Hence `x ∈ G_j` iff `1 ⊗ x ∈ (G_j)_{K_i}` for all `i` (`mem_demazureFiltration_N_iff_forall_fractionRing`). In
particular two steps, of filtrations of different types, are equal if they are equal over all `K_i`. D2 uses this form.""")
# D1, D2
sec("### D1. The determinant line over a field, with signs","### R2, D3. The line on lattices",'''### D1a, D1b. The determinant line over a field, with signs

Let `I` be a maximal ideal of a ring `A`, `K = A/I`, and `F` an `I`-filtration of `M` with finite-dimensional graded pieces, `F_0 = M` and
`F_h = 0`. **No condition on the ranks is made.** Let `V = gr_I M` (the associated graded module of the `I`-adic filtration), a
`K`-space of dimension `d = length M`.

**κ (D1a).** A family *adapted* to `F` consists of `y_{a,j} ∈ F_a`, `a < h`, `j < dim F_a/F_{a+1}`, and degrees `m(a,j)` with `y_{a,j} ∈ I^{m(a,j)}M`,
such that the symbols `σ(y_{a,j}) ∈ I^mM/I^{m+1}M` are linearly independent in `V` (`Filtration.AdaptedFamily`). There are `d` symbols, so they
are a basis. Let `V_a := ⊕_m (F_a ∩ I^mM)/(F_a ∩ I^{m+1}M) ⊆ V`, of dimension `length F_a`. The symbols with index `≥ a` lie in `V_a` and are
as many as `dim V_a`, so they are a basis of it, and the classes of the `y_{a,j}` are a basis of `F_a/F_{a+1}`. Adapted families exist. Then

`κ_F : ⊗_a det(F_a/F_{a+1}) ≅ ⋀^d V`, `⊗_a (∧_j [y_{a,j}]) ↦ ∏_{a = h−1, …, 0} ∧_j σ(y_{a,j})`

is well defined. *Proof.* By the modular law `V_a/V_{a+1} = gr(F_a/F_{a+1})`, where `P = F_a/F_{a+1}` carries the images `P^m` of
`F_a ∩ I^mM`. For a filtered vector space `P`, `∧ x_j ↦ ∧ σ(x_j)` on bases adapted to `P^•` defines an isomorphism `det P ≅ det gr P`: the
matrix between two adapted bases is block triangular, with the matrix between the symbols on the diagonal blocks. Compose
with `⊗ det(V_a/V_{a+1}) ≅ det V`, bottom step first (`coe_detSubquotientEquiv_tmul`). ∎ The Lean statement
`coe_detLineAdicEquiv_tprod` is this formula in the exterior algebra; with `nonempty_adaptedFamily` it determines `κ`.

**Order and signs.** The library lists the steps of `detLine` from the quotient to the bottom and moves the
bottom factor past the others without a sign (`detLineSuccEquiv`, `detLineExtend`), while in `det` the submodule
comes first (`u ⊗ v ↦ u ∧ ṽ`). `κ` uses the same two conventions, so it is compatible with `detLineRefineOfEqZero`
as it stands. The Koszul sign needed when two filtrations are compared is supplied by `⋀^d V`.

**Refinement (D1a).** If `F_i = G_{s(i)}`, then `κ_G ∘ refine = κ_F`. *Proof.* Choose a family adapted to `G` and group it; it is adapted to `F`, and
both sides are the product of the symbols in the same order. ∎ (`detLineAdicEquiv_refine`, for arbitrary `F`, `G`.)

**Isomorphisms and base change.** `κ` is natural for isomorphisms `M ≅ M'` (`detLineAdicEquiv_congr`, D1a). For `A → A'` flat with `J = IA'` maximal,
`gr_J(A' ⊗ M) = A' ⊗ gr_I M`, an adapted family stays adapted, and there is an injective semilinear map `β : det gr_I M → det gr_J(A' ⊗ M)` with
`κ_{F_{A'}}(1 ⊗ x) = β(κ_F(x))` for all `F` (`detLineAdicEquiv_baseChange`, D1b). It applies to `W(K) → W(K')`, which is flat.

**Quotient and common bottom step (D1b).** `F/P` is the filtration of `M/P` by the images. If `P = F_h`, its first `h` graded pieces are those of
`F` and the others vanish (`hasFiniteProjectiveGradedPieces_quotient`, `detLineQuotientEquiv`). Let `F_h = G_k = P` and `F_{h+1} = G_{k+1} = 0`. If
`κ_{F/P}(x) = κ_{G/P}(y)`, then `κ_F(x ⊗ u) = κ_G(y ⊗ u)` for `u ∈ det P` (`detLineAdicEquiv_detLineSuccEquiv_eq`). *Proof.* `gr(M/P) = V/V_P`, and
`κ_F(x ⊗ u) = σ_P(u) ∧ (lift of κ_{F/P}(x))`, where `σ_P : det P ≅ det V_P` depends only on `P ⊆ M`. ∎

For a Demazure filtration `κ` is the special case `h = sup μ`, which is how `DemazureFiltration.detLineAdicEquiv` is defined.

### D2a, D2b. Canonical isomorphisms over a ring

Let `I = (p) ⊆ W(A)`. The ideal is a variable with the hypothesis `I = Ideal.span {p}`, because base change replaces it by `I.map _`. For
Demazure filtrations `F, G` for `I`, of any types, of the same `W(A)`-module `Q`, an isomorphism `e : detLine F ≅ detLine G` is
*canonical* if `κ_G ∘ e = κ_F` at every map to a perfect field.

**D2a (formal properties).**
1. *Unique*, since `A` is reduced (`IsCanonicalDetLineEquiv.eq`).
2. *Base change* along `A → B` of a canonical isomorphism is canonical: a map `B → K` gives `A → K`, and `(Q_B)_K ≅ Q_K` (`detLineAdicEquiv_congr`).
3. *Common coarsening.* Let `H` be a filtration of `Q`, of no particular type, with projective graded pieces and `H_i = F_{s(i)} = G_{t(i)}`. Then
   `detLine F ≅ detLine H ≅ detLine G` is canonical. This is proved in `CheckD2.lean` from `detLineAdicEquiv_refine`,
   `detLineRefineOfEqZero_baseChange` and `Ideal.Filtration.lTensor_subtype_N_injective`.
4. *Local for the v-topology.* If `A → B_k` is a finite family, jointly a v-cover, and canonical isomorphisms exist over every `B_k`, one exists over
   `A`. The two base changes to `B_k ⊗_A B_l`, which is perfect, are canonical by 2, hence equal by 1; `e` and its inverse descend
   (`existsUnique_mk_flip_one_comp_eq`). The result is canonical: each `A → K` extends to `B_k → K'` for some `k` and some perfect `K' ⊇ K`, there
   `κ_G(e x) = κ_F(x)`, and `β` is injective (`detLineAdicEquiv_baseChange`).

**D2b (existence).** By 4 and R1 let `A = ∏ V_i`; let `d = ∑ μ = ∑ ν` (if `A = 0`, nothing to do).
*Reduction to complete flags* (type `fun _ : Unit ↦ d`). Refine each `F_{K_i}` to a complete flag and saturate by A3. The step number
`∑_{j<i} n_μ(j)` does not depend on the index, and `F` is a coarsening of the saturated flag by the uniqueness in A3. Use 3 with `H = F`. The same for `G`.
*Induction on `d`* for flags `F, G` with bottom lines `ℓ, ℓ'`. Write `A = A_1 × A_2` according to `ℓ_{K_i} = ℓ'_{K_i}` or not. By 4 for the family
`A → A_1, A_2` treat the factors separately.
*Equal:* then `ℓ = ℓ'` by A3. Use induction for `Q/ℓ` and tensor with `ℓ`; canonical by the common bottom step.
*Different:* `P_i := ℓ_{K_i} + ℓ'_{K_i}` has length 2 and is killed by `p`. Choose a complete flag of `Q_{K_i}/P_i`. It gives complete flags
`F'_i = (c, P_i, ℓ)` and `G'_i = (c, P_i, ℓ')` of `Q_{K_i}`, of type `fun _ ↦ d`. **Saturate these two by A3**, which only produces filtrations with a
Demazure type, to flags `F', G'` of `Q`. By the uniqueness in A3 they agree in the steps `0, …, d−2`. **Define `H` as the common coarsening** that omits
the step `d−1`: its graded pieces have ranks `1, …, 1, 2`, it is `I`-stable since `P := F'_{d−2}` embeds into `∏ P_i` and so `pP = 0`, and its graded
pieces are projective (`HasFiniteProjectiveGradedPieces.of_refinement`). By 3, `detLine F' ≅ detLine G'` canonically. `F` and `F'` have the same bottom
line, by A3, and so have `G` and `G'`; the case *Equal* gives `detLine F ≅ detLine F'` and `detLine G' ≅ detLine G`. Compose. ∎

Canonicity is checked at all fields over `A`, not only at the `K_i`. At points where `ℓ` and `ℓ'` become equal nothing changes in the
argument. For `d ≤ 1` there is one flag.
''')
# D3
rep("holds by construction (BS 8.8; also 6.11 for affine test schemes).","""holds by construction (BS 8.8; also 6.11 for affine test schemes).
*Base change.* For a chain the transition map of `M` is by definition the base change of `detLine`; for another filtration `F` of `W(A)ⁿ/Λ` compare with a
chain on a v-cover through the canonical isomorphism, which commutes with base change (D2a.2). This gives `wittDetLineMap_restrict`, along
the isomorphism `W(B) ⊗ W(A)ⁿ/Λ ≅ W(B)ⁿ/Λ_B` (`IsRelQuotientBaseChange`).""")
# E1
rep("### E1. Chains exist locally; natural functions are constant\n\n**Existence.**","### E1a. Chains exist locally\n\n")
rep("**Constancy (BS 7.13–7.14 in degree 0).** Let","### E1b. Natural functions on chains are constant (BS 7.13–7.14 in degree 0)\n\nLet")
rep("agree over `K[t^{±1/p^∞}]`. So","agree over `K[t^{±1/p^∞}]` (`toSubmodule_modificationEquiv_map`). So")
rep("reduced it suffices to\n   treat" if "reduced it suffices to\n   treat" in s else "Such chains exist on a v-cover, and","Such chains exist on a v-cover (E1a), and")
# N1
sec("### N1. Bundles on perfect schemes and modules on their points","### G1, G2, G3. The resolution is projective",'''### N1a, N1b, N1c. Bundles on perfect schemes and modules on their points

Write `PM(E)` for the module `x ↦ Γ(Spec A, x^*E)` on `perfectPoints p Y`.

**N1a.** Let `Y` be perfect. `Γ(Y, E)` is the set of sections of `PM(E)`, and the value of the section of `s` at `x` is the pullback `x^*s`
(`eval_pointModuleSectionsEquiv_symm`). `PM` is fully faithful on quasi-coherent modules, and morphisms `Y → Z` are the maps
`perfectPoints Y → perfectPoints Z`. *Proof.* A section of `PM(E)` is its values at the affine opens `U` of `Y` (`Γ(Y,U)` is perfect), and the value at
any `x : Spec A → Y` is determined by locality on `Spec A`. The same for morphisms and for maps to `Z`. ∎
*Pullback.* For `g : Y' → Y` there is an isomorphism `perfectPoints(g)^* PM(E) ≅ PM(g^*E)`, natural in `E`, whose value at `y : Spec A → Y'` is
`(g ∘ y)^*E ≅ y^*g^*E` (`pullbackComp`). It carries the section `s` to `g^*s`. No perfectness is needed for the isomorphism; the proof is
`bigSectionsRestrict_comp` and the coherence of `pullbackComp`.

**N1b.** Every vector bundle on `perfectPoints p Y` is `PM(E)` for a vector bundle `E`. *Proof.* The values `M_U` at the affine opens, with
`M_V = M_U ⊗ Γ(V)`, glue (`ModulesGlueData.ofPullback` over the affine opens, `restrictGluedIso`). ∎

**N1c.** For quasi-coherent `E`, `E'` there is a natural isomorphism `PM(E ⊗ E') ≅ PM(E) ⊗ PM(E')`: pullback is monoidal, and
`Γ(Spec A, –)` is monoidal on quasi-coherent modules. Iterating it gives `τ_m : PM(E^m) ≅ PM(E)^m`, with
1. `τ_m` is natural in `E`;
2. for `a ∈ Γ(Spec A, x^*E)`, `τ_m` carries `a^m ∈ Γ(x^*E^m)` to the power `pow a m`; so for a section `s` it carries `s^m` (`tensorPowSection`) to the
   `m`-th power of the section of `PM(E)`;
3. `τ_m` commutes with the pullback isomorphisms of N1a, for all `g`;
4. `τ_{mk}` and `τ_k ∘ τ_m^k` agree under `(E^m)^k ≅ E^{mk}` (`tensorPowMulIso`), on both sides.
All follow by induction on the exponent from the monoidal coherence of `E ↦ PM(E)`; the recursion of `tensorPow` and
`tensorPowSection` is the same. For exterior powers `Nonempty` is enough (G2 uses only the class of the determinant).
''')
# G2: naturality citation
rep("and `x₀^*𝓥₀ = x^*𝓥 = M_x`. So","and `x₀^*𝓥₀ = x^*q_m^*𝓥₀ = x^*𝓥 = M_x`, naturally (`pointModuleFunctorPullbackIso`). So")
rep("Apply G2 to `M = c_{h−1}/p` (L2). `T_0` is a point. ∎","Apply G2 to `M = c_{h−1}/p` (L2). The old `P_i` are\npulled back along `g`, and represent `det(c_i/c_{i+1})` on the new model by `pointModuleFunctorPullbackIso`. `T_0` is a point. ∎")
rep("so the vectors `p^ie_j` are sections of `demazureGraded μ i`; let","so the vectors `p^ie_j` are sections of `demazureGraded μ i`\n(`restrict_latticeReductionMk`: they are preserved by the transition maps); let")
rep("Also: sections of powers of an ample `L` on any `Y` separate the","Also: sections of powers of an ample `L` on any `Y` generate `L` at the `K`-points and separate the")
# P7
i=s.index("**P7a.** *`L̃` is semiample.*"); j=s.index("**P7b (uniform degree).**")
s=s[:i]+'''**P7a, semiampleness.** The `v` show that the augmented base locus of `L̃` lies in `B`. On perfect rings `ψ` maps `B` to `Gr_S`, so
there is `β : B^perf → X_S^perf` (N1a) with `perfectPoints(β) = ψ` on `B`. Let `i : B^perf → X̃^perf`. The isomorphisms `θ_S : PM(L_S) ≅ D` on `Gr_S` and
`θ : PM(L̃) ≅ ψ^*D` give `PM(β^*L_S) ≅ β^*PM(L_S) ≅ D|_B ≅ i^*PM(L̃) ≅ PM(i^*L̃)`, hence by full faithfulness `γ : β^*L_S ≅ i^*L̃` **with `PM(γ)` equal to this
composite**. `L_S` is ample, so `i^*L̃` is semiample. Use P6.

*Sections of `D^m` over `Gr_{S∪{μ}}`*, from P5 (if `ψc ∈ Gr_S`, then `c` lies in `B`, since `μ` is not below `S`):

(E) For a section `t` of `D^m` over `Gr_S`, `m ≥ 1`, and all large `e` there is a section `w` of `D^{mp^e}` over `Gr_{S∪{μ}}` with `w(Λ) = t(Λ)^{p^e}` for all
`Λ ∈ Gr_S(A)`, all `A` (under `(D^m)^{p^e} ≅ D^{mp^e}`). *Proof.* `t` is a section `t̃` of `L_S^m` through `τ_m` and `θ_S^m`. By P6 there is
`T ∈ Γ(X̃^perf, (L̃^m)^{p^e})` with `i^*T = (γ^m(β^*t̃))^{p^e}`. Let `s` be the section of `ψ^*D^{mp^e}` that `T` defines through `τ`, `θ` and `tensorPowMulIso`. Let
`c ∈ T_μ(A)` with `ψc = Λ ∈ Gr_S(A)`; `c` factors through `b : Spec A → B^perf`, since `A` is reduced. The value of `s` at `c` is the image of `b^*(i^*T)` (N1a, sections),
which is the `p^e`-th power of the image of `b^*(γ^m(β^*t̃))` (N1c.2, 3, 4), and this image is `t(Λ)` by N1c.1 for `γ` and the choice of `γ`. So
`s(c) = t(Λ)^{p^e}`, and P5 applies to `s` and the section `Λ ↦ t(Λ)^{p^e}`. ∎ No unit is left undetermined, because every isomorphism is one of the
data of N1; with unspecified isomorphisms the two sections would differ by a unit of `B^perf`.

(V) For `v` as above, `j ≥ 1` and `b ∈ Γ(a^j)`: the section `v^jb` of `L̃^{jN}` on `T_μ`, and zero on `Gr_S`. Consequences: at a point `Λ` of exact type some section `w` over
`Gr_{S∪{μ}}` has `w(Λ) ≠ 0` and `w|_{Gr_S} = 0`; two points `Λ ≠ Λ'` of exact type are separated. *Proof.* Lift them to `z ≠ z'` and take `v(z) ≠ 0`. First claim:
`b(z) ≠ 0`. Second: if `v(z') ≠ 0`, take `v^jb, v^jb'` with `b, b'` separating `z ≠ z'`. If `v(z') = 0`, take `w = v^jb` with `w(Λ) ≠ 0 = w(Λ')`, a section that is nonzero at `Λ'` by the first
claim, and raise both to a common degree. ∎

**P7b. Generation and separation.** (Proved in `Stmts83.lean` from P7a, P6, N1c, R0.) A point of `Gr_{S∪{μ}}` over a field lies in `Gr_S` or has exact type `μ`
(`mem_or_hasExactType`: its type `ν` is below `S`, or `ν ≤ μ ≤ ν`).
*Generation at `Λ`.* If `Λ ∈ Gr_S`, take `t` with `t(Λ) ≠ 0` (P6) and use (E). If not, use (V).
*Separation of `Λ ≠ Λ'`.* Both in `Gr_S`: sections `t, t'` separate them (P6), and so do `t^{p^e}, t'^{p^e}`, as Frobenius is injective on `K`. One in `Gr_S`: a section of (V) vanishes there
and not at the other point; take one that does not vanish at the first point, both raised to a common degree. Both of exact type: (V). ∎

'''+s[j:]
rep("**P7b (uniform degree).**","**P7c (uniform degree).**")
rep("By P7a it is the set of pairs with the same lattice.","By P7b it is the set of pairs with the same lattice.")
rep("*Proof.* Take `u_i` from P7b and `Φ` from P8a for `S'`.","*Proof.* Take `u_i` from P7c and `Φ` from P8a for `S'`.")
rep("then `Λ_K = Λ'_K` for all fields by P7b, so","then `Λ_K = Λ'_K` for all fields by P7c, so")
rep("use\n`projectiveMap` for the invertible module `D^m_Λ` on `Spec A`; it is natural (`comp_projectiveMap`). ∎" if "use\n`projectiveMap`" in s else "`projectiveMap` for the invertible module `D^m_Λ` on `Spec A`; it is natural (`comp_projectiveMap`). ∎","`projectiveMap` for the invertible module `D^m_Λ` on `Spec A`; it is natural (`comp_projectiveMap`). The isomorphism with\n`PM(O(1))` at `Λ` is `projectiveMapPullbackTwistingSheafIso`, natural by `pointModuleFunctorPullbackIso`. ∎")
rep("and `L^m ≅ O(1)|_{X^perf}` is ample. ∎","and `L^m ≅ O(1)|_{X^perf}`, by `τ_m`, the pullback\n   isomorphism for `X^perf → ℙ` and full faithfulness; so `L` is ample. ∎")
rep("**Induction (proved in Lean from the above).**","**P8c. Induction (proved in Lean from P8b and the case `S = ∅`).**")
rep("**P8b.** `Gr_S` has an ample model, `S' = S ∪ {μ}` does.","**P8b.** If `Gr_S` has an ample model, so has `Gr_{S'}`, `S' = S ∪ {μ}`.")
# answers
rep("## 3. Answers to the open points of the referee reports\n","""## 3. Answers to the referee reports

**Third report.** All seven points are accepted; none was wrong.

| point | answer |
|---|---|
| 1. D1 only for Demazure filtrations | D1a is stated for all filtrations from `M` to `0`; D2 says that `H` is a coarsening of two A3 saturations. Tested: `CheckD2.lean` proves the comparison through `H` |
| 2. properties of `κ` without statement | `coe_detLineAdicEquiv_tprod`, `detLineAdicEquiv_congr`, `detLineAdicEquiv_baseChange`, `Filtration.quotient`, `detLineAdicEquiv_detLineSuccEquiv_eq` (D1a, D1b) |
| 3. pullback and values of sections | `pointModuleFunctorPullbackIso` (natural), `appAt_…_hom`, `appAt_…_hom_eval`, `eval_pointModuleSectionsEquiv_symm` (N1a) |
| 4. tensor powers only `Nonempty` | `pointModuleTensorIso`, `pointModuleTensorPowIso` as data with four compatibilities (N1c); `PointModule.pow` and `pullbackTensorPowIso` (R0). (E) is now a statement (P7a) with its proof in §2 |
| 5. `latticeReductionMk` not natural | `restrict_latticeReductionMk`, and also `toSubmodule_modificationEquiv_map` (L2), used in E1b |
| 6. `wittDetLineMap` and base change | `wittDetLineMap_restrict` (D3), with `IsRelQuotientBaseChange` and `map_baseChange_demazureChainEquiv_N` (L1) |
| 7. divide E1 | E1a, E1b; D3 needs E1a only |
| remarks: uniqueness in A3; size of P7a, P8b | uniqueness is stated, for steps of filtrations of any types; P7a/P7b/P7c, P8b/P8c |

Found while testing, not in the report: the fixed ideal in D2 (now a variable); pullback of sections along a map of functors
(`pullbackSection`); powers of a line are lines; generation, not only separation, for ample bundles (`exists_section_ne_zero_of_isAmple`); the dichotomy
`mem_or_hasExactType`; bundles on `Y` give vector bundles on `perfectPoints Y`.

**Earlier reports.**
""")
rep("| uniform `m` (1) | P7b, by","| uniform `m` (1) | P7c, by"); rep("because it is some `T_m` (P7b)","because it is some `T_m` (P7c)")
rep("B.1 and B.2 are the refinement lemma of D1 |","B.1 and B.2 are the refinement lemma of D1a |")
# units
a=s.index("| R0 | `PointModule`"); b=s.index("**Basis of the sizes.**")
units=[
("R0","`PointModule`, `restrict`, `IsVectorBundle`, `pullback`, elements determined at fields, descent of elements; powers of elements and sections","`RingTheory/Perfect/PointModule/{Basic,Pow,VCover}.lean`","—",400),
("R1","`exists_isVCover_pi_valuationRing`","`RingTheory/RingHom/VCover/ValuationRing.lean`","—",200),
("L0","`wittTypeSubfunctor`, `TypeLE`, `lowerTypes`, invariance of types, descent of membership","`WG/TypeUnion.lean`","—",250),
("L1","`IsModification`, `IsDemazureChain`, `demazureResolution`, `demazureChainEquiv` and its base change","`WG/Resolution/{Basic,Filtration}.lean`","— (L0 for one lemma)",400),
("L2","`latticeReduction`, `restrict_latticeReductionMk`, `modificationEquiv` and its base change, `demazureGraded`","`WG/Resolution/{Reduction,Graded}.lean`","R0, L1",400),
("A3","`existsUnique_demazureFiltration_pi_valuationRing`, `mem_demazureFiltration_N_iff_forall_fractionRing`","`RingTheory/WittVector/DemazureFiltration/ValuationRing.lean`","—",450),
("A4","`nonempty_demazureFiltration_sub_one_iff`","`RingTheory/Filtration/Demazure/Incidence.lean`","—",250),
("A5","`exists_pencil`","`LinearAlgebra/FiniteDimensional/Pencil.lean`","—",250),
("D1a","`Filtration.AdaptedFamily`, `detLineAdicEquiv`, its values, refinement, isomorphisms","`RingTheory/Filtration/DeterminantLine/Adic/{Adapted,Basic}.lean`","—",500),
("D1b","flat base change; `Filtration.quotient`, common bottom step","`RingTheory/Filtration/{Quotient,DeterminantLine/Adic/BaseChange,DeterminantLine/Adic/Quotient}.lean`","D1a",350),
("D2a","`IsCanonicalDetLineEquiv`: uniqueness, base change, common coarsening (proved in `CheckD2.lean`), descent","`RingTheory/WittVector/DeterminantLine/Canonical.lean`","D1b",300),
("D2b","`existsUnique_isCanonicalDetLineEquiv`","`RingTheory/WittVector/DeterminantLine/Existence.lean`","D2a, A3, R1",350),
("R2","`IsVLocallySurjective`, `PointModule.exists_descent`","`AlgebraicGeometry/Descent/Perfection/PointModule.lean`","R0, N1b",350),
("D3","`wittDetLine`, `wittDetLineMap`, `wittDetLineMap_restrict`, `nonempty_pullback_wittDetLine_iso`","`WG/DeterminantLine/{Basic,Resolution}.lean`","D2b, R2, L2, E1a",550),
("W3","`existsUnique_perfectWittLatticeFunctor_map_eq_of_isVCover`","`WG/VDescent.lean`","W2, or R2 (+150 lines)",250),
("E1a","`exists_isVCover_and_isDemazureChain`","`WG/Resolution/Local.lean`","L1, A3, R1",250),
("E1b","`natural_function_on_chains_eq`","`WG/Resolution/NaturalFunction.lean`","E1a, R0, L2, A4, A5",400),
("N1a","`perfectPoints`, `pointModuleFunctor`, sections and their values, pullback, full faithfulness, morphisms","`AlgebraicGeometry/Frobenius/Perfect/PointModule/{Basic,Pullback}.lean`","R0",450),
("N1b","`exists_pointModuleFunctor_iso`, `isVectorBundle_pointModuleFunctor`","`AlgebraicGeometry/Frobenius/Perfect/PointModule/Gluing.lean`","N1a",250),
("N1c","`pointModuleTensorIso`, `pointModuleTensorPowIso` with values, pullback, products of exponents; exterior powers","`AlgebraicGeometry/Frobenius/Perfect/PointModule/{Tensor,TensorPow}.lean`","N1a",300),
("G1","`isRelativelyAmple_grassmannianDetClass`","`AlgebraicGeometry/Grassmannian/Relative/Ample.lean`","—",250),
("G2","`exists_projective_model_of_quotients`","`AlgebraicGeometry/Grassmannian/Perfect/{Functor,Projective}.lean`","N1b, N1c, G1",550),
("G3","`exists_projective_model_demazureResolution`","`WG/Resolution/Projective.lean`","G2, L2",450),
("G4","`HasExactType`, `exists_section_demazureGradedDet`, `eq_of_hasExactType`","`WG/Resolution/PluckerSections.lean`","L2",250),
("P5","`schubertDetPow`, `existsUnique_section_insert`","`WG/Sections/Gluing.lean`","D3, E1b, L0",400),
("P6","base locus theorems on perfections; generation and separation by ample bundles","`LineBundle/Perfection/{AugmentedBaseLocus,Separation}.lean`","N1a for the second file",350),
("P7a","`HasAmpleModel`, semiampleness, the sections (E) and (V)","`WG/Sections/{Model,Extension,Vanishing}.lean`","P5, P6, G3, G4, N1b, N1c",450),
("P7b","`mem_or_hasExactType`, `exists_section_ne_zero`, `exists_sections_separating`","`WG/Sections/Separation.lean`","P7a",250),
("P7c","`exists_finite_family_separating`","`WG/Sections/Finite.lean`","P7b",350),
("P8a","`exists_hom_perfectPoints_projectiveSpace`","`WG/Projective/Map.lean`","N1a, D3, L0",400),
("P8b","`HasAmpleModel.insert`","`WG/Projective/Step.lean`","P7c, P8a, W3, N1b, N1c",400),
("P8c","`hasAmpleModel_empty`, `hasAmpleModel_of_finite`, Theorem 8.3","`WG/Projective/Basic.lean`","P8b",250),
]
tab="".join("| %s | %s | %s | %s | %d |\n"%u for u in units)
s=s[:a]+tab+'''
32 units, 11 250 lines. The longest chain is R0 → N1a → N1b → R2 → D3 → P5 → P7a → P7b → P7c → P8b → P8c, 11 units; P7b and P8c are
short, as their proofs exist in `Stmts83.lean`.

**In parallel.**
* *Now (10 units):* R0, R1, L0, L1, A3, A4, A5, D1a, G1, and the first file of P6.
* *After R0 and L1:* N1a, L2. *After D1a:* D1b, D2a, and with A3, R1: D2b. *After L1, A3, R1:* E1a.
* *After N1a:* N1b, N1c, the second file of P6. *After L2:* G4; with E1a, A4, A5: E1b.
* *After N1b, N1c:* R2, G2; then G3, W3 (or earlier from W2). *After D2b, R2, L2, E1a:* D3.
* *After D3:* P5 and P8a in parallel; then P7a, P7b, P7c, P8b, P8c.
E1b, A4, A5 are needed only from P5 on, so they are not on the way to D3 and P8a. Three lanes keep busy until D3: (R0, N1a, N1b, N1c, R2, G1, G2, G3),
(R1, A3, D1a, D1b, D2a, D2b), (L1, L2, E1a, A4, A5, E1b, G4). The last five units are sequential.

'''+s[b:]
rep("The least certain sizes are N1b\n(gluing), D1, E1 and P7a.","The least certain sizes are N1b\n(gluing), D1a, E1b and P7a. The proof of the coarsening step of D2a took about 110 lines, that of P7b 260 lines, both against statements only.")
rep("* `F.map (𝟙 A) x = y` with","""* The value of a section of `(pullback η).obj M` at `x` lies in `M.value (η x)` only after unfolding `pullback`. `rw` then fails with 'not
  type-correct under the `implicit` transparency level'. State lemmas for variable `F`, `G`, `η` and use them with `exact` or `Eq.trans`, giving
  `(M := …) (x := …)` explicitly, as in the proof of P7b.
* Do not put `▸` or an existential over an isomorphism of determinant lines into a proof about base change; both ran into the heartbeat limit. A named definition
  (`refineTo` in `CheckD2.lean`) and `subst` in a lemma with a variable index work.
* `F.map (𝟙 A) x = y` with""")
# coverage
rep("| 3.10–3.15 perfectly finitely presented maps, models | done; the files of X3 are built and wait to be committed | — | — |","| 3.10–3.15 perfectly finitely presented maps, models | done (X3 committed) | — | — |")
rep("comparison with the site of schemes over `𝔽_p` (K6, drafts compile) | 700, 1 |","comparison with the site of schemes over `𝔽_p` (K6: all drafts compile, not in the tree) | 700, 1 |")
rep("partly done: exactness for cones and ideals, Čech complexes as algebra complexes | the triangle on the v-site and its naturality (E units) | 1 500, 4 |","partly done: exactness for cones and ideals, Čech complexes as algebra complexes, lifting along the square; the long exact sequence is drafted (E5) | the affine case and the triangle, on the v-site too, with naturality | 1 200, 3 |")
rep("| 3 000, 8 (in the route) |","| 3 300, 9 (in the route) |"); rep("| 2 900, 7 (in the route) |","| 3 450, 9 (in the route) |"); rep("| 4 150, 11 (in the route) |","| 4 500, 14 (in the route) |")
rep("L1, L2, N1, G1–G4; smoothness +150","L1, L2, N1a–c, G1–G4; smoothness +150")
rep("R0, R1, A3, D1–D3, R2 |","R0, R1, A3, D1a–D3, R2 |"); rep("L0, A4, A5, W3, E1, P5–P8 |","L0, A4, A5, W3, E1a, E1b, P5–P8c |")
rep("not started; the case of 8.3 is E1 |","not started; the case of 8.3 is E1b |"); rep("`H⁰` in E1 |","`H⁰` in E1b |")
rep("partly done: tensor powers of the fibre (D1, draft built)","partly done: tensor powers of the fibre (D1 of `qt/PLAN.md`, committed)")
rep("**Totals.** Route to 8.3: 10 050 raw lines, 26 units (rows 8.4–8.9, 8.8 and 8.3: 3 000 + 2 900 + 4 150).","Remarks 4.3, 7.12, 9.3, 11.3–11.5 and 11.13 are comments without a claim to prove, so they have no row. 10.6 has one because it lists questions.\n\n**Totals.** Route to 8.3: 11 250 raw lines, 32 units (rows 8.4–8.9, 8.8 and 8.3: 3 300 + 3 450 + 4 500).")
rep("about\n14 000 lines and the rest" if "about\n14 000 lines and the rest" in s else "14 000 lines and the rest","16 000 lines and the rest")
rep("* **P7a** is the largest consumer: it needs G3, G4, P5, P6 in exactly the forms of `Stmts83.lean`. If one of them changes, change the file and rerun it.","* **P7a** is the largest consumer: it needs G3, G4, P5, P6, N1c in exactly the forms of `Stmts83.lean`. If one of them changes, change the file and rerun it.\n* **N1c.** The coherence 4 (`tensorPowMulIso`) is an induction with associators and `eqToHom`. If it is long, prove it on elements: the powers `pow a m` generate the\n  values of powers of a line, and all uses are for lines.")
rep("a constructor of the quotient filtration `F/N_h` on `M ⧸ N_h`, if D1 needs it.","D1b puts the quotient filtration `F/P` into a new file `Filtration/Quotient.lean`; `Filtration.baseChange` as a definition would shorten D2a (now `bcFil` in `CheckD2.lean`).")
open('PLAN.md','w').write(s)
