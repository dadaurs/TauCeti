# Theorem 8.3 of Bhatt–Scholze and coverage of the whole paper (revision 4)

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

What was new in revision 3 against revision 2:

1. **Represent finite unions of Schubert bounds.** For a finite set `S` of types let `Gr_S` be the lattices whose
   type at each point is at most a member of `S`. Prove the theorem for all `S`, by induction on the number of
   types below `S`. The boundary of `Gr_{≤μ}` is then itself a projective scheme with an ample determinant line.
   This removes the old P5–P6 (adding strata one at a time, ideal sheaves of strata, closedness of strata).
2. **No reducedness is needed anywhere.** The committed positivity theorem holds for every proper scheme.
3. **The resolution is a functor of chains of lattices.** Base change of lattices is strictly functorial, so no
   comparison between `Dem(Q)` over `R`-algebras and `Dem(Q_R)` is needed.
4. **Canonical isomorphisms over a field for all filtrations at once** (`κ`), instead of flags and swaps.
5. **Everything lives on the perfection.** A model is a projective `X` with `F ≅ Hom(-, X^perf)`, and bundles
   are bundles on `X^perf`. The bookkeeping of Frobenius twists is confined to one step of G2.

---------------------------------------------------------------------------------------------------

## 0. What exists

Notation: `W = WittVector p`. All names are in `Names83.lean`, or in the file given.

| topic | on the branch |
|---|---|
| test rings, lattices | `isPerfectFpAlgebra`, `ProjectiveLattice`, `perfectWittLatticeFunctor p n` (lattices in `W(A)[1/p]ⁿ`, strict base change `awayNatCastBaseChange`), `standardOrderIsoSubmodule`, `orderIsoSubmodule` |
| quotients | `ProjectiveLattice.RelQuotient`, `relQuotientAwayNatCastBaseChangeEquiv`; `p`-power torsion with `IsFPD 1` = cokernels of isogenies (BS 7.7), stable under base change (`isFPD_one_and_isTorsion'_baseChange`) |
| Schubert bounds (8.1) | `schubertWittLatticeSubfunctor p n μ`, `HasQuotientTypeLE`; closed (`exists_ideal_map_mem_schubertWittLatticeSubfunctor_iff`), monotone, equivalent to a Demazure filtration over a field |
| points decide | `le_iff_forall_perfectField`, `mem_schubertWittLatticeSubfunctor_iff_forall_perfectField` |
| Demazure filtrations (7.10) | `Ideal.DemazureFiltration I μ M`, base change, `equivSigma`, `functor`, `wittDemazureFunctor`, `wittDemazureFiberIso`; over a DVR `nonempty_iff_sum_min_le` (BS 7.5, 7.13 first part) and `exists_forall_N_eq_maximalIdeal_pow_smul_top_iff`; constant type (7.3) `nonempty_unique_demazureFiltration_baseChange` |
| determinant of one filtration | `DemazureFiltration.detLine`, `detLineBaseChangeEquiv`, `Filtration.detLineSuccEquiv`, `detLineRefineOfEqZero`, `detLineEquivDetSubquotient`, `projectiveDeterminant` |
| fpqc descent of lattices | `existsUnique_perfectWittLatticeFunctor_map_eq` (faithfully flat families only), `perfectWittLatticeFunctor_map_injective` (every injective map) |
| v-covers | `RingHom.IsVCover`, descent of elements and of maps to flat modules (`existsUnique_mk_flip_one_comp_eq`), `isVCover_pi_iff`, `IsVSurjective.of_universallyClosed`; Amitsur exactness in all degrees and vanishing of v-cohomology on perfect affines |
| v-stack of bundles at length one | `PerfectQCQSScheme.isStack_ι_comp_vectPseudofunctor`, and the versions for invertible modules, fixed rank, tensor products |
| modules on functors | Mathlib `PresheafOfModules`; `PresheafOfModulesOfCommRing.exteriorPower`, `tensorPow`; `Scheme.bigPresheafFunctor` (sections of pullbacks of a module) |
| perfection | `homPerfectionEquiv`, `comp_fromPerfectionStage_eq_iff`, `exists_pullback_fromPerfectionStage_iso` (bundles come from a stage), Picard group and sections (`LineBundle/Perfection/*`), `isAmple_pullback_fromPerfection_iff` |
| relative Grassmannian | `grassmannianClassifyingHom`, natural in the test scheme (`comp_grassmannianClassifyingHom`, `grassmannianUniversalQuotientPullbackIso`), proper, smooth, `grassmannianPlucker` closed immersion classifying the determinant, `grassmannianOneIso : G(1,E) ≅ P(E)`; **no ampleness statement** |
| positivity | `isSemiample_pullback_iff_of_augmentedBaseLocus_subset`, `IsSemiample.eventually_exists_pullbackSections_eq_of_augmentedBaseLocus_subset`, `augmentedBaseLocus`, uniform vanishing, `eventually_isAmple_mul_pullback_pow`, `IsProjectiveOver.of_isAmple` |
| projective space | `InvertibleSheaf.projectiveMap`, `comp_projectiveMap`, `projectiveMapPullbackTwistingSheafIso` |

Deleted from revision 2 because they exist: A1 (types, dominance), A7 (closedness), L0 in its old form, most of
A2, the old P1–P4, homogeneous avoidance. Not used: Keel 1.8 and 1.9, Artin, Fujita, Stein factorization,
Zariski connectedness, BS 4.2, §5, 6.1–6.13, 7.11, 7.14, Zhu's 8.2.

---------------------------------------------------------------------------------------------------

## 1. The theorem and the definitions

### 1.1 Modules on functors (R0, N1)

`PerfAlg p` is the category of perfect rings with `p = 0`. For `F : PerfAlg p ⥤ Type`, a **module on `F`**
(`PointModule F`) is a presheaf of modules on the category of elements of `F`: an `A`-module `M_x` for each
`x ∈ F(A)` and semilinear maps `M_x → M_{F(f)x}`. Sections, tensor powers, exterior powers and pullback along
`F ⟶ G` come from Mathlib and Tau Ceti. `M.IsVectorBundle r` says that the maps are base changes and the values
finite projective of rank `r`. For a scheme `Y`, `perfectPoints p Y` is `A ↦ Hom(Spec A, Y)`, and a module `E` on `Y`
gives the module `x ↦ Γ(Spec A, x^*E)` on it (`pointModuleFunctor`). For `a ∈ M_x` there is the power `pow a m` in the value of
`M^{⊗m}`, and for a section `s` the section `sectionPow s m`; pullback of modules and of sections commutes with them.

### 1.2 Lattices and types (L0, L1)

`Gr = perfectWittLatticeFunctor p n`. The order on types is `TypeLE ν μ`: `∑ ν = ∑ μ` and `∑ min k μ ≤ ∑ min k ν` for
all `k`. This is the condition of `HasQuotientTypeLE`; `μ` need not be antitone, and `TypeLE` is antisymmetric on antitone
families only. `Gr_S = wittTypeSubfunctor p n S`. For `S = {μ}` it is the restriction of
`schubertWittLatticeSubfunctor p n μ` to perfect rings.

A **modification** of rank `r` is `Λ' ⊆ Λ` with `pΛ ⊆ Λ'` and `Λ/Λ'` projective of rank `r` over `W(A)/p = A`. A **chain of
type `μ`** is `c : ℕ → Gr(A)` whose `i`-th step is a modification of rank `n_μ(i) = #{j | i < μ j}`. It is constant from
`h = sup μ` on. The **resolution** `T_μ = demazureResolution p n μ` is the functor of chains with `c 0 = W(A)ⁿ`, and
`ψ : T_μ → Gr`, `c ↦ c h`. Chains from `Λ₀` to `Λ` are the Demazure filtrations of `Λ₀/Λ` (`demazureChainEquiv`).

### 1.3 The determinant line (D1–D3)

`wittDetLine p n` is a line bundle on the functor of lattices `Λ ⊆ W(A)ⁿ`. Its value is computed by every Demazure
filtration of `W(A)ⁿ/Λ`, of any type, as the library's `detLine`, and the comparisons for two filtrations differ
by the canonical isomorphism of D2. For `f : A → B` the transition map is the base change of the determinant line of any
filtration (`wittDetLineMap_restrict`). This is BS 8.8 with its uniqueness.

### 1.4 The statement

```lean
theorem exists_isProjectiveOver_perfection_iso_schubert (p : ℕ) [Fact p.Prime] {n : ℕ}
    (μ : Fin n → ℕ) :
    ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of (Fp.{u} p)))) (_ : X.IsProjectiveOver (Fp.{u} p))
      (hX : (p : Γ(X, ⊤)) = 0)
      (e : perfectSchubertFunctor.{u} p n μ ≅ perfectPoints p (X.perfection p hX))
      (L : InvertibleSheaf (X.perfection p hX)),
      (LineBundleClass.mk L).IsAmple ∧
        Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p _).obj L.obj) ≅
          (PointModule.pullback (perfectSchubertι p μ)).obj (wittDetLine p n))
```

This is BS 8.3: `Gr_{≤μ}` is the perfection of a projective `𝔽_p`-scheme (`Fp p` is `ZMod p` in universe `u`), and the
natural line is ample. Both isomorphisms are natural: `e` is one of functors, and the last one consists of `A`-linear
isomorphisms `Γ(Spec A, e(Λ)^*L) ≅ det(W(A)ⁿ/Λ)` compatible with all `A → B`, by
`bijective_wittDetLineMap` and `wittDetLineMap_restrict`. Hypotheses: none on `n` or `μ`
(`n = 0`, `μ = 0`, non-antitone `μ` are included). Over the zero ring both functors have one point.

---------------------------------------------------------------------------------------------------

## 2. Proofs

Rings are perfect with `p = 0`, fields are perfect. A map to a finite projective module, or an element of one, is zero
if it is zero at all maps to perfect fields.

### R1. A v-cover by valuation rings

Let `I` be the set of pairs `(𝔭, V)`, `𝔭` a prime of `A`, `V` a valuation subring of `k(𝔭)` containing the image of `A`. Then
`A → ∏_I V` is a v-cover, and all `V` are perfect. *Proof.* `V` is integrally closed in the perfect field `k(𝔭)`, hence
perfect. A map `φ : A → V₁` to a valuation ring with kernel `𝔭` factors through `V := V₁ ∩ k(𝔭)`, hence through the
product, with no extension of `V₁`. The index set lies in the universe of `A`. ∎

### L0. Unions of bounds

`lowerTypes S`, the antitone types below a member of `S`, is finite and defines the same functor. Membership in `Gr_S` is
tested on maps to fields, and the type does not change under extension of fields: `W(K') ⊗ W(K)/p^ν = W(K')/p^ν`, then
`hasQuotientTypeLE_iff_sum_min_le`. So membership descends along v-covers. Antisymmetry on antitone families:
`∑ min k ν` for all `k` determines the conjugate partition.

### L1, L2. Chains, modifications, graded pieces

A lattice `Λ'` between `pΛ` and `Λ` with `Λ/Λ'` projective over `A` is a lattice, because `Λ/Λ'` is `1`-fpd over `W(A)`. So
submodules `N_i` of `Λ₀/Λ` in a Demazure filtration correspond to lattices (`isFPD_N`, `orderIsoSubmodule`), and the chain
is constant after `h` because a step of rank `0` is an equality. Chains base change since `RelQuotient` does.
`latticeReduction` is `Λ ↦ Λ/pΛ`, a vector bundle of rank `n` on `Gr`: the rank is locally constant on `Spec W(A)`, and an
idempotent that dies in `W(A)[1/p]` is zero. Modifications of rank `r` of `Λ` are the points of `G(r, Λ/pΛ)`
(`modificationEquiv`). Both constructions commute with base change: the transition map of `Λ/pΛ` is the coordinatewise map
(`restrict_latticeReductionMk`), so it carries the class of `p^i e_j` to the class of `p^i e_j`, and the subspace of a
base-changed modification is the span of the image (`toSubmodule_modificationEquiv_map`, right exactness). The filtration of a
base-changed chain is the base change of its filtration (`map_baseChange_demazureChainEquiv_N`). `demazureGraded μ i` is `c ↦ c_i/c_{i+1}` on `T_μ`, a quotient of `c ↦ c_i/p c_i`.

### A3. Saturation over a product of valuation rings

Let `R = ∏ V_i`, `K_i = Frac V_i`, `Q` a `p`-power torsion `1`-fpd `W(R)`-module, `F^i` a Demazure filtration of type `μ` of
`Q_{K_i}` for each `i`. Then `Q` has a unique filtration of type `μ` which induces all `F^i`.

*Proof.* For one valuation ring `V`: `Q → Q_K` is injective. Indeed write `Q = P/E` with `p^N P ⊆ E`; `W(K)/W(V)` has no
`p`-torsion (if `py ∈ W(V)`, then `y_j^p ∈ V`, so `y_j ∈ V`), so an element of `P ∩ E_K` lies in `E`. Let `N_1 = Q ∩ F_1`. The
image of `Q` in `Q_K/F_1` is a finitely generated torsion-free `V`-module that spans, so it is free of rank `n_μ(0)`
(`Module.free_of_finite_of_isTorsionFree_of_valuationRing`). Hence `N_1` is again `1`-fpd, with `(N_1)_K = F_1`. Iterate.
For the product: `W(R) = ∏ W(V_i)` (`WittVector.piEquiv`), `Q = ∏ Q_{V_i}` for finitely presented `Q`, and the gradeds are
`∏ V_i^{r} = R^{r}`. ∎ (The rank is also constant at the points of `Spec R` that belong to no `i`, since the gradeds
are free over `R`.)

*Uniqueness.* If `G` is a Demazure filtration of `Q`, of any type, then `Q/G_j` is again `p`-power torsion and `1`-fpd, so it embeds into
`∏ (Q/G_j)_{K_i}`. Hence `x ∈ G_j` iff `1 ⊗ x ∈ (G_j)_{K_i}` for all `i` (`mem_demazureFiltration_N_iff_forall_fractionRing`). In
particular two steps, of filtrations of different types, are equal if they are equal over all `K_i`. D2 uses this form.

### A4. Incidence description of the first step

Let `M` be a module over a DVR `(O, ϖ)` of type `ν`, `μ` with `∑ μ = ∑ ν`, and `𝔪M ⊆ P ⊆ M` with `length(M/P) = n_μ(0)`.
Then `P` has a Demazure filtration of type `μ − 1` iff for all `k`

`∑_j min k (μ_j − 1) + ∑_l (ν_l − k)⁺ + #{l | 0 < ν_l} ≤ ∑_j μ_j + #{l | k < ν_l} + dim(P̄ ∩ C_k)`,

with `P̄ = P/𝔪M` and `C_k = ker(ϖ^k : M/𝔪M → 𝔪^kM/𝔪^{k+1}M)`, an increasing chain.

*Proof.* By `nonempty_iff_sum_min_le` and the length formula the condition is `∑ min k (μ−1) ≤ length(P/𝔪^kP)`. We have
`𝔪^{k+1}M ⊆ 𝔪^kP ⊆ 𝔪^kM`, and `𝔪^kP/𝔪^{k+1}M` is the image of `P̄`, of dimension `dim P̄ − dim(P̄ ∩ C_k)`. So
`length(𝔪^kP) = ∑(ν_l − k)⁺ − #{k < ν_l} + dim P̄ − dim(P̄ ∩ C_k)`; insert `dim P̄ = #{0 < ν_l} − n_μ(0)` and
`length P = ∑μ − n_μ(0)`. ∎ `paper/chk/incidence.py` checks the inequality in 683 cases, `p = 2, 3`.

### A5. Pencils

Let `C_•` be a chain of subspaces of `V` with `C_m = V` for some `m`, and `X` the set of `F ⊆ V` of dimension `d` with
`dim(F ∩ C_m) ≥ a_m`. Let `F ≠ F'` in `X`. Let `C_*` be the first member with `F' ∩ C_* ⊄ F`, `y ∈ (F' ∩ C_*) ∖ F`, `H` a
hyperplane of `F` containing `F ∩ F'`, `x ∈ F ∖ H`. Then `H + ⟨sx + ty⟩ ∈ X_L` for all `(s,t) ≠ 0` in all extensions `L`,
and `H + ⟨y⟩` meets `F'` in larger dimension than `F` does.

*Proof.* Let `G` be a member of the pencil. If `C_m ⊇ C_*`, then `y ∈ C_m`. If `F ∩ C_m ⊆ H`, then `G ∩ C_m ⊇ F ∩ C_m`. If not,
some `cx + h ∈ C_m` with `c ≠ 0`, and `H ∩ C_m` together with `c(sx + ty) + sh` (or with `y`, if `s = 0`) shows
`dim(G ∩ C_m) ≥ dim(H ∩ C_m) + 1 ≥ dim(F ∩ C_m)`. If `C_m` comes before `C_*`, then `F' ∩ C_m ⊆ F ∩ F' ⊆ H ⊆ G`. All of this is
stable under extension of the field. ∎ (`paper/chk/pencil.py`.)

### D1a, D1b. The determinant line over a field, with signs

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

### R2, D3. The line on lattices

**R2.** Let `η : F → G` be a map of functors such that each `x ∈ G(A)` lifts to `F` on a finite family `A → B_k` that is
jointly a v-cover. Let `M` be a vector bundle on `F` and `α_{y,y'} : M_y → M_{y'}`, for `η(y) = η(y')`, natural and
satisfying the cocycle condition. Then `M` with `α` comes from a vector bundle on `G`.

*Proof.* For `x ∈ G(A)` choose lifts `y_k ∈ F(B_k)`. On a perfect qcqs scheme `T` over `Spec A` with maps to `Spec B_k` and
`Spec B_l`, `α` gives an isomorphism between the two pullbacks (N1a on `T`). This is a descent datum for the stack
`isStack_ι_comp_vectPseudofunctor`; let `N_x` be the descended module. Two choices of lifts, and base change, are compared
on a common refinement by `α`. ∎

**D3.** Apply R2 to `⊔_μ T_μ → {Λ ⊆ W(A)ⁿ}`, with `M_{(μ,c)} = detLine` of the filtration of `c` and `α` from D2. Chains
exist locally by E1a (the types of `W(K)ⁿ/Λ_K` are bounded, as `p^NW(A)ⁿ ⊆ Λ`). `ψ^* wittDetLine ≅ ⊗_i det(c_i/c_{i+1})`
holds by construction (BS 8.8; also 6.11 for affine test schemes).
*Base change.* For a chain the transition map of `M` is by definition the base change of `detLine`; for another filtration `F` of `W(A)ⁿ/Λ` compare with a
chain on a v-cover through the canonical isomorphism, which commutes with base change (D2a.2). This gives `wittDetLineMap_restrict`, along
the isomorphism `W(B) ⊗ W(A)ⁿ/Λ ≅ W(B)ⁿ/Λ_B` (`IsRelQuotientBaseChange`).

### W3. Descent of lattices along v-covers

A lattice over each `W(B_k)`, equal after all base changes over `A`, comes from a unique lattice over `W(A)`. Uniqueness:
`perfectWittLatticeFunctor_map_injective`. Existence, first way: by W2 (effective descent of finite projective
`W`-modules and of maps) the module `Λ` and its inclusion into `p^{-N}W(B)ⁿ` descend. Second way, with what is committed:
let `B = ∏ B_k`, `Λ' ⊆ W(B)ⁿ` after multiplication by `p^N`, and `C^•` the Čech complex of lattices in `W(B^{⊗(i+1)})ⁿ`,
`i ≤ 2`. All terms are `p`-torsion free and complete. `C^•/p` is the Amitsur complex of `A → B` with coefficients in the
finite projective `A`-module `M` that descends `Λ'/p` (R2), so `H¹(C^•/p) = 0`
(`Amitsur.exactAt_amitsur_succ_of_isVCover`), hence `H¹(C^•) = 0` by successive approximation, and `E := H⁰(C^•)`
satisfies `E/p = M`. Lift `M` to a finite projective `W(A)`-module (`exists_finite_projective_lift`); it maps isomorphically
to `E`, and `E ⊗ W(B) → Λ'` is an isomorphism modulo `p`, hence an isomorphism. ∎

### E1a. Chains exist locally

 Let `Λ ⊆ Λ₀` over `A` and `S` a finite set of types such that over every field some chain from `Λ₀` to `Λ` has
type in `S`. Then there is a finite family `A → B_μ`, `μ ∈ S`, jointly a v-cover, with a chain of type `μ` over `B_μ`.
*Proof.* Take `∏_I V_i` from R1, choose `μ(i) ∈ S` with a chain of type `μ(i)` over `K_i`, let `B_μ` be the product over
`{i | μ(i) = μ}`, and use A3. ∎

### E1b. Natural functions on chains are constant (BS 7.13–7.14 in degree 0)

Let `K` be a perfect field, `Λ ⊆ Λ₀` lattices over `K`, and `s` a rule that assigns to
each perfect `K`-algebra `T` and each chain of type `μ` over `T` from `Λ₀` to `Λ` an element of `T`, naturally in `T`. Then
`s(c) = s(c')` for all chains `c, c'` over the same `T`.

*Proof.* Induction on `h = sup μ`, for all `K` and `Λ₀` at once. `h = 0`: there is one chain. As `T` is reduced it suffices to
treat `T = K'` a field, and we may replace `K` by `K'`. For perfect `T` let `X(T)` be the set of modifications `Λ_1` of `Λ₀`
of rank `n_μ(0)` that contain `Λ` and for which there is a chain of type `μ − 1` from `Λ_1` to `Λ` at every field.
1. *`s` descends to `X`.* For `Λ_1 ∈ X(T)` two chains from `Λ_1` to `Λ` give the same value, by induction at the residue
   fields of `T`. Such chains exist on a v-cover (E1a), and the values descend to an element `s̄(Λ_1) ∈ T`, natural in `T`.
2. *`s̄` is constant on `X(K)`.* By L2 and A4, `X(K)` is a locus as in A5 in the Grassmannian of `Λ₀/(pΛ₀ + Λ)`. Let `H, x, y`
   be a pencil. Over `R₀ = K[t^{1/p^∞}]` and `R_∞ = K[t^{-1/p^∞}]` the submodules `H + ⟨x + ty⟩`, `H + ⟨t^{-1}x + y⟩` have free
   quotients of the right rank; the corresponding modifications lie in `X(R₀)`, `X(R_∞)` by A4 and A5 at all fields, and
   agree over `K[t^{±1/p^∞}]` (`toSubmodule_modificationEquiv_map`). So `s̄` gives an element of `R₀ ∩ R_∞ = K`, and its values at `t = 0` and `t^{-1} = 0` are equal.
   At most `dim` pencils join two points. ∎

*The open point on `Dem(Q)`.* In module language step 1 needs that `Dem(Q)` restricted to `K'`-algebras is `Dem(Q_{K'})`.
Here both are the chains over `T` from `(Λ₀)_T` to `Λ_T`, by `awayNatCastBaseChange_comp`, so there is nothing to compare.
The relation with `wittDemazureFunctor` is the optional statement `nonempty_wittDemazureFunctor_equiv` of L2.

### N1a, N1b, N1c. Bundles on perfect schemes and modules on their points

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

### G1, G2, G3. The resolution is projective

**G1.** For `E` of finite type on `X`, the determinant of the universal quotient of `G(r, E) → X` is relatively ample.
*Proof.* `grassmannianPlucker` is a closed immersion into `G(1, ⋀^r E)` that classifies this determinant, and
`G(1, E') ≅ P(E')` matches the universal quotient with `O(1)`, which is relatively ample for `E'` of finite type. ∎

**G2.** Let `X` be projective, `e : F ≅ perfectPoints(X^perf)`, `M` a vector bundle on `F`, `a` an ample class on `X^perf`. The
functor `F'` of rank-`r` quotients of `M` has the same kind of model `X'`, and for the line bundle `P` that represents the
determinant of the universal quotient, `g^*a^j · [P]` is ample for some `j ≥ 1`, `g : X'^perf → X^perf` the induced map.

*Proof.* `M` is a bundle `𝓥` on `X^perf` (N1b), and `𝓥 ≅ q_m^*𝓥₀` for a projection `q_m : X^perf → X` to a stage. Let
`X' = G(r, 𝓥₀)`, proper over `X`. For perfect `A`, `Hom(Spec A, X'^perf) = Hom(Spec A, X')` is the set of pairs of
`x₀ : Spec A → X` and a rank-`r` quotient of `x₀^*𝓥₀`. Composition with `q_m` is a bijection `Hom(Spec A, X^perf) → Hom(Spec A, X)`,
and `x₀^*𝓥₀ = x^*q_m^*𝓥₀ = x^*𝓥 = M_x`, naturally (`pointModuleFunctorPullbackIso`). So this set is `F'(A)`, naturally (`comp_grassmannianClassifyingHom`). `g` is the map with
`q_m ∘ g = π ∘ (X'^perf → X')`. *Ampleness.* `a = q_l^*A₁` for some `l` and an ample `A₁` on `X`, and
`q_m^*(A₁)^{p^m} = q_l^*(A₁)^{p^l}` (`pullback_fromPerfectionStage_pow`), so `A₀ := A₁^{p^m}` is ample with
`q_m^*A₀ = a^{p^l}`. By G1 and `eventually_isAmple_mul_pullback_pow`, `det · π^*A₀^N` is ample on `X'` for large `N`, so `X'` is
projective, and the pullback to `X'^perf` is `[P] · g^*a^{Np^l}`. ∎

**G3 (BS 8.4–8.6, 8.9 (i)).** `T_μ` has a model, with line bundles `P_i` representing `det(c_i/c_{i+1})` and `a_i ≥ 1` such that
`∏ P_i^{a_i}` is ample. *Proof.* Induction on `h = sup μ`. A chain of type `μ` is a chain of type `min(μ, h − 1)` followed by a
modification of rank `n_μ(h − 1)` of its last lattice. Apply G2 to `M = c_{h−1}/p` (L2). The old `P_i` are
pulled back along `g`, and represent `det(c_i/c_{i+1})` on the new model by `pointModuleFunctorPullbackIso`. `T_0` is a point. ∎

*Reducedness.* Nothing in this plan uses that `X'` is reduced. The positivity theorems on the branch are for arbitrary
proper schemes, and maps from perfect rings do not see nilpotents. (`smooth_grassmannianToBase` would give reducedness.)

### G4. Plücker sections

Multiplication by `p^i` maps `W(A)ⁿ` into `c_i`, so the vectors `p^ie_j` are sections of `demazureGraded μ i`
(`restrict_latticeReductionMk`: they are preserved by the transition maps); let `s_{i,J}` be their
wedges over `J ⊆ {1..n}` of size `n_μ(i)`. At a chain `c` over a field, all maps `Kⁿ → c_i/c_{i+1}` are onto iff the filtration is the
`p`-adic one iff `W(K)ⁿ/c_h` has exact type `μ`. So at a `c` of exact type one can choose `v_i = s_{i,J_i}` with `v_i(c) ≠ 0` for all `i`,
and at every `c'` which is not of exact type some `v_i(c') = 0`, `i < h`. A chain with end of exact type is unique.

### P5. Gluing sections

Let `D` be `wittDetLine`. A section of `D^m` over `Gr_{S ∪ {μ}}` is the same as a section `s` of `ψ^*D^m` over `T_μ` and a section `t`
of `D^m` over `Gr_S` with `s(c) = t(ψ c)` whenever `ψ c ∈ Gr_S`.

*Proof.* Let `Λ ∈ Gr_{S∪{μ}}(A)`, and `A → B_ν` the family of E1a, `ν ∈ S ∪ {μ}`. Take the value `s(c_μ)` on `B_μ` and `t(Λ)` on the
other `B_ν`. On `B_ν ⊗_A B_{ν'}` the values agree at all fields `K`: for `(μ, μ)` both are values of `s` at chains with the same end,
and `s` followed by a trivialization of the line `D^m_{Λ_K}` is a natural function, so E1b applies; for `(μ, ν)` it is the
hypothesis; for `(ν, ν')` it is clear. Descend the value (R0). Naturality and uniqueness are clear. ∎

### P6. Perfection and the augmented base locus

For `X` proper over a Noetherian ring, `p = 0`, `i : B → X` a closed immersion and `L` a line bundle on `X^perf` whose augmented base
locus lies over `B`: `L` is semiample iff `L|_{B^perf}` is, and then every section of `L^m|_{B^perf}`, `m ≥ 1`, has `p^e`-th powers, for
all large `e`, that extend to `X^perf`. *Proof.* `L^{p^k}` comes from `L₀` on `X`. If `x` is not in the augmented base locus of `L`, with
`L^N = a·[M]`, `a` ample and `s ∈ Γ(M)`, `s(x) ≠ 0`, then a `p`-power of all data comes from `X` (`LineBundle/Perfection/*`), so `x` is not
in that of `L₀`. Apply the theorems for `L₀` and pull back. ∎ Also: sections of powers of an ample `L` on any `Y` generate `L` at the `K`-points and separate the
`K`-points of `Y`: points with different images are separated by a section that vanishes at one of them; points with the
same image lie in an affine `Y_s` and are separated by some `f ∈ Γ(Y_s)`, and `s^rf` extends.

### P7. Sections separate the points of `Gr_{S ∪ {μ}}`

Assume that `Gr_S` has an ample model `(X_S, L_S)`, every antitone type strictly below `μ` is below `S`, and `μ` is not below `S`.
Let `X̃` be the model of `T_μ` (G3), `L̃` the bundle on `X̃^perf` representing `ψ^*D`, so `L̃ ≅ ⊗P_i`, `a = ∏ P_i^{a_i}`,
`N = 1 + max a_i`. For a chain `z` of exact type let `v = ⊗ v_i^{N−a_i}`, a section of `L̃^N ⊗ a^{-1}`, with `v(z) ≠ 0`. Let `B` be the reduced
closed subscheme of `X̃` on the common zeros of all these `v`. By G4 its points are those whose chain is not of exact type.

**P7a, semiampleness.** The `v` show that the augmented base locus of `L̃` lies in `B`. On perfect rings `ψ` maps `B` to `Gr_S`, so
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

**P7b. Generation and separation.** (Proved in `Stmts83.lean` from the statements of P7a, P6, N1c, R0 and
`mem_or_hasExactType`, which is still to be proved.) A point of `Gr_{S∪{μ}}` over a field lies in `Gr_S` or has exact type `μ`
(`mem_or_hasExactType`: its type `ν` is below `S`, or `ν ≤ μ ≤ ν`).
*Generation at `Λ`.* If `Λ ∈ Gr_S`, take `t` with `t(Λ) ≠ 0` (P6) and use (E). If not, use (V).
*Separation of `Λ ≠ Λ'`.* Both in `Gr_S`: sections `t, t'` separate them (P6), and so do `t^{p^e}, t'^{p^e}`, as Frobenius is injective on `K`. One in `Gr_S`: a section of (V) vanishes there
and not at the other point; take one that does not vanish at the first point, both raised to a common degree. Both of exact type: (V). ∎

**P7c (uniform degree).** There are one `m ≥ 1` and finitely many sections of `D^m` that generate and separate at all fields.
*Proof.* Let `W_1 = X̃^perf`, `W_2 = X_S^perf`. For each pair `(a, b)` and `m ≥ 1` let `T_m ⊆ |W_a × W_b|` be the set where `u(x)u'(y) = u'(x)u(y)`
for all sections `u, u'` of `D^m`. It is closed. Let `m₀` be such that `D^{m₀}` is generated at all points by its sections (quasi-compactness), and consider multiples of `m₀`. Then
`T_{mr} ⊆ T_m`: if `u, u'` separate `(x,y)` in degree `m`, choose `g` of degree `m` with `g(x) ≠ 0`; if `g(y) = 0`, use `g^r` and
a section of degree `mr` that is nonzero at `y`; otherwise normalize `g(x) = g(y) = 1`, find `u` with `u(x) ≠ u(y)`, and use `g^r, ug^{r-1}`.
So the `T_m` are directed downwards under divisibility. `|W_a × W_b|` is homeomorphic to a Noetherian space (perfection), so some
`T_m` is contained in all others, for the four pairs at once. By P7b it is the set of pairs with the same lattice. By the
Noetherian property finitely many sections suffice for it and for generation. ∎

### P8. The representing scheme

**P8a.** Sections `u_1, …, u_N` of `D^m` over `Gr_S` that generate at all fields define `Φ : Gr_S → perfectPoints(ℙ)`,
`ℙ = Proj 𝔽_p[X_1..X_N]`, with `Φ^*O(1) ≅ D^m`, and `Φ(Λ) = Φ(Λ')` over a field iff the values are proportional. *Proof.* For `Λ` over `A` `projectiveMap` for the invertible module `D^m_Λ` on `Spec A`; it is natural (`comp_projectiveMap`). The isomorphism with
`PM(O(1))` at `Λ` is `projectiveMapPullbackTwistingSheafIso`, natural by `pointModuleFunctorPullbackIso`. ∎

**P8b.** If `Gr_S` has an ample model, so has `Gr_{S'}`, `S' = S ∪ {μ}`. *Proof.* Take `u_i` from P7c and `Φ` from P8a for `S'`.
1. The composites `W_a → ℙ` are universally closed. Let `X ⊆ ℙ` be the reduced closed subscheme on the union of their images. It is
   projective. `Φ(Λ) ∈ X(A)`: `A` is reduced, and at each field `Λ` lifts to a chain of type `μ` or lies in `Gr_S`.
2. *Injective.* If `Φ(Λ) = Φ(Λ')`, then `Λ_K = Λ'_K` for all fields by P7c, so `Λ = Λ'` (`le_iff_forall_perfectField`).
3. *Surjective.* Let `x ∈ X(A)`. The maps `W_a ×_ℙ Spec A → Spec A` are quasi-compact, universally closed and jointly surjective. Finitely many
   affine opens of the sources, perfected, give `A → B_k`, jointly a v-cover, and `Λ_k ∈ Gr_{S'}(B_k)` with `Φ(Λ_k) = x`. Over any `C` that receives
   `B_k` and `B_l` over `A` they agree by 2. By W3 they come from `Λ` over `A`, and `Λ ∈ Gr_{S'}(A)` by L0. `Φ(Λ) = x`, since this holds on the `B_k`.
4. So `Gr_{S'} ≅ perfectPoints X = perfectPoints(X^perf)`. By N1b, `D` becomes a line bundle `L` on `X^perf`, and `L^m ≅ O(1)|_{X^perf}`, by `τ_m`, the pullback
   isomorphism for `X^perf → ℙ` and full faithfulness; so `L` is ample. ∎

**P8c. Induction (proved in Lean from P8b and the case `S = ∅`).** For `S = ∅` the functor is represented by `∅`. For a set `T` of antitone types closed under
smaller types choose a maximal `μ`; `T ∖ {μ}` is again closed, has fewer elements, and satisfies the hypotheses of P7. Not circular:
the step for `S ∪ {μ}` uses the theorem only for `S`.

**Checks.** `μ = (1^r)`: `X̃ = X = G(r,n)`, `B = ∅`, `S = ∅`. `μ = (2,0)`, `n = 2`: `S = {(1,1)}`, `X_S` is a point, `X̃` the Hirzebruch surface `F₂` up to
Frobenius, `B` its `(−2)`-curve, `Φ` contracts it to the vertex of the quadric cone; (E) extends powers of constants on `B`, in
positive degree only. `n = 1`: `T_μ` and `Gr_{≤μ}` are points.

---------------------------------------------------------------------------------------------------

## 3. Answers to the referee reports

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

| point | answer |
|---|---|
| sign in B.1 (report 1) | the target of `κ` is the exterior algebra; order conventions are those of `detLineSuccEquiv` and `coe_detSubquotientEquiv_tmul`; B.1 and B.2 are the refinement lemma of D1a |
| Witt modules on non-affine schemes (1) | not used: all Witt modules are over rings, and only `c_i/p` and graded pieces become bundles (N1) |
| closedness of `Z_j`, `Gr̃ ×_Gr Gr̃`, of the type locus (1) | none is used. `B` is closed as a zero locus. The equivalence relation is closed because it is some `T_m` (P7c) |
| bound in B.2 (1) | no words of swaps: D2 inducts over the whole product |
| `m = 0` (1) | all lifting statements have `m ≥ 1` |
| reducedness of the resolution (addendum) | not needed |
| `Dem(Q)` over `R`-algebras and `Dem(Q_R)` (addendum) | strict base change of lattices; optional comparison in L2 |
| uniform `m` (1) | P7c, by the Noetherian property of the four products |
| orders of tensor factors (2, addendum) | as in main; no change of convention, no reversal |
| choice of the order on types (2) | `TypeLE`, the form of `HasQuotientTypeLE`; induction over antitone representatives |
| owner of "projective model with ample line" (2) | `HasAmpleModel`, defined at the start of P7a |
| relative Grassmannian (addendum) | used directly in G2 |
| §6 and coverage rows 4.6, 3.18, 6.14, 10.4 (2) | corrected in §5 |
| graded comparison of roadmap 4.1 (2) | stays open; see row 5.7 |

---------------------------------------------------------------------------------------------------

## 4. Units

`WG/` is `AlgebraicGeometry/AffineGrassmannian/Witt/`. Sizes are raw estimates with docstrings. The Lean statements are in the
sections of `Stmts83.lean` with the same names.

| unit | content (main declarations of `Stmts83.lean`) | proposed files | deps | lines |
|---|---|---|---|---|
| R0 | `PointModule`, `restrict`, `IsVectorBundle`, `pullback`, elements determined at fields, descent of elements; powers of elements and sections | `RingTheory/Perfect/PointModule/{Basic,Pow,VCover}.lean` | — | 400 |
| R1 | `exists_isVCover_pi_valuationRing` | `RingTheory/RingHom/VCover/ValuationRing.lean` | — | 200 |
| L0 | `wittTypeSubfunctor`, `TypeLE`, `lowerTypes`, invariance of types, descent of membership | `WG/TypeUnion.lean` | — | 250 |
| L1 | `IsModification`, `IsDemazureChain`, `demazureResolution`, `demazureChainEquiv` and its base change | `WG/Resolution/{Basic,Filtration}.lean` | — (L0 for one lemma) | 400 |
| L2 | `latticeReduction`, `restrict_latticeReductionMk`, `modificationEquiv` and its base change, `demazureGraded` | `WG/Resolution/{Reduction,Graded}.lean` | R0, L1 | 400 |
| A3 | `existsUnique_demazureFiltration_pi_valuationRing`, `mem_demazureFiltration_N_iff_forall_fractionRing` | `RingTheory/WittVector/DemazureFiltration/ValuationRing.lean` | — | 450 |
| A4 | `nonempty_demazureFiltration_sub_one_iff` | `RingTheory/Filtration/Demazure/Incidence.lean` | — | 250 |
| A5 | `exists_pencil` | `LinearAlgebra/FiniteDimensional/Pencil.lean` | — | 250 |
| D1a | `Filtration.AdaptedFamily`, `detLineAdicEquiv`, its values, refinement, isomorphisms | `RingTheory/Filtration/DeterminantLine/Adic/{Adapted,Basic}.lean` | — | 500 |
| D1b | flat base change; `Filtration.quotient`, common bottom step | `RingTheory/Filtration/{Quotient,DeterminantLine/Adic/BaseChange,DeterminantLine/Adic/Quotient}.lean` | D1a | 350 |
| D2a | `IsCanonicalDetLineEquiv`: uniqueness, base change, common coarsening (proved in `CheckD2.lean`), descent | `RingTheory/WittVector/DeterminantLine/Canonical.lean` | D1b | 300 |
| D2b | `existsUnique_isCanonicalDetLineEquiv` | `RingTheory/WittVector/DeterminantLine/Existence.lean` | D2a, A3, R1 | 350 |
| R2 | `IsVLocallySurjective`, `PointModule.exists_descent` | `AlgebraicGeometry/Descent/Perfection/PointModule.lean` | R0, N1b | 350 |
| D3 | `wittDetLine`, `wittDetLineMap`, `wittDetLineMap_restrict`, `nonempty_pullback_wittDetLine_iso` | `WG/DeterminantLine/{Basic,Resolution}.lean` | D2b, R2, L2, E1a | 550 |
| W3 | `existsUnique_perfectWittLatticeFunctor_map_eq_of_isVCover` | `WG/VDescent.lean` | W2, or R2 (+150 lines) | 250 |
| E1a | `exists_isVCover_and_isDemazureChain` | `WG/Resolution/Local.lean` | L1, A3, R1 | 250 |
| E1b | `natural_function_on_chains_eq` | `WG/Resolution/NaturalFunction.lean` | E1a, R0, L2, A4, A5 | 400 |
| N1a | `perfectPoints`, `pointModuleFunctor`, sections and their values, pullback, full faithfulness, morphisms | `AlgebraicGeometry/Frobenius/Perfect/PointModule/{Basic,Pullback}.lean` | R0 | 450 |
| N1b | `exists_pointModuleFunctor_iso`, `isVectorBundle_pointModuleFunctor` | `AlgebraicGeometry/Frobenius/Perfect/PointModule/Gluing.lean` | N1a | 250 |
| N1c | `pointModuleTensorIso`, `pointModuleTensorPowIso` with values, pullback, products of exponents; exterior powers | `AlgebraicGeometry/Frobenius/Perfect/PointModule/{Tensor,TensorPow}.lean` | N1a | 300 |
| G1 | `isRelativelyAmple_grassmannianDetClass` | `AlgebraicGeometry/Grassmannian/Relative/Ample.lean` | — | 250 |
| G2 | `exists_projective_model_of_quotients` | `AlgebraicGeometry/Grassmannian/Perfect/{Functor,Projective}.lean` | N1b, N1c, G1 | 550 |
| G3 | `exists_projective_model_demazureResolution` | `WG/Resolution/Projective.lean` | G2, L2 | 450 |
| G4 | `HasExactType`, `exists_section_demazureGradedDet`, `eq_of_hasExactType` | `WG/Resolution/PluckerSections.lean` | L2 | 250 |
| P5 | `schubertDetPow`, `existsUnique_section_insert` | `WG/Sections/Gluing.lean` | D3, E1b, L0 | 400 |
| P6 | base locus theorems on perfections; generation and separation by ample bundles | `LineBundle/Perfection/{AugmentedBaseLocus,Separation}.lean` | N1a for the second file | 350 |
| P7a | `HasAmpleModel`, semiampleness, the sections (E) and (V) | `WG/Sections/{Model,Extension,Vanishing}.lean` | P5, P6, G3, G4, N1b, N1c | 450 |
| P7b | `mem_or_hasExactType`, `exists_section_ne_zero`, `exists_sections_separating` | `WG/Sections/Separation.lean` | P7a | 250 |
| P7c | `exists_finite_family_separating` | `WG/Sections/Finite.lean` | P7b | 350 |
| P8a | `exists_hom_perfectPoints_projectiveSpace` | `WG/Projective/Map.lean` | N1a, D3, L0 | 400 |
| P8b | `HasAmpleModel.insert` | `WG/Projective/Step.lean` | P7c, P8a, W3, N1b, N1c | 400 |
| P8c | `hasAmpleModel_empty`, `hasAmpleModel_of_finite`, Theorem 8.3 | `WG/Projective/Basic.lean` | P8b | 250 |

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

**Basis of the sizes.** Per-statement estimates, compared with units of the same kind already committed: P2, P3, P4 were planned
with 1 350 lines and committed with 244 + 666 + 937 = 1 847 (factor 1.4); P1 was planned with 300 and became 1 341, because it was
developed as an API. The branch has 176 changed files and 32 600 added lines in 109 commits. The least certain sizes are N1b
(gluing), D1a, E1b and P7a. The proof of the coarsening step of D2a took about 110 lines, that of P7b 260 lines, both against statements only.

**Advice for the provers.**
* On `(perfectWittLatticeFunctor p n).obj A` instance search finds neither `≤` nor `∈`. Use the abbreviation `WittLattice n A`.
* Coercing `F.detLine ≃ₗ G.detLine` to a function times out when the module is a `RelQuotient`. Prove D1–D2 for a variable module `Q`.
* Compare modules on functors through named isomorphisms (`pullbackComp`), never by unfolding: the direct proof of the last step of
  Theorem 8.3 by definitional unfolding timed out, the one with `pullbackComp` takes no time.
* The value of a section of `(pullback η).obj M` at `x` lies in `M.value (η x)` only after unfolding `pullback`. `rw` then fails with 'not
  type-correct under the `implicit` transparency level'. State lemmas for variable `F`, `G`, `η` and use them with `exact` or `Eq.trans`, giving
  `(M := …) (x := …)` explicitly, as in the proof of P7b.
* Do not put `▸` or an existential over an isomorphism of determinant lines into a proof about base change; both ran into the heartbeat limit. A named definition
  (`refineTo` in `CheckD2.lean`) and `subst` in a lemma with a variable index work.
* `F.map (𝟙 A) x = y` with `restrict (𝟙 A)` replaces casts between values at equal points.
* The base field is `ULift (ZMod p)`; the universe of all test rings, `K` and `V_i` is `u`.

---------------------------------------------------------------------------------------------------

## 5. Coverage of the whole paper (§§2–12), 24 December

"Done" means proved on the branch (or in main). For §§5, 11, 12 the unit names D, C, S, P, I and the sizes are those of
`scratchpad/qt/PLAN.md`, where the proofs and the forms of the statements are discussed. "Affine" means that source and target are affine.

| part | state | missing | size (raw lines, units) |
|---|---|---|---|
| 2.1–2.4 v-covers, valuation tests, refinement | done | — | — |
| 2.5–2.6 inductive level | not started, not needed | the statement on self-products of blowups; the branch uses Noetherian induction instead | 700, 2 |
| 2.7–2.8 h-topology, h-sheaves | done, as generating covers | — | — |
| 2.9–2.15 criteria, change of topology | done for stacks and for 2.12; abelian sheaves partly | 2.9 and 2.10 for complexes (S4a, counted in 11.5); 2.9 for spaces needs ∞-categories | with 11.5 |
| 3.1–3.9 perfection, line bundles, étale site, universal homeomorphisms | done, 3.7 as the equivalence of small étale sites for universal homeomorphisms | — | — |
| 3.10–3.15 perfectly finitely presented maps, models | done (X3 committed) | — | — |
| 3.16–3.17 Tor independence | done | — | — |
| 3.18 base change for `D_qc` | not started | `Lg^*Rf_* = Rf'_*Lg'^*` for perfect schemes; the affine Tor statement exists | 400, 1 |
| 4.1 (ii), 4.4 at length one, also non-affine | done | — | — |
| 4.1 (i) at length one | mostly done: exactness of Čech complexes in all degrees, vanishing on affines | comparison with the site of schemes over `𝔽_p` (K6: complete, being installed) | 700, 1 |
| 4.1, 4.4 for `W_n`, `W`, affine | not started (W1, W2 assigned); lattices for fpqc covers done | induction on the length, limit | 1 500, 3 |
| the same, non-affine (roadmap 2.6) | not started | Zariski gluing of Witt modules | 800, 2 |
| 4.2 subcanonicity | not started, not needed | v-covers are quotient maps of spaces; gluing of maps | 400, 1 |
| 4.5 transfer to all schemes | done for stacks | for spaces: ∞-categories | — |
| 4.6 (ii) gluing of bundles | done, without Noetherian hypothesis | — | — |
| 4.6 (i) excision triangle | partly done: exactness for cones and ideals, Čech complexes as algebra complexes, lifting along the square; the long exact sequence is drafted (E5) | the affine case and the triangle, on the v-site too, with naturality | 1 200, 3 |
| 5.1, 5.2, 5.4 graded lines | mostly done: Picard groupoids, v-stack | the `ℤ`-grading with Koszul sign (P1) | 750, 1 |
| 5.3 determinant on perfect complexes | not started | as a determinant functor (P3); as a map of spectra: K-theory | 2 000, 4 |
| 5.5–5.7 dévissage, supported determinant | blocked | localization and dévissage for spectra; 1-truncated 5.7 (P4) needs alterations; includes the graded comparison of roadmap 4.1 | 3 250, 8 for P4, without alterations |
| 6.1 descent along maps with connected fibres | not started; the case of 8.3 is E1b | Stein factorization or formal functions | 1 200, 3 |
| 6.2–6.10 fibral criterion | not started, not needed | w-local products, finite rank reduction (exists), base change over valuation rings, 6.9 | 5 000, 11 |
| 6.11 triviality of `⊗ det` | not started; corollary of D3 | gluing over affine opens (N1b) | 150, with D3 |
| 6.12–6.13 | not started | Raynaud–Gruson, vector bundles over valuation rings | 3 500, 8 |
| 6.14 | done | — | — |
| 7.1–7.8 types, isogenies, constant type | done | — | — |
| 7.9 closedness | done for lattices and for modules of constant length | — | — |
| 7.10–7.11 Demazure scheme | functor done | representability over a base; for quotients of `W(A)ⁿ` it follows from G2 | 700, 2 |
| 7.13–7.14 image, functions | image and exact type done; `H⁰` in E1b | `RΓ = k` needs 6.9 | `RΓ`: 1 500, 3 |
| 8.1 functor | done | — | — |
| 8.4–8.7, 8.9 resolution | not started | L1, L2, N1a–c, G1–G4; smoothness +150 | 3 300, 9 (in the route) |
| 8.8 line bundle | not started; one filtration done | R0, R1, A3, D1a–D3, R2 | 3 450, 9 (in the route) |
| 8.10–8.11 nefness, bigness | replaced by P7a | — | 150 as corollaries |
| Theorem 8.3 | partly done: positivity (P1–P4 of revision 2) | L0, A4, A5, W3, E1a, E1b, P5–P8c | 4 500, 14 (in the route) |
| 8.2 Zhu | not started; corollary of 8.3 | — | 100 |
| 9.1–9.2 loop groups | not started in mixed characteristic | ramified Witt vectors of perfect rings, strict ind-schemes; equal characteristic exists | 2 300, 5 |
| 9.4–9.5 `Gr_G` as quotient, `GL_n` | not started; equal characteristic exists | torsors, sheafification | 1 800, 4 |
| 9.6 general `G` | not started; `GL_n`, `𝒪_K = W(k)`: from 8.3 | embeddings with quasi-affine quotient, locally closed bounds; the parahoric case needs parahoric group schemes | 3 000, 6 without parahorics |
| 9.7 components | blocked | Kottwitz map, parahorics; Iwahori–Weyl groups exist | > 5 000 |
| 10.1–10.3 `Gr_{SL_n}`, extension | not started | ramified form of D3, relative determinants, `H⁰(Gr_{SL_n}, O) = R` | 1 800, 4 |
| 10.4 tame symbol | not started | `K_2`, Steinberg group and tame symbol exist; comparison with 10.3 | 1 500, 3 |
| 10.5 sections | not started | restriction to bounded pieces, exhaustion | 500, 1 |
| 10.6 | open questions | — | — |
| 11.6–11.11 perfect simplicial rings | not started | elementary (S1) | 350, 1 |
| 11.14–11.23 descendability | partly done: tensor powers of the fibre (D1 of `qt/PLAN.md`, committed) | D2–D5: monoidal `D(A)`, base change, colimits, examples | 2 000, 4 |
| 11.25, 11.27 h-covers are descendable | not started | D6–D8 (affine target); D10 for general targets | 1 600 + 900, 5 |
| 11.26 valuation criterion | not started | D9 | 1 000, 2 |
| 11.2 (1), (3) h-descent of `D_qc` | not started | affine, on homotopy categories: C1–C3, C5; non-affine: C8 | 2 400 + 2 000, 6 |
| 11.2 (2) `Perf`, also over `W_n`, `W` | not started; length `[0,0]` done | C4a–c; hypercovers C4d (effectivity open) | 1 850 + 800, 4 |
| 11.2 (4) hyperdescent, 11.36–11.39 | not started | C7 | 1 000, 2 |
| 11.2 as statements on ∞-categories, 11.12 | blocked | I0–I3a, I5: 8 000 lines; derived Čech nerves: 35 000 more | not in the totals |
| 11.28 blowup squares of `D_qc` | not started | C6 (full faithfulness); the rest with C8 | 300, 1 |
| 11.29, 11.31, 11.32, 11.35 | done | — | — |
| 11.30, 11.33, 11.34 | not started | C5; 11.33–11.34 are not used later | in 11.2 (3) |
| 11.40–11.45 `RΓ(X, WO)` with `F` or `p` inverted | partly done: `W(O)[1/F]` and nilpotents | S2–S4b | 2 700, 6 |
| 12.1–12.3, 12.14, 12.15, 12.18 | partly done: Picard groupoids, `π₀`, `π₁`, `projectiveDeterminant` | P2: the statements on `π₀`, `π₁` | 650, 1 |
| 12.4–12.13, 12.16, 12.17 | blocked | group completion, comparison with spectra; Γ-spaces | not in the totals |

Revision 4 did not re-verify every row marked done. Remarks 4.3, 7.12, 9.3, 11.3–11.5 and 11.13 are comments without a claim to prove, so they have no row. 10.6 has one because it lists questions.

**Totals.** Route to 8.3: 11 250 raw lines, 32 units (rows 8.4–8.9, 8.8 and 8.3: 3 300 + 3 450 + 4 500). All other rows with an estimate, without
the ones marked blocked and without the ∞-categorical statements: about 49 000 raw lines, 100 units. With the measured factor 1.4 the route is
about 16 000 lines and the rest about 70 000. Not included: 5.5–5.7, alterations, parahoric group schemes and the Kottwitz map, K-theory
spectra and group completion, and the ∞-categorical forms (8 000 to 43 000 lines).

*Basis.* For the route: §4. For §§5, 11, 12: `qt/PLAN.md`, section 6, midpoints. For the other rows: number of statements times 300–450 lines, the size of a
unit on the branch; these are the least reliable figures.

---------------------------------------------------------------------------------------------------

## 6. Risks

* **N1.** `pointModuleFunctor` is a pushforward of `bigPresheafFunctor`; its values are `Γ(Spec A, x^*E)` over `A` through `ΓSpecIso`. Prove the value
  and transition lemmas first, and one consumer (R2 or G2) before the rest of the API.
* **R2.** The stack theorem has perfect qcqs test schemes, so the descent datum needs N1a on such schemes. If W2 lands first with ring-level descent data
  at length one, R2 can use it instead.
* **D2b.** The splitting of the index set is the special case `A → A_1, A_2` of D2a.4, so no separate gluing for products is needed. In the case *Equal*
  one needs the Demazure type of `F/ℓ` and `(Q/ℓ)_K ≅ Q_K/ℓ_K`; the latter enters through `detLineAdicEquiv_congr`.
* **P7a** is the largest consumer: it needs G3, G4, P5, P6, N1c in exactly the forms of `Stmts83.lean`. If one of them changes, change the file and rerun it.
* **N1c.** The coherence 4 (`tensorPowMulIso`) is an induction with associators and `eqToHom`. If it is long, prove it on elements: the powers `pow a m` generate the
  values of powers of a line, and all uses are for lines.
* **Upstream.** Main moves in this area (Demazure functor, relative Plücker map, `grassmannianOneIso` landed in December). Before starting G1, L1, L2 search
  main for resolutions, ampleness on Grassmannians and convolution.
* **Roadmap.** The targets are in GeometricSatakeAndFusion §§0.16–0.27, and in the draft PerfectSchemeVDescent; pull requests can cite only what is on
  TauCetiRoadmap main.

## DEFERRED (edits of existing files; not made)

* `WG/Perfect.lean`: make the lattice order and membership available on the values of `perfectWittLatticeFunctor` (the docstring says they are).
* `RingTheory/Filtration/Demazure/*`: D1b puts the quotient filtration `F/P` into a new file `Filtration/Quotient.lean`; `Filtration.baseChange` as a definition would shorten D2a (now `bcFil` in `CheckD2.lean`).
* `Grassmannian/Relative/RankOne.lean`: that `grassmannianOneIso` matches the universal quotient with `O(1)`, if G1 finds it natural to state it there.
