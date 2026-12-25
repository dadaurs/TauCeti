# v-cohomology at Witt length one: proof plan (revision 2, after the referee report)

Target (roadmap §2.3 for m = 1, §2.2 for m = 1, §1.1; BS17 Theorem 4.1(i) for n = 1, Lemma 4.6(i)).

* **T1** (§2.3) `A → B` a v-cover of perfect `F_p`-algebras, `M` finite projective over `A`:
  `0 → M → B⊗M → B⊗B⊗M → …` is exact in all degrees.
* **T2** (§2.2) X = Spec A perfect: `M[0] → RΓ_v(X, P)` is an equivalence, on the site of perfect schemes; and
  the same on the site of all qcqs schemes over X.
* **T3** (§1.1) the fibre sequence `RΓ(Y_perf,P) → RΓ(X_perf,P) ⊕ RΓ(Z_perf,P) → RΓ(E_perf,P)` in `D(Ab)` for an abstract
  blowup square, natural in P. `RΓ` is Zariski cohomology.

What changed in this revision (answers point by point in §9):
1. T3 no longer goes through the v-site. It is a second application of Theorem V, to the cone of two Čech complexes, followed by a
   short argument in the derived category of abelian sheaves on `Y_perf`. The comparison of v-cohomology with Zariski cohomology (old S4), the universe
   lemma, the dense subsite and the iterated slice are not needed for any of T1, T2, T3. They are kept as optional units Z1–Z3.
2. T2 is set up on `PerfectQCQSScheme` (now in the tree). There a perfect scheme is its own perfection, and the sheaf property is **proved**.
3. New machine-checked files: `CoreNU`, `AppNU`, `Cone`, `Tri`, `SheafPerf`, `UnivPerf` (sheaf property), `Prod`.

## 0. Result of the survey

**Recommended: route C, a new elementary proof of T1**, whose main theorem also gives T3. It uses no blowups, no Noetherian induction, no
limits, no sites, no Tor and no coherent cohomology, and has no finiteness hypothesis. State of the scratch files
(`…/scratchpad/coho/`); "proved" means no `sorry` and axioms `propext, Classical.choice, Quot.sound` only:

| file | lines | content | state |
|---|---|---|---|
| `VP.lean` | 238 | valuative induction, `TauCeti.ValuativePred.holds` | proved |
| `Chart.lean` | 232 | the two charts of `gX = fY` in `P¹`, tensored exactness, nil kernel | proved |
| `CoreNU.lean` | 379 | Theorem V: exact up to Frobenius over valuation rings ⟹ exact up to Frobenius | proved |
| `AppNU.lean` | 230 | Amitsur complex of a v-cover of arbitrary `F_p`-algebras | proved |
| `PerfNU.lean` | 169 | T1 in all degrees, in the form of `Suggested.lean`, for flat `M` | proved |
| `Site.lean` | 69 | Cartan's criterion on a site | proved |
| `SheafPerf.lean`, `UnivPerf.lean` | 63, 114 | sites and the sheaf of a bundle; `isSheaf_bundlePresheaf` | sheaf property proved, T2 stated |
| `Prod.lean` | 41 | slices of the perfect site to schemes preserve finite products | proved |
| `Cone.lean` | 146 | cone of complexes of algebras, closed gluing, passage to perfections | proved |
| `Tri.lean` | 103 | recognition of a triangle on an object in degree 0; naturality of δ | proved |
| `StmtsT3.lean`, `StmtsExtra.lean` | – | statements of T3, its inputs, and the optional units | they typecheck, `sorry` |

`Core`, `App`, `Perf`, `Univ`, `Stmts` are the superseded first versions (`Core`: algebra maps and honest exactness only; `Univ`, `Stmts`: the
site `C_p`). Port the `NU` files, not these. Compile with `coho/run.sh <File>`, in the order VP, Chart, CoreNU, AppNU, PerfNU, Site, SheafPerf, UnivPerf, Prod, Cone, Tri, StmtsT3,
StmtsExtra.

Conventions: rings are commutative, `p` prime, `φ(x) = x^p`. For an `A`-algebra `B` put `K⁰ = A`,
`K^{n+1} = B^{⊗_A(n+1)}`, `K^{-1} = 0`; `d` is the alternating sum of unit insertions.

## 1. Route C: the proof

### 1.1 The theorem

**Theorem ♭.** Let `A` be any ring with `p = 0`, `A → B` a v-cover, `z ∈ K^n(B/A)` with `dz = 0`. Then
`z^{p^e} ∈ d K^{n-1}` for some `e` (for `n = 0`: `z` is nilpotent).

Nothing is assumed perfect, reduced, Noetherian or of finite type; `A = 0` is allowed.

*T1 follows.* `d` is a ℤ-combination of ring maps, so in characteristic p it commutes with φ
(`c^p = c` for `c` in the image of ℤ). If A and B are perfect, each `K^n` is perfect
(`Algebra.TensorProduct.perfectRing`), so φ is bijective on `K^n`. If `z^{p^e} = dy`, write `y = u^{p^e}`; then
`z^{p^e} = (du)^{p^e}`, so `z = du`. For flat M apply `-⊗_A M`. If A = 0 all terms are zero. (In Lean
`ExpChar A p` excludes the zero ring, so state the zero ring case with `(p : A) = 0` or treat it by
`Subsingleton`.) ∎

The perfect statement is stable under every base change `A → A'` with `A'` perfect, since v-covers are.
(The passage from "exact up to Frobenius" to "exact on perfections" is `AlgComplex.exact_of_isPRadical` in general; here it is immediate.)

### 1.2 The general statement that is proved

**Theorem V.** Let A be a ring with `p = 0` and `K⁰ → K¹ → …` a complex of A-modules (`K⁰ = 0`; shift the
index) whose terms are commutative A-algebras and whose differentials are ℤ-combinations of **multiplicative** A-linear maps (they need not
preserve 1). Suppose that for every valuation ring V (a domain, any rank, fields included) with a map `A → V`, every cocycle of `V⊗_A K` has a
p-power which is a coboundary. Then every cocycle z of K has `z^{p^e}` a coboundary, and the same holds for `R⊗_A K`, R any A-algebra.

(`CoreNU.lean`: `d_mem` uses `{f | ∀ x y, f (x * y) = f x * f y}`, and `ValExact p` is the hypothesis up to Frobenius. The proof below uses algebra maps only to know that
d commutes with φ, and `f(x^n) = f(x)^n` holds for `n ≥ 1` and f multiplicative; property (val) below holds with some e instead of `e = 0`.) The
relaxation is what makes the theorem apply to cones, whose differentials contain maps such as `(x,y) ↦ (0, x|_E)`.

The statement for `R⊗_A K` is the statement for the complex `R⊗_A K` over R, because
`V⊗_R(R⊗_A K) = V⊗_A K`. Theorem V applies to finite families, to v-hypercovers, and so on.

*Theorem ♭ from Theorem V.* Let `A → V`. Since `A → B` is a v-cover there are `e : V → W` injective and
local, W a valuation ring, and `ψ : B → W` over A. W is torsion-free over V, hence flat, and faithfully
flat because e is local (`RingHom.FaithfullyFlat.of_injective_of_isLocalHom`). So exactness of `V⊗_A K` can
be tested on `W⊗_V(V⊗_A K) = W⊗_A K`. There `h(w⊗b₀⊗b₁⊗…) = wψ(b₀)⊗b₁⊗…` satisfies `hd + dh = 1` (with
the sign convention of `Amitsur.differential`), so the complex is contractible. ∎

Note that B is used only through ψ; no finite presentation and no flat model of B is needed.

### 1.3 Two charts

Let R be **any** ring, `f, g ∈ R`, and
`S₁ = R[x]/(gx−f)`, `S₂ = R[y]/(fy−g)`, `S₁₂ = R[t,t⁻¹]/(gt−f)`, with `x ↦ t`, `y ↦ t⁻¹`.
This is the Čech complex of the closed subscheme `gX = fY` of `P¹_R` (not the strict transform: keeping
the whole `P¹` over `V(f,g)` is what makes the next lemma true without a correction term on `V(f,g)`).

**Lemma 1.** `R → S₁×S₂ → S₁₂ → 0`, second map the difference, is exact.

*Proof.* Surjective: `t^k` comes from S₁ for `k ≥ 0` and from S₂ for `k < 0`. Middle: let `P(x)`, `Q(y)` agree
in S₁₂: `P(t) − Q(t⁻¹) = (gt−f)w`. Write `w = U(t) + t⁻¹V(t⁻¹)` with U, V polynomials. As
`(gt−f)t⁻¹ = −(ft⁻¹−g)`, the element `P(t) − (gt−f)U(t) = Q(t⁻¹) − (ft⁻¹−g)V(t⁻¹)` lies in
`R[t] ∩ R[t⁻¹] = R`; call it r. Then r maps to the class of P and to the class of Q. ∎

**Lemma 2.** For every A-module M (R an A-algebra), `R⊗M → (S₁⊗M)×(S₂⊗M) → S₁₂⊗M → 0` is exact.
*Proof.* Right exactness of ⊗. ∎ (This is why no derived tensor product appears: only right exactness is used,
and the failure of injectivity on the left is controlled by Lemma 3.)

**Lemma 3.** Let C be an A-algebra. If `c ∈ R⊗_A C` dies in `S₁⊗C` and in `S₂⊗C`, then c is nilpotent.
*Proof.* Let 𝔭 be a prime of `R⊗C` with residue field κ. If `g ≠ 0` in κ, then `x ↦ f/g` extends `R → κ` to S₁
and `R⊗C → κ` to `S₁⊗C → κ`; so c dies in κ. If `g = 0` in κ, then `y ↦ 0` extends to S₂ since `f·0 = 0 = g`.
So c lies in every prime. ∎

### 1.4 The predicate

Fix the complex K over A, `i`, and a cocycle `z ∈ K^{i+1}`. For an A-algebra R let
**D(R)**: there are e and `y ∈ R⊗K^i` with `dy = (1⊗z)^{p^e}`.

* **(mono)** `R → R'` an A-algebra map and D(R) imply D(R'). Clear.
* **(zero)** D(0). Clear.
* **(nil)** `I ⊆ nil(R)`, D(R/I) ⟹ D(R). Lift y; `(1⊗z)^{p^e} − dỹ` is in the image of `I⊗K^{i+1}`, a finite sum of
  nilpotents, so killed by some `p^m`-th power; since d commutes with φ, `(1⊗z)^{p^{e+m}} = d(ỹ^{p^m})`.
* **(quot)** 𝔟 the union of a directed set of ideals `𝔟_λ`, D(R/𝔟) ⟹ D(R/𝔟_λ) for some λ. As before, the error is a
  finite sum `Σ b_j⊗k_j` with `b_j ∈ 𝔟`.
* **(union)** S the union of a directed set of subalgebras `S_λ`, D(S) ⟹ D(S_λ) for some λ. Both y and the equation
  `dy = …` live over a finitely generated subalgebra (`TensorProduct.Algebra.exists_of_fg`,
  `TensorProduct.Algebra.eq_of_fg_of_subtype_eq`).
* **(val)** D(V) for valuation rings, by hypothesis.
* **(chart)** for every A-algebra R and `f, g ∈ R`: D(S₁) and D(S₂) imply D(R).
  This uses Theorem V in degree i for all A-algebras (induction on i; for `i = 0`, `K⁰ = 0`).

*Proof of (chart).* After raising to powers there are one e and `y_j ∈ S_j⊗K^i` with `dy_j = (1⊗z)^{p^e}`. Then `y₁−y₂`
is a cocycle in `S₁₂⊗K^i`, so by induction `(y₁−y₂)^{p^k} = dw` with `w ∈ S₁₂⊗K^{i−1}` (for `i = 0` everything is 0). By
Lemma 2, `w = w₁ − w₂` with `w_j ∈ S_j⊗K^{i−1}`. Put `y_j' = y_j^{p^k} − dw_j`. Then `dy_j' = (1⊗z)^{p^{e+k}}`, and
`y₁' = y₂'` in `S₁₂⊗K^i`. By Lemma 2 there is `y ∈ R⊗K^i` mapping to `y₁'` and `y₂'`. Now
`(1⊗z)^{p^{e+k}} − dy` dies in both `S_j⊗K^{i+1}`, so it is nilpotent by Lemma 3, and we conclude as in (nil). ∎

There is no circularity: degree `i+1` over all pairs (A,K) uses degree i over all pairs (R, R⊗K).

### 1.5 Valuative induction

**Theorem I.** Let A be a ring and D a predicate on A-algebras with the seven properties above. Then D(A).

*Proof.* Suppose not.

*Step 0.* If `uv = 0` in R, D(R/u) and D(R/v), then D(R). Use (chart) for `(f,g) = (u,v)`. In `S₁ = R[x]/(vx−u)`,
`u² = u·vx = 0`, so `uS₁` is nil, and `S₁/uS₁` receives R/u; so D(S₁) by (mono), (nil). Symmetrically D(S₂). The same for
`uv ∈ I` and the ring R/I.

*Step 1.* If ¬D(R) and J is an ideal of R, there is a maximal ideal I among the ideals `I ⊆ J` with ¬D(R/I): Zorn and
(quot). Take `R = A`, `J = A`: let P be maximal with ¬D(A/P). P ≠ A by (zero), and P is prime by Step 0. So D(A/I) for
every ideal I strictly containing P.

*Step 2.* `κ = Frac(A/P)`. By Zorn and (union) there is a maximal A-subalgebra `R ⊆ κ` with ¬D(R) (start with the image
of A/P).

*Step 3.* R is a valuation ring of κ. Let `z = f/g`, `f, g ∈ A∖P` (`z = 0` is trivial). By (chart) one of
`S₁ = R[x]/(gx−f)`, `S₂ = R[y]/(fy−g)` fails D; by symmetry say S₁. Let `π : S₁ → κ`, `x ↦ f/g`, and `𝔫 = ker π`. For
`n = N(x) ∈ 𝔫` of degree m, `g^m n` is the image of some `r ∈ R` (substitute `gx = f`), and `r = π(g^m n) = 0`; so
`g^m n = 0`. Claim: ¬D(S₁/𝔫). Let I be maximal among the ideals `I ⊆ 𝔫` with ¬D(S₁/I). If `n ∈ 𝔫∖I`, then D(S₁/(I+n)) by
maximality, and D(S₁/(I+g^m)) because this ring receives `A/(P+g^m)` and `g^m ∉ P`. As `n g^m = 0`, Step 0 gives D(S₁/I), a
contradiction. So `I = 𝔫`. Finally `S₁/𝔫 = R[z] ⊆ κ`, so ¬D(R[z]), and `R[z] = R` by maximality: `z ∈ R`.

*Step 4.* D(R) by (val), a contradiction. ∎

### 1.6 Sanity checks

* `F_p[t³,t⁴] → F_p[t]`: `t⁵` is a cocycle not in A, `(t⁵)^p ∈ A`. Theorem ♭ is sharp: Frobenius is needed.
* `k[ε] → k`: ε dies in B and `ε^p = 0`; the complex is not exact in degree −1 before perfection.
* `A = k[t^{1/p^∞}] → A[1/t] × k` is not a v-cover; (val) fails at `V = A_{(t)}`. The proof uses nothing else.
* Perfect node: Step 0 is the closed pair argument.
* `f = g = 0`: `S₁ = R[x]`, `S₂ = R[y]`, `S₁₂ = R[t^±]`, and Lemma 1 is `H⁰(P¹)=R, H¹(P¹)=0`.
* With the strict transform charts `R[f/g]`, `R[g/f]` Lemma 1 is false (glueing two points of the exceptional fibre
  of a node). Do not "simplify" S₁ to a subring of the fraction field; that comparison is Step 3.

## 2. Coefficients, localization, families

* M flat over A suffices in T1; finite projective is not needed.
* `A[1/d]`: the localized complex is the complex of `A[1/d] → B[1/d]`, by base change; nothing to prove.
* A finite jointly v-covering family `A → B_k` is the v-cover `A → ∏B_k`.
* Witt length m (not part of this task, but now cheap): for C perfect, `0 → C → W_m(C) → W_{m−1}(C) → 0`, first map
  `c ↦ V^{m−1}[c]`, is an exact sequence of groups, natural for ring maps, and `W_m(A)`-linear when A acts on the first C through a
  power of φ. So the complexes `W_m(B_q)` are
  exact by induction on m from T1. For `W = lim W_m` use surjective transition maps. Then ⊗ with a flat module.

## 3. T2: the v-site

**Site.** Let `Perf` be `PerfectQCQSScheme.{u} p` with its v-topology (`Sites/VTopology/Perfect.lean`). It has objects in `Type (u+1)`, homs in `Type u`, and no
cofinal small covers, so `HasSheafify J AddCommGrpCat.{u}` is not available, while `Sheaf.H'` needs coefficients in the hom universe. Use
`Big p := ULiftHom.{u+1} Perf` with the induced topology `J p` and coefficients in `AddCommGrpCat.{u+1}`. In `UnivPerf.lean` all
instances are found or built, also on the slices `Over X` and on the slices of the slices (`HasFiniteProducts (Over Y)`, `HasSheafify`, `EnoughInjectives`, `HasExt`).

**Coefficients.** For `X : Big p` and N finite locally free on X, `F_N : (T → X) ↦ ULift Γ(T, N|_T)` on `Over X` (`PerfSite.bundlePresheaf`, from
`Scheme.Modules.bigPresheaf`). No perfection functor occurs.

**F_N is a sheaf: proved** (`PerfSite.isSheaf_bundlePresheaf`). The steps are
(i) `vect` restricted to Perf is a stack: `PerfectQCQSScheme.isStack_ι_comp_vectPseudofunctor`, so `Hom(𝒪,N)` is a sheaf on the slice;
(ii) `(q.op.toPseudofunctor.comp F).presheafHom ≅ (Over.post q).op ⋙ F.presheafHom` (`presheafHomCompIso`, from `pullHom_toPseudofunctor_comp`);
(iii) `vect ⊂ qcoh ⊂ modules` (`StrongTrans.presheafHomIsoOfFullyFaithful` twice) and `Scheme.Modules.bigPresheafCompForgetIso`;
(iv) `Over.post` of the ULiftHom equivalence is continuous (`CoverPreserving.overPost`, `compatiblePreservingOfFlat`); (v) `Presieve.isSheaf_comp_uliftFunctor` and
`Presheaf.isSheaf_iff_isSheaf_forget`.
No sheaf on all of `Big p` is needed: everything below happens on the site `Over X`, and Cartan's criterion is applied to that site.

**Proposition C (Cartan on a site; proved in `Site.lean`).** Let B be a class of objects of a site, F an abelian sheaf.
Suppose every covering sieve S of `X ∈ B` admits a covering `f : T → X` by one object such that
(a) there are `g_i : V_i → T` with `f g_i ∈ S` and `G(T) = ∏G(V_i)` for every abelian sheaf G;
(b) all fibre powers `T×_X…×_X T` are in B; (c) the Čech complex of F for f is exact in positive degrees.
Then `H^{n+1}(X,F) = 0` for `X ∈ B`.
*Proof.* Induction on n. A class x dies on a covering sieve S
(`InjectiveResolution.cohomologyPresheaf_equalizerSieve_zero_mem`). By (a) it dies on T
(`InjectiveResolution.cohomologyPresheaf_eq_zero_of_isLimit_restrictions`). By induction the groups `H^{k+1}`, `k < n`,
vanish on the fibre powers, so (c) gives `x = 0`
(`TauCeti.CategoryTheory.cohomologyPresheaf_eq_zero_of_cechExactAt` on the slice). ∎
Warning: one cannot ask `f ∈ S`. A sieve containing `T_k → X` for all k need not contain `∐T_k → X`; hence (a).

**Vanishing for 𝒪 on `Over X`, X affine.** B = objects `Y → X` with Y affine (`isAffineOver`). Let `Y = Spec A` in B and S a covering sieve.
* *The cover.* S contains a finite v-surjective family `X_k → Y` of perfect schemes (`PerfectQCQSScheme.mem_vTopology_iff`). Refine each `X_k` by a finite affine open cover
  (open subschemes of perfect schemes are perfect: `Scheme.IsPerfect.of_etale`); the composite family `V_j → Y` is v-surjective and lies in S. Let T be the coproduct
  `Spec ∏ B_j`, perfect by `Scheme.IsPerfect.of_openCover`. `A → B = ∏ B_j` is a v-cover: `QCQSCharPScheme.singleton_sigmaDesc_mem_vPrecoverage_iff` and
  `singleton_mem_vPrecoverage_iff_isVCover_appTop`.
* *(a).* For a sheaf G on `Over X` the map `G(T) → ∏ G(V_j)` is bijective. Direct proof: the `V_j → T` form a covering (Zariski); a family `(s_j)` is compatible, because for
  `a : W → V_i`, `b : W → V_j` equal in T either `i = j` and `a = b` (`V_i → T` is a monomorphism), or `i ≠ j` and W is empty, and then G(W) is a singleton since the
  empty sieve covers W (`PerfectQCQSScheme.mem_vTopology_iff` with n = 0; `bot_mem_vTopology` is the version on `C_p`). So `Presieve.IsSheafFor` for the arrows gives existence and uniqueness. This is short and avoids the hypotheses of
  `Presieve.preservesProduct_of_isSheafFor` (initial object and universal coproduct in the slice). Then `IsLimit` of the fan in `AddCommGrpCat` follows
  from the bijection by reflecting along `forget`.
* *(b) and (c).* The functor `toSchemes X Y : Over Y ⥤ Over Y.obj` (schemes over Y) is the composite of the iterated slice equivalence, `Over.post` of the ULiftHom equivalence and
  `Over.post` of the inclusion of Perf. **It preserves finite products: proved** (`Prod.lean`): `Over.post F` preserves the terminal object always, and binary products
  when F preserves pullbacks (`PreservesLimitsOfShape.overPost`, `PreservesLimitsOfShape.ofWidePullbacks`), then `PreservesFiniteProducts.of_preserves_binary_and_terminal`.
  Hence the chosen power of T in the slice goes to the power of `Spec B` over `Spec A`, which is `Spec B^{⊗(m+1)}` (`algSpecTensorIsoProduct`), so it is affine: (b).
  For (c) apply `Functor.exactAt_cechComplexFunctor_obj_comp_iff` to `G = toSchemes X Y`, the family `T` and `Q = 𝔾_a ⋙ uliftFunctor`. The presheaf `F_𝒪` on `Over Y` is
  `G.op ⋙ Q` through `Γ(T, h^*𝒪) ≅ Γ(T,𝒪)` (`pullbackObjUnitIso`); naturality is one lemma, since `bigSectionsRestrict` is semilinear and sends 1 to 1. By
  `singletonCechTermIso`, `singletonCech_d_comp_termIso_hom`, `gaTensorSectionIso` the complex is the Amitsur complex of `A → B`, exact by T1; `uliftFunctor` is exact.
* *Empty Y* (A = 0): all terms of the complex are zero. Treat it first, since T1 is stated with `ExpChar`.

**Vanishing for N.** N is a retract of `𝒪^r` on X affine. `N ↦ F_N` is an additive functor (`Scheme.bigPresheafFunctor`), so `F_N` is a retract of `F_𝒪^r` as a sheaf on `Over X`, and
`H^{n+1}(F_N)` is a retract of `H^{n+1}(F_𝒪)^r = 0`. No Čech computation with coefficients and no comparison with a global sheaf is needed.

**Degree zero and the derived form.** `H⁰(F_N) = F_N(X) = Γ(X,N) = M`, as `Over.mk (𝟙 X)` is terminal. With `RΓ_v(X,-)` the right derived functor of sections over the terminal object, the map
`M[0] → RΓ_v(X, F_N)` is the unit `rightDerivedFunctorSingleUnit`; it is an isomorphism because it is so on homology (`rightDerivedFunctorHomologyIso`; degree 0: left exactness;
degrees > 0: the vanishing). This is T2 on Perf. (M appears as `ULift M`.)

**The site of all qcqs schemes.** For `X ∈ C_p` consider `ι_X : Perf/X_perf → C_p/X`, `(T → X_perf) ↦ (T → X_perf → X)`. It is fully faithful, since maps from a perfect
T to X and to `X_perf` agree, and cover-dense, since `T_perf → T` is a covering; so it is a dense subsite, and `T ↦ T_perf` is right adjoint to it. The presheaf `F'_N(T) = Γ(T_perf, N)` restricts to
`F_N` along ι_X, and it is a sheaf by the same proof as above with `isPrestack_perfection_comp_vectPseudofunctor_vTopology`. Pushforward along a dense subsite is an equivalence, so its higher derived functors
vanish and `Sheaf.H.lerayEdge_bijective_of_isZero_rightDerived`, applied to the adjoint equivalence of sheaf categories (`Functor.IsDenseSubsite.sheafEquiv`) with the constant sheaves compared by
`Functor.pushforwardContinuousSheafificationCompatibility`, gives `H^n(Perf/X_perf, F_N) ≅ H^n(C_p/X, F'_N)`. (The ready-made form `lerayEdge_sheafAdjunctionContinuous_bijective` does not apply: it asks that ι_X be a final functor, and a non-perfect T over X
has in general no map over X to a perfect scheme.)

## 4. T3: excision, from Theorem V

Let (E,X,Z,Y) be an abstract blowup square of schemes in which p = 0: `f : X → Y` proper, `i : Z → Y` a closed immersion, `E = X×_YZ`, f an isomorphism off Z. **No other hypothesis**: not
Noetherian, not qcqs. Write `'` for perfections. P is finite locally free on Y'.

### 4.1 Affine base

Let `Y = Spec A`, `Z = Spec A/I`, `(U_j)_{j∈J}` a finite affine open cover of X. X is separated, so all `U_σ = ∩_k U_{σ(k)}` are affine. Consider the complexes of algebras
`P : 0 → A → C⁰(𝔘,𝒪_X) → C¹(𝔘,𝒪_X) → …`, `Q : 0 → A/I → C⁰(𝔘∩E,𝒪_E) → …` with `C^m = ∏_σ Γ(U_σ)` over all maps `σ : Fin(m+1) → J`, the restriction `b : P → Q`, and its cone
`K^n = P^n × Q^{n−1}`, `d(x,y) = (dx, bx − dy)`.
All differentials are ℤ-combinations of multiplicative A-linear maps. (`Cone.lean`: `cone`; there E denotes Q shifted by one, `E.K (n+1) = Q.K n`.)

**Lemma G (closed gluing; proved, `AlgComplex.frobExact_cone`).** Let `P → S`, `P → Q` be maps of complexes of algebras with a common further quotient T: `S → T`, `Q → T`, a commutative square. Suppose
S and T are exact, `S → T` is onto, `P → S×_TQ` is onto, and elements of P dying in S and Q are nilpotent. Then every cocycle of the cone of `P → Q` has a p-power which is a coboundary.
*Proof.* Let `dx = 0`, `bx = dy`. Then `x|_S = dw`. The element `w|_T − y|_T` is a cocycle, so it is dv; lift v to S and subtract its differential from w, so that `w|_T = y|_T`. Let u ∈ P map to (w,y).
Then `x − du` dies in S and Q, so `(x−du)^{p^k} = 0`, and `(x,y)^{p^k} = ((du)^{p^k}, (bu)^{p^k}) = d(u^{p^k}, 0)`. ∎

**Lemma X.** K satisfies the hypothesis of Theorem V.
*Proof.* Let V be a valuation ring with a map `A → V`. The terms of `V⊗_AK` are `R_σ = V⊗_AΓ(U_σ) = Γ((U_σ)_V)` and `R_σ/IR_σ`.
*Case IV = 0.* `V⊗b` is an isomorphism; Lemma G applies with S = T = 0.
*Case IV ≠ 0.* The generic point of Spec V maps into `Y∖Z`, where f is an isomorphism, so it lifts to X. By the valuative criterion (`IsProper`,
`UniversallyClosed.eq_valuativeCriterion`) there is `s : Spec V → X` over Y. Put `S_σ = Γ(Spec V, s^{-1}U_σ)`, `S = (0 → V → ∏S_j → …)`, `T = S/IS`.
– *S, T exact:* the closed point of Spec V lies in some `s^{-1}U_{j₀}`, which is then all of Spec V. So `s^{-1}U_{(j₀,σ)} = s^{-1}U_σ` and `(hx)_σ = x_{(j₀,σ)}` is a contraction, compatible with I.
– *`R_σ → S_σ` is onto:* s defines a section `Spec V → X_V` of a separated morphism, a closed immersion, and `(U_σ)_V` is affine open. Hence `S → T` is onto, and `P → S×_TQ` is onto: given
(s,e) with equal images in `S_σ/IS_σ`, lift e to r ∈ R_σ; then `s − r|_S ∈ IS_σ`, which is the image of `IR_σ`; correct r by it. In the index of A itself: S = P = V.
– *Nil kernel:* `X_V = s(Spec V) ∪ E_V` as sets, because off `V(IV)` the map `X_V → Spec V` is an isomorphism with inverse s. So a function on `(U_σ)_V` vanishing on both closed subschemes
lies in every prime. ∎

**Corollary X′.** For `Y` affine: (0) `0 → O(Y') → O(X')⊕O(Z') → O(E') → 0` is exact; (n ≥ 1) `H^n(X',𝒪) → H^n(X', e'_*𝒪_{E'}) = H^n(E',𝒪)` is bijective. The same for P.
*Proof.* K is exact up to Frobenius by Theorem V. The perfected cone K′, with terms `∏Γ(π^{-1}U_σ)`, is perfect in each degree and `K → K'` is p-radical in each degree (finite products), so K′ is exact
(**proved**: `AlgComplex.exact_of_isPRadical`). X′ is separated over the affine Y′, and the `π^{-1}U_σ` are affine, so H^n(X',M) is the Čech cohomology of M for quasi-coherent M,
naturally in M (`homologyMap_comp_homologyCechComplexIsoCohomology_hom`). Apply this to `𝒪_{X'} → e'_*𝒪_{E'}`; `C(𝔘', e'_*𝒪_{E'})` is `C(𝔘'∩E',𝒪_{E'})`. Exactness of the cone at index ≥ 3 (index of `cone`: K⁰ = 0, K¹ = A) says that
this map of Čech complexes is bijective on H^n, n ≥ 1, and exactness at the indices 1, 2 is (0): injective, middle; the surjectivity in (0) is exactness at index 3 for cocycles (0,y), y ∈ C⁰(E). For P on the affine Y′: P is a
retract of `𝒪^r` and all maps are additive and natural in P. ∎

Only naturality in the coefficient module on the fixed scheme X′ is used. No compatibility of Čech complexes with pullback of cohomology is needed.

### 4.2 The triangle

`D(S)` is the derived category of abelian sheaves on S. For `t : T → S` let `Φ(T) = Rt_* (t^*P)[0]`, contravariant in T over S (`T3.Phi`, `T3.res`; composites by
`Functor.rightDerivedFunctorCompIsoOfAdjunction`, since `t^{-1}` is exact), and `P[0] → Φ(T)` the unit (`T3.unit`).

**Theorem T3 (`T3.excision`).** There is exactly one δ making `P[0] → Φ(X') ⊕ Φ(Z') → Φ(E') –δ→ P[1]` a distinguished triangle in `D(Y')`, the second map being the difference of restrictions.
*Proof.* By the following lemma. **Lemma Tr (proved, `existsUnique_distinguished`).** Let A be an object of an abelian category, `B, D ∈ D^{≥0}`, `u : A[0] → B`, `v : B → D`, `uv = 0`, such that `0 → A → H⁰B → H⁰D → 0` is exact and
`H^n(v)` is an isomorphism for n > 0. Then exactly one δ makes (u,v,δ) distinguished. (Existence: v factors through the cone of u, and the factorization is an isomorphism on homology. Uniqueness: `Hom(A[1],D) = 0`.)
*Hypotheses.* `Φ(T) ∈ D^{≥0}` (`isGE_rightDerivedFunctor_obj`). `H^nΦ(T) = R^nt_*(t^*P)` (`rightDerivedFunctorHomologyIso`) is the sheaf associated with `V ↦ H^n(t^{-1}V, t^*P)`
(`sheafHigherDirectImageObjIsoSheafify`). For n > 0, `H^nΦ(Z') = 0`, since preimages of affine opens in Z′ are affine. As `e'_*` is exact, `Φ(X') → Φ(E')` is `Rf'_*` of `M[0] → (e'_*e'^*M)[0]`, `M = f'^*P`; so on
H^n it is the sheafification of `H^n(f'^{-1}V, M) → H^n(f'^{-1}V, e'_*e'^*M)`, which is bijective for V in the basis `V = π^{-1}V₀`, `V₀ ⊂ Y` affine open (Corollary X′ for the square over V₀,
`IsAbstractBlowupSquare.restrict`). Degree 0: exactness of `0 → P → f'_*M ⊕ i'_*i'^*P → e''_*(…) → 0` is checked on the same basis by X′(0). ∎

**Naturality in P.** `u` and `v` are natural in P. For a map `P → P₁` the square with δ commutes by **`mor₃_comp_of_subsingleton` (proved)**, as `Hom(P[1], Φ₁(E')) = 0`. So the triangle is functorial in P.

**The sequence of §1.1.** `RΓ(Y',-)` is triangulated and `RΓ(Y', Rt_*-) = RΓ(T,-)` (`T3.RGcomp`, defined in `StmtsExtra.lean`). Apply it: a distinguished triangle in `D(Ab)`,
`RΓ(Y',P) → RΓ(X',P)⊕RΓ(Z',P) → RΓ(E',P) →`, natural in P. For opens V of Y′ use `RΓ(V,-)`; restriction `RΓ(Y') → RΓ(V)` is a natural transformation of triangulated functors, which is the compatibility with
restriction to opens. The long exact sequence with the groups `Scheme.Modules.Cohomology` comes from `Hom(ℤ[0],-)`, by `singleFunctorCompHypercohomologyShiftIso` and `rightDerivedFunctorCompHypercohomologyShiftIso`.

The Rees algebra, finiteness of proper cohomology, the computation of `H^i(U_perf,𝒪)` as a Frobenius colimit and the Noetherian hypothesis disappear. The first bullet of §1.1 (Frobenius colimit) is a statement of its own; if it is wanted as a
target it is a separate unit, not listed here.

*Checks.* X = ∅, Z = Y_red: the cone is `A → A/I`, I nil, exact up to Frobenius. Blowup of the plane at the origin: `H¹(X') = H¹(E') = H¹(P¹_perf,𝒪) = 0`. f = id: `E = Z`, both augmented Čech complexes are exact, hence so is the cone.
Properness is used twice: separatedness (affine intersections, s_V a closed immersion) and the existence part of the valuative criterion.

### 4.3 The v-form (not needed)

In `C_p` an abstract blowup square is a Mayer–Vietoris square for the v-topology: injectivity from `IsAbstractBlowupSquare.ofArrows_pairArrows_mem_vTopology`; for surjectivity the condition on `X×_YX` follows from
`eqOrFactorsThru_mem_vTopology`. `MayerVietorisSquare.sequence_exact` then gives a long exact sequence of groups on one slice. It says nothing about Zariski cohomology of X, Z, E without units Z1–Z3 and an identification of the restricted sheaf on the iterated slice, so it is not a
proof of §1.1, and it is not a unit.

## 5. The other routes

### 5.1 Route A: the v-site, excision first, then vanishing

Work on the site of finite type schemes over a Noetherian `F_p`-ring. Excision for one blowup `X = Bl_I(Spec A)`,
`J = I𝒪_X`: `H^i(X,J^r) = 0` for `i > 0`, `r ≥ r₀` (Serre; on the branch
`IdealSheafData.exists_forall_subsingleton_cohomology_tensor_pow`). The colimit along φ of `0 → J^{p^e} → 𝒪_X → 𝒪_{V(J^{p^e})} → 0` gives
`H^i(X_perf) = H^i(E_perf)` for `i > 0`, and `H⁰(X_perf) → H⁰(E_perf)` is onto. (For blowups the finiteness of proper cohomology in the roadmap is
not needed; general proper X would need it.)
*Vanishing.* Let i > 0 be minimal such that `H^i_v(A,𝒪_perf) ≠ 0` for some A; by Noetherian induction α ∈ H^i_v(A) dies on all proper closed
subschemes. A nondomain is excluded by the Mayer–Vietoris sequence of two closed subschemes. For a domain, α dies on an fppf cover of some
`X = Bl_I` (`exists_blowup_flat_refinement_of_isVCover`). As `H^j_v` of affines vanishes for `0 < j < i`, flat descent shows
`α|_X ∈ H^i_{Zar}(X_perf)`. Its restriction to `H^i_{Zar}(E_perf) ⊆ H^i_v(E)` is 0 because `α|_Z = 0`; so `α|_X = 0` by excision, and α comes
from `H^{i−1}_v(E)/(H^{i−1}_v(X)+H^{i−1}_v(Z)) = 0`. Then two limit arguments remove finiteness, and T1 follows from T2.
This is correct, and it is the roadmap route. *Cost:* Čech/Leray comparison for fppf and Zariski, cohomology of perfections as
colimits, excision, induction, two limits: 2500–4000 lines. *Reused from §2.1:* uniform vanishing, `NoetherianInduction` only as a pattern (its theorem
is about pseudofunctors), `VCoverRefinement`, `VCoverStage`, `VTopologyBlowupSquare`.

### 5.2 Route B: Amitsur complexes and closure properties

Call `A → B` (perfect rings) *good* if its augmented Amitsur complex `K(B/A)` is exact.

**B1 (Tor independence without Tor).** Let `N^•` be an exact complex of A-modules bounded on the left or not, whose terms are perfect
A-algebras, and C a perfect A-algebra. Then `N^•⊗_A C` is exact. *Proof.* `C = Q/J`, Q a perfection of a polynomial ring over A, flat over A, and J
radical. `N⊗Q` is exact with perfect terms. For `f ∈ Q` the ideal `J_f = √(f)` is flat (`flat_frobeniusRootIdeal`) and `J_f⊗C' → C'` is injective for
reduced `C'` (`frobeniusRootIdeal_subtype_rTensor_injective`); so `0 → J_f⊗N → N → N/J_fN → 0` is exact, and `N/J_fN` is exact with perfect terms. Repeat
for finitely many f, and take the directed union over finite subsets of J. ∎ (Bounded complexes also follow from
`isZero_Tor_succ_of_perfectRing`; unbounded ones do not, which is why B1 is stated this way.)
**B2 (double complexes).** `D^{p,q}`, `p,q ≥ −1`, all rows exact and all columns `p ≥ 0` exact ⟹ the column `p = −1` is exact. *Proof.*
With `Z^p` the kernel complexes, `0 → Z^p → D^{p,•} → Z^{p+1} → 0` is exact, so `H^q(Z⁰) = H^{q−1}(Z¹) = … = 0`. ∎
**B3.** *Base change:* K(B/A) exact ⟹ K(B⊗C/C) exact, C perfect: B1. *Refinement:* `A → B → C`, `A → C` good ⟹ `A → B` good: apply B2 to
`C^{⊗p+1}⊗K(B/A)`; columns p ≥ 0 split as B maps to C, rows are `B^{⊗q}⊗K(C/A)`, exact by B1. *Composition:* `A → B`, `B → C` good ⟹ `A → C` good:
`B → B⊗_AC` is good as `B → C` factors through it; use B2 with `B^{⊗p+1}⊗K(C/A)`. *Local on the base:* `A → A'` and `A' → A'⊗B` good ⟹ `A → B` good, by
composition and refinement. *Limits:* filtered colimits of good maps are good (exactness of colimits). *Cancellation* `A → B`, `A → C` good
⟹ `B → C` good is false (`A → A×A → A`, projection).
**B4 (blowups).** A₀ a Noetherian domain, I ≠ 0, X its blowup, 𝔘 a finite affine cover. By the computation in 5.1 and T1 in degree 0,
`A → ∏O(U_j)×A/I → ∏O(U_jk)×∏O(U_j∩E) → …` (perfected) is exact. Tensor it with K(B/A): rows exact by B1; columns exact, by fppf refinement on
the U-terms and by Noetherian induction and base change on the terms over V(I). So `K(B/A)` is exact by B2.
Correct as well. *Cost:* 1200–2000 lines (B1, B2, comparison of Serre vanishing with a Čech complex, induction, limits). It is strictly longer than
route C and proves less (perfect rings only).

### 5.3 Route C′: from descent of vector bundles

Let `z ∈ B⊗B⊗M` be a 1-cocycle. It defines a unipotent descent datum on `B⊗(M⊕A)`; it is effective by §2.1, say from E, and by descent of
morphisms `0 → M → E → A → 0` is a complex, exact because it is so over B (E → A is onto as `Spec B → Spec A` is; the kernel K is finite
projective and `M → K` is an isomorphism after ⊗B, hence an isomorphism by descent of its inverse). It splits, so z is a coboundary. This gives `H¹ = 0` only.
**It does not extend to `H²`:** a 2-cocycle is a gerbe, not a bundle. `H¹ = 0` for all covers does not formally give `H² = 0` (for the étale
sheaf 𝔾_m on local rings `H¹ = 0`, while H² is the Brauer group), and dimension shifting by `𝒪 → f_*𝒪_B` leaves the class of bundles since `B/A` is not flat. So this is
not a proof of T1.

### 5.4 Comparison

| | T1 | T2, T3 | hypotheses met | state |
|---|---|---|---|---|
| A | after T2 | 2500–4000 lines | Noetherian first | nothing |
| B | 1200–2000 lines | T2 as C, T3 as C | Noetherian first | nothing |
| **C** | **1300 lines, unpolished** | **1700–2400 lines, of which 470 proved** | **any `F_p`-algebra** | **T1, Cartan, sheaf property, cone and triangle lemmas proved** |

T2 and T3 by unit: S2 180 (proved), S3 300–450, S4 150–250; E1 200–300, E2 200–300, E3 100–150 (proved: 146 lines with `Cone`), E4 200–300, E5 90 (proved), E6 250–350. The optional units Z1–Z3 are another 500–800.

What C reuses from the branch: `RingHom.IsVCover`, `VTopology.lean`, `VTopology/Perfect.lean`, the stack theorem (only its prestack half, for S2), `AbstractBlowupSquare.lean`, the perfection functor. It does **not** need §§1.5–1.9.
It reproves degree 0 (`RingTheory/Perfect/VCoverDescent.lean`, `RingTheory/RingHom/VCoverEqualizer.lean`) by other means; see DEFERRED.

## 6. Inventory (checked with `#check` in `Names.lean`)

*Mathlib:* `AdjoinRoot.liftAlgHom`, `LaurentPolynomial.invert`, `rTensor_exact`, `TensorProduct.prodLeft`, `TensorProduct.Algebra.exists_of_fg`,
`TensorProduct.Algebra.eq_of_fg_of_subtype_eq`, `TensorProduct.AlgebraTensorModule.cancelBaseChange`, `Ideal.ker_algebraMap_residueField`,
`Ideal.quotientKerEquivRange`, `DoubleQuot.quotQuotEquivQuotSupₐ`, `Subalgebra.coe_iSup_of_directed`, `Module.FaithfullyFlat.lTensor_reflects_exact`,
`Module.Flat.rTensor_exact`, `Function.Exact.iff_of_ladder_linearEquiv`, `zorn_le_nonempty₀`, `sub_pow_char_pow`,
`GrothendieckTopology.MayerVietorisSquare.mk'`, `.sequence_exact`, `Sheaf.H`, `Sheaf.H'`.
Mathlib has no Čech-to-derived comparison on a site and no v-covers.

*TauCeti, before this branch (and on upstream):* `RingHom.IsVCover` with `.isStableUnderBaseChange`, `.comap_surjective`, `.of_faithfullyFlat`, `.isPure`;
`RingHom.FaithfullyFlat.of_injective_of_isLocalHom`; `TauCeti.Amitsur.{cochain, differential, complex, complex_d, differential_comp,
indexedDifferential, tensorPowerDifferential, tensorPowerEquiv, tensorPowerEquiv_differential, indexedTensorEquiv_differential, exactAt_complex_succ}`;
`PiTensorProduct.{reindexAlgEquiv, optionAlgEquiv, subsingletonAlgEquiv}`; `Algebra.TensorProduct.perfectRing`; `TauCeti.{flat_frobeniusRootIdeal,
frobeniusRootIdeal_subtype_rTensor_injective, subtype_rTensor_injective_of_isRadical, isZero_Tor_succ_of_perfectRing}`;
`TauCeti.CategoryTheory.cohomologyPresheaf_eq_zero_of_cechExactAt`; `InjectiveResolution.{cohomologyPresheaf_equalizerSieve_zero_mem,
cohomologyPresheaf_eq_zero_of_isLimit_restrictions}`; `GrothendieckTopology.cohomologyPresheafFunctorOverIso`; `Sheaf.cohomologyPresheafObjIsoOverH`;
`Sheaf.H.lerayEdge_bijective_of_isZero_rightDerived`; `Functor.sheafHigherDirectImageObjIsoSheafify`; `TauCeti.CategoryTheory.cohomologyPresheafObjIsoSheafCongr`;
`AlgebraicGeometry.{singletonGaCechTensorIso, singletonGaCechAmitsurIso}`; `Functor.exactAt_cechComplexFunctor_obj_comp_iff`;
`Scheme.Modules.bigPresheaf`, `Scheme.bigPresheafFunctor`. Cartan's criterion exists only for topological spaces
(`TauCeti.Topology.subsingleton_H'_succ_of_isCechAcyclicOn`).

*Added in this revision:* Mathlib `Presieve.isSheaf_comp_uliftFunctor`, `CoverPreserving.overPost`, `compatiblePreservingOfFlat`, `Functor.IsDenseSubsite.sheafEquiv`,
`Functor.pushforwardContinuousSheafificationCompatibility`, `UniversallyClosed.eq_valuativeCriterion`, `PreservesLimitsOfShape.overPost`, `Pretriangulated.complete_distinguished_triangle_morphism`. TauCeti
`Functor.{rightDerivedFunctorSingleUnit, rightDerivedFunctorHomologyIso, rightDerivedFunctorCompIsoOfAdjunction, isGE_rightDerivedFunctor_obj, rightDerivedFunctorCompHypercohomologyShiftIso}`,
`singleFunctorCompHypercohomologyShiftIso`, `Scheme.Modules.{homologyCechComplexIsoCohomology, homologyMap_comp_homologyCechComplexIsoCohomology_hom, bigPresheafCompForgetIso, bigSectionsRestrict}`,
`Scheme.Hom.cohomologyPushforwardIsoOfIsAffineHom`, `singletonCechTermIso`, `singletonCech_d_comp_termIso_hom`, `gaTensorSectionIso`, `algSpecTensorIsoProduct`,
`Pseudofunctor.LocallyDiscreteOpToCat.pullHom_toPseudofunctor_comp`, `StrongTrans.presheafHomIsoOfFullyFaithful`, `Sheaf.H.lerayEdge_sheafAdjunctionContinuous_bijective`, `ColimitPerfection.isPRadical`.
This branch: `PerfectQCQSScheme` with `vTopology`, `mem_vTopology_iff`, `isStack_ι_comp_vectPseudofunctor`; `Scheme.IsPerfect.{of_etale, of_openCover}`, `Scheme.isPerfect_iff_perfectRing_affineOpens`,
`Scheme.isPullback_perfection`; `IsAbstractBlowupSquare.{restrict, isIso_morphismRestrict, isClosedImmersion_fst}`;
`QCQSCharPScheme.isPrestack_perfection_comp_vectPseudofunctor_vTopology`.

*This branch:* `QCQSCharPScheme` with `perfection`, `vTopology`, `mem_vTopology_iff`, `affineCover`, `sigma`, `singleton_sigmaDesc_mem_vPrecoverage_iff`;
`IsAbstractBlowupSquare.{ofArrows_pairArrows_mem_vTopology, eqOrFactorsThru_mem_vTopology}`; `ColimitPerfection.map_isVCover`; `IsVSurjective.perfection`;
`Scheme.specColimitPerfectionIsoPerfection`; `RingHom.IsVCover.{injective_algebraMap_of_perfectRing, isEffective_of_perfectRing, exact_mk_one_amitsur_d₀_of_perfectRing}`;
`isPrestackFor_perfection_comp_vectPseudofunctor_specMap`; for routes A, B: `exists_blowup_flat_refinement_of_isVCover`, `exists_forall_subsingleton_cohomology_tensor_pow`,
`IsNoetherianRing.induction_on_quotient`, `isStackFor_singleton_specMap_of_isNoetherianRing_of_finiteType`.

*refs/upstream/main:* same v-cover files as before the branch (`RingHom/VCover.lean`, `RingHom/ArcCover.lean`, `Limits/Affine/VCover.lean`), no exactness of Amitsur
complexes beyond the faithfully flat case, no v-site. `Cech/Leray.lean` is `Cech/Leray/Basic.lean` there.

## 7. Units, in order

All displayed statements typecheck in scratch. C1–C5, S1, S2, E3, E5 are proved there in this form up to names and packaging.
Everything is in universe u unless stated.

**C1. `TauCeti/RingTheory/Valuation/AlgebraInduction.lean`** (new). Inputs: Mathlib. Easy; port `VP.lean`.
```lean
structure ValuativePred (A : Type u) [CommRing A]
    (D : ∀ (R : Type u) [CommRing R] [Algebra A R], Prop) : Prop where
  mono : ∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra A R] [Algebra A S],
    (R →ₐ[A] S) → D R → D S
  zero : ∀ (R : Type u) [CommRing R] [Algebra A R] [Subsingleton R], D R
  nil : ∀ (R : Type u) [CommRing R] [Algebra A R] (I : Ideal R), I ≤ nilradical R →
    D (R ⧸ I) → D R
  quot : ∀ (R : Type u) [CommRing R] [Algebra A R] (c : Set (Ideal R)), c.Nonempty →
    DirectedOn (· ≤ ·) c → D (R ⧸ sSup c) → ∃ I ∈ c, D (R ⧸ I)
  union : ∀ (K : Type u) [Field K] [Algebra A K] (c : Set (Subalgebra A K)), c.Nonempty →
    DirectedOn (· ≤ ·) c → D (sSup c : Subalgebra A K) → ∃ B ∈ c, D B
  chart : ∀ (R : Type u) [CommRing R] [Algebra A R] (f g : R),
    D (AdjoinRoot (C g * X - C f)) → D (AdjoinRoot (C f * X - C g)) → D R
  val : ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Algebra A V], D V
theorem ValuativePred.holds (h : ValuativePred A D) : D A
```
To do: `mem_of_maximal` (Step 3) is **over** the limit (53 lines), `holds` is at 47–48. Split off: vanishing of `D` on `S ⧸ (I ⊔ (g^m))`, the kernel lemma, and the
construction of the `ValuationSubring`.

**C2. `TauCeti/RingTheory/Polynomial/ProjectiveLineChart.lean`** (new; the placement agent should look for a home near existing `P¹` files). Inputs: Mathlib.
Easy; port `Chart.lean`. `exact_tensor` is at 47–48 lines: split it. Replace the deprecated `Polynomial.ext`, `if_neg`, `TensorProduct.induction_on`. Declarations `left`, `right : _ →ₐ[R] R[T;T⁻¹] ⧸ _`, and
```lean
lemma surj_tensor (w : Overlap f g ⊗[A] M) : ∃ s t,
    ((left f g).toLinearMap.restrictScalars A).rTensor M s -
      ((right f g).toLinearMap.restrictScalars A).rTensor M t = w
lemma exact_tensor {s t} (h : ((left f g).toLinearMap.restrictScalars A).rTensor M s =
      ((right f g).toLinearMap.restrictScalars A).rTensor M t) :
    ∃ r : R ⊗[A] M,
      ((Algebra.ofId R (AdjoinRoot (C g * X - C f))).toLinearMap.restrictScalars A).rTensor M r = s ∧
      ((Algebra.ofId R (AdjoinRoot (C f * X - C g))).toLinearMap.restrictScalars A).rTensor M r = t
lemma isNilpotent_of_tensor {c : R ⊗[A] B}
    (h₁ : Algebra.TensorProduct.map ((Algebra.ofId R (AdjoinRoot (C g * X - C f))).restrictScalars A)
      (AlgHom.id A B) c = 0)
    (h₂ : Algebra.TensorProduct.map ((Algebra.ofId R (AdjoinRoot (C f * X - C g))).restrictScalars A)
      (AlgHom.id A B) c = 0) : IsNilpotent c
```

**C3. `TauCeti/RingTheory/Valuation/FrobeniusExact.lean`** (new). Inputs: C1, C2. Easy; port `CoreNU.lean`.
```lean
structure AlgComplex (A : Type u) [CommRing A] where
  K : ℕ → Type u
  [ring : ∀ n, CommRing (K n)]
  [alg : ∀ n, Algebra A (K n)]
  d : ∀ n, K n →ₗ[A] K (n + 1)
  d_mem : ∀ n, d n ∈ AddSubgroup.closure {f : K n →ₗ[A] K (n + 1) | ∀ x y, f (x * y) = f x * f y}
  d_d : ∀ n x, d (n + 1) (d n x) = 0
def ValExact (p : ℕ) (L : AlgComplex A) : Prop := ∀ (V : Type u) [CommRing V] [IsDomain V]
  [ValuationRing V] [Algebra A V] (n : ℕ) (z : V ⊗[A] L.K (n + 1)), (L.d (n + 1)).baseChange V z = 0 →
    ∃ (e : ℕ) (y : V ⊗[A] L.K n), (L.d n).baseChange V y = z ^ p ^ e
theorem exists_pow_mem_range (p : ℕ) [Fact p.Prime] (i : ℕ) : ∀ {A : Type u} [CommRing A]
    (L : AlgComplex A) (_ : (p : A) = 0) (_ : Subsingleton (L.K 0)) (_ : L.ValExact p)
    (z : L.K (i + 1)) (_ : L.d (i + 1) z = 0), ∃ (e : ℕ) (y : L.K i), L.d i y = z ^ p ^ e
```
To do: split `dies_of_chart` (47–48 lines: common primitive on the overlap; conclusion). `sub_pow_p`, `subsingleton_tensor` may exist in better form. Remove the unused section variable `[Fact p.Prime]`
from `tmul_pow_pow`, `Dies.mono`, `dies_of_quot`, `dies_of_fg` and unused simp arguments. Chart, Core and Perf have lines over 100 characters.
The structure is used by C4 **and by E2, E3**, so it stays public.

**C4. `TauCeti/RingTheory/Flat/Amitsur/VCover.lean`** (new). Inputs: C3, `Flat/Amitsur/Indexed.lean`, `RingHom/VCover.lean`. Easy; port `AppNU.lean`. (The contraction
`absorb` along `ψ : B →ₐ[A] W` generalizes `tensorProductMulLeft_comp_lTensor_differential_succ`, the case W = B: put it in its own file `Flat/Amitsur/Contraction.lean`.)
```lean
theorem exists_differential_eq_pow (p : ℕ) [Fact p.Prime] (hp : (p : A) = 0)
    (h : (algebraMap A B).IsVCover) (n : ℕ) (z : ⨂[A] _ : Fin (n + 2), B)
    (hz : tensorPowerDifferential (R := A) B (n + 1) z = 0) :
    ∃ (e : ℕ) (y : ⨂[A] _ : Fin (n + 1), B), tensorPowerDifferential (R := A) B n y = z ^ p ^ e
theorem exists_algebraMap_eq_pow (p : ℕ) [Fact p.Prime] (hp : (p : A) = 0)
    (h : (algebraMap A B).IsVCover) (z : ⨂[A] _ : Fin 1, B)
    (hz : tensorPowerDifferential (R := A) B 0 z = 0) :
    ∃ (e : ℕ) (a : A), algebraMap A (⨂[A] _ : Fin 1, B) a = z ^ p ^ e
theorem isNilpotent_of_algebraMap (p : ℕ) [Fact p.Prime] (hp : (p : A) = 0)
    (h : (algebraMap A B).IsVCover) (a : A) (ha : algebraMap A (⨂[A] _ : Fin 1, B) a = 0) :
    ∃ e, a ^ p ^ e = 0
```

**C5. `TauCeti/RingTheory/Perfect/AmitsurVCover.lean`** (new; or merged with the degree 0 file of unit N3). Inputs: C4, `Perfect/TensorProduct.lean`, `PiTensorProduct/Equiv.lean`. Easy;
port `PerfNU.lean`. Context `[ExpChar A p] [PerfectRing A p] [ExpChar B p] [PerfectRing B p] [Module.Flat A M]`, `M : Type w`.
```lean
theorem exact_differential_of_isVCover (h : (algebraMap A B).IsVCover) (n : ℕ) :
    Function.Exact (differential (R := A) B M n) (differential (R := A) B M (n + 1))
theorem exact_augmentation_of_isVCover (h : (algebraMap A B).IsVCover) :
    Function.Exact (TensorProduct.mk A B M 1) (differential (R := A) B M 0)
theorem injective_augmentation_of_isVCover (h : (algebraMap A B).IsVCover) :
    Function.Injective (TensorProduct.mk A B M 1)
theorem exactAt_amitsur_succ_of_isVCover (h : (algebraMap A B).IsVCover) (n : ℕ) :
    (complex (R := A) B M).ExactAt (n + 1)
```
**This is T1**, with the signatures of `Suggested.lean`. If N3 has landed the two degree 0 statements, keep only the first and last here.

**S1. `TauCeti/CategoryTheory/Sites/SheafCohomology/Cech/Cartan.lean`** (new). Inputs: `Cech/Detection.lean`, `AcyclicResolution.lean`, `DisjointSections.lean`, `Over.lean`. Easy; port `Site.lean`.
```lean
theorem subsingleton_H'_succ_of_forall_cech_exactAt (B : ObjectProperty C) (F : Sheaf J AddCommGrpCat.{v})
    (hcov : ∀ X, B X → ∀ S ∈ J X, ∃ (T : C) (f : T ⟶ X),
      Sieve.generate (Presieve.singleton f) ∈ J X ∧
      (∃ (ι : Type v) (V : ι → C) (g : ∀ i, V i ⟶ T), (∀ i, S (g i ≫ f)) ∧
        ∀ G : Sheaf J AddCommGrpCat.{v},
          Nonempty (IsLimit (Fan.mk (G.obj.obj (op T)) fun i ↦ G.obj.map (g i).op))) ∧
      (∀ m : ℕ, B (∏ᶜ fun _ : Fin (m + 1) ↦ Over.mk f).left) ∧
      ∀ n : ℕ, ((cechComplexFunctor fun _ : PUnit.{v + 1} ↦ Over.mk f).obj
        (F.over X).obj).ExactAt (n + 1))
    (n : ℕ) (X : C) (hX : B X) : Subsingleton (F.H' (n + 1) X)
```

**S2. `TauCeti/AlgebraicGeometry/Sites/VTopology/BundleSheaf.lean`** (new). The category `Big p`, its topology `J p`, the instances, `bundlePresheaf`, its sheaf property, and the functor to schemes. Inputs:
`VTopology/Perfect.lean`, `Descent/Perfection/VStack/Perfect.lean`, `Sites/Big/Module.lean`. Easy; port `SheafPerf.lean`, `UnivPerf.lean`, `Prod.lean`. `presheafHomCompIso` goes to `CategoryTheory/Sites/Descent/`, and
`preservesFiniteProducts_post` to `CategoryTheory/Limits/`, in files of their own.
```lean
abbrev Big := ULiftHom.{u + 1} (PerfectQCQSScheme.{u} p)
def J : GrothendieckTopology (Big.{u} p)
def presheafHomCompIso {S : D} (M N : F.obj (.mk (op (q.obj S)))) :
    (q.op.toPseudofunctor.comp F).presheafHom (S := S) M N ≅
      (Over.post (X := S) q).op ⋙ F.presheafHom (S := q.obj S) M N
def bundlePresheaf (X : Big.{u} p) (N : (ULiftHom.objDown X).obj.Modules) :
    (Over X)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}
theorem isSheaf_bundlePresheaf (hN : Scheme.Modules.isFiniteLocallyFree _ N) :
    Presheaf.IsSheaf ((J.{u} p).over X) (bundlePresheaf X N)
theorem preservesFiniteProducts_post [HasPullbacks C] (F : C ⥤ D)
    [PreservesLimitsOfShape WalkingCospan F] (X : C) : PreservesFiniteProducts (Over.post (X := X) F)
def toSchemes (X : Big.{u} p) (Y : Over X) : Over Y ⥤ Over (ULiftHom.objDown Y.left).obj
instance : PreservesFiniteProducts (toSchemes X Y)
```
Make `N ↦ bundleSheaf X N` an additive functor on finite locally free modules here (needed in S3).

**S3. `TauCeti/AlgebraicGeometry/Cohomology/VTopology/Affine.lean`** (new). Inputs: C5, S1, S2, `Cech/AffineTensor.lean`, `Cech/Singleton.lean`, `Cech/Functor.lean`. Medium, 300–450 lines. Proof: §3. Split it into: the affine
cover T; the product decomposition (a); the Čech complex (b), (c); the retract argument.
```lean
def isAffineOver (X : Big.{u} p) : ObjectProperty (Over X) := fun Y ↦ IsAffine (ULiftHom.objDown Y.left).obj
theorem subsingleton_H'_bundleSheaf (hN : Scheme.Modules.isFiniteLocallyFree _ N) (n : ℕ) (Y : Over X)
    (hY : isAffineOver X Y) : Subsingleton ((bundleSheaf X N hN).H' (n + 1) Y)
theorem subsingleton_H_bundleSheaf [IsAffine (ULiftHom.objDown X).obj]
    (hN : Scheme.Modules.isFiniteLocallyFree _ N) (n : ℕ) : Subsingleton ((bundleSheaf X N hN).H (n + 1))
```
Prove the first for X affine by the retract argument; for general X restrict to Y (`Sheaf.cohomologyPresheafObjIsoOverH`), or state it only for X affine: only the second is used. The application of S1 to the site `Over X` typechecks with all its instances
(`UnivPerf.lean`). Pitfall: `singletonGaCechTensorIso` indexes by `PUnit.{u+1}`, S1 by `PUnit.{u+2}`; use the universe generic lemmas of `Cech/Singleton.lean` and `gaTensorSectionIso`, not
`singletonGaCechAmitsurIso` itself.

**S4. `TauCeti/AlgebraicGeometry/Cohomology/VTopology/Derived.lean`** (new). Inputs: S3, `RightDerivedFunctor/Homology.lean`. Medium, 150–250 lines. Degree zero `H_zero_equiv : (bundleSheaf X N hN).H 0 ≃+ Γ(N, ⊤)`; the unit
`M[0] ⟶ RΓ_v(X, F_N)` is an isomorphism; the comparison with the site of `C_p` over X (last paragraph of §3, own file). **S3 and S4 together are T2.**

**E1. `TauCeti/AlgebraicGeometry/Morphisms/AbstractBlowupSquare/Valuation.lean`** (new; directory with the existing file if a reviewer asks). Inputs: `AbstractBlowupSquare.lean`, Mathlib `ValuativeCriterion`. Medium, 200–300 lines. Lemma X, geometric part.
```lean
theorem exists_section (h : IsAbstractBlowupSquare e q f i) (V : Type u) [CommRing V] [IsDomain V]
    [ValuationRing V] (b : Spec (.of V) ⟶ Y) (hb : b (⊥ : PrimeSpectrum V) ∉ Set.range i) :
    ∃ (s : Spec (.of V) ⟶ X) (hs : s ≫ f = b), ∀ x : ↥(pullback f b),
      x ∈ Set.range (pullback.lift s (𝟙 _) (by simp [hs]) : Spec (.of V) ⟶ pullback f b) ∨
        pullback.fst f b x ∈ Set.range e
```
Second statement of the unit: for an affine open U of X, `V ⊗[A] Γ(X,U) → Γ(Spec V, s ⁻¹ᵁ U)` is surjective, and an element dying there and in the quotient by I is nilpotent.

**E2. `TauCeti/AlgebraicGeometry/Cohomology/Cech/Algebra.lean`** (new). Inputs: C3, E1. Medium, 200–300 lines. The ring-valued Čech complex and Lemma X.
```lean
def cechAlg (r : A →+* Γ(X, ⊤)) {ι : Type} [Finite ι] (U : ι → X.Opens) : AlgComplex A
```
with `K 0 = PUnit`, `K 1 = A`, `K (m + 2) = ∀ σ : Fin (m + 1) → ι, Γ(X, ⨅ k, U (σ k))`, `d (m + 2)` the alternating sum of the ring maps `x ↦ (σ ↦ res (x (σ ∘ k.succAbove)))` (as in `augComplex` of C4). To prove: the contraction when one
`U j₀ = ⊤`; `V ⊗[A] (cone …)` is the cone of the base changes (`TensorProduct.prodRight`, finite products); and `ValExact p` of the cone of the restriction from X to E.

**E3. `TauCeti/RingTheory/Valuation/FrobeniusCone.lean`** (new). Inputs: C3. Easy; port `Cone.lean`.
```lean
def cone (P E : AlgComplex A) (b : ∀ n, P.K n →ₐ[A] E.K (n + 1))
    (hb : ∀ n x, b (n + 1) (P.d n x) = E.d (n + 1) (b n x)) : AlgComplex A
theorem frobExact_cone (hp : (p : A) = 0) (P E S T : AlgComplex A) … : (cone P E b hb).FrobExact p
theorem exact_of_isPRadical (hp : (p : A) = 0) (hp' : (p : A') = 0) (L : AlgComplex A) (L' : AlgComplex A')
    (ι : ∀ n, L.K n →+* L'.K n) (hι : ∀ n x, ι (n + 1) (L.d n x) = L'.d n (ι n x))
    (hrad : ∀ n z, ∃ (k : ℕ) (x : L.K n), ι n x = z ^ p ^ k) (hker : ∀ n x, ι n x = 0 → IsNilpotent x)
    (hperf : ∀ n, Function.Bijective fun x : L'.K n ↦ x ^ p) (h : L.FrobExact p) (n : ℕ) :
    Function.Exact (L'.d n) (L'.d (n + 1))
```
(E2 uses `cone`; so land E3 before E2.) The unused `FrobExact.surj` of the scratch file can be dropped.

**E4. `TauCeti/AlgebraicGeometry/Cohomology/Perfection/ExcisionAffine.lean`** (new). Inputs: C3, E2, E3, `Cech/Basic.lean`, `Frobenius/Perfection.lean`. Medium, 200–300 lines. Corollary X′.
```lean
theorem isPRadical_fromPerfection_app (hX : (p : Γ(X, ⊤)) = 0) (U : X.Opens) (hU : IsAffineOpen U) :
    IsPRadical ((X.fromPerfection p hX).app U).hom p
theorem exact_sections (h : IsAbstractBlowupSquare e q f i) [IsAffine Y] … : -- injective, exact, surjective
theorem bijective_cohomologyMap (h : IsAbstractBlowupSquare e q f i) [IsAffine Y] …
    (P : (Y.perfection p hY).Modules) (hP : Scheme.Modules.isFiniteLocallyFree _ P) (n : ℕ) :
    Function.Bijective ((cohomologyFunctor (X.perfection p hX) (n + 1)).map
      ((pullbackPushforwardAdjunction (e.perfection p hE hX)).unit.app
        ((pullback (f.perfection p hX hY)).obj P)))
```
(full signatures in `StmtsExtra.lean`). The first is not in the tree; it follows from the construction of the perfection over an affine open (`perfectionCover`) and `ColimitPerfection.isPRadical`.

**E5. `TauCeti/Algebra/Homology/DerivedCategory/SingleTriangle/Recognition.lean`** (new). Inputs: Mathlib. Easy; port `Tri.lean`; `existsUnique_distinguished` must be split (homology of the factorization; uniqueness).
```lean
lemma mor₃_comp_of_subsingleton {T T' : Triangle C} (hT : T ∈ distTriang C) (hT' : T' ∈ distTriang C)
    (hz : Subsingleton (T.obj₁⟦(1 : ℤ)⟧ ⟶ T'.obj₃)) (a : T.obj₁ ⟶ T'.obj₁) (b : T.obj₂ ⟶ T'.obj₂)
    (c : T.obj₃ ⟶ T'.obj₃) (h₁ : T.mor₁ ≫ b = a ≫ T'.mor₁) (h₂ : T.mor₂ ≫ c = b ≫ T'.mor₂) :
    T.mor₃ ≫ a⟦(1 : ℤ)⟧' = c ≫ T'.mor₃
theorem existsUnique_distinguished (A : C) {B D : DerivedCategory C} (u : (singleFunctor C 0).obj A ⟶ B)
    (v : B ⟶ D) [B.IsGE 0] [D.IsGE 0] (huv : u ≫ v = 0) … :
    ∃! w : D ⟶ ((singleFunctor C 0).obj A)⟦(1 : ℤ)⟧, Triangle.mk u v w ∈ distTriang (DerivedCategory C)
```

**E6. `TauCeti/AlgebraicGeometry/Cohomology/Perfection/Excision.lean`** (new, probably two files: `Φ` and its functoriality; the theorem). Inputs: E4, E5, `RightDerivedFunctor/{Comp/Basic,TStructure,Homology}.lean`, `HigherDirectImage.lean`. Medium, 250–350 lines. **This is T3.**
```lean
theorem excision (h : IsAbstractBlowupSquare e q f i) (hE : (p : Γ(E, ⊤)) = 0) (hX : (p : Γ(X, ⊤)) = 0)
    (hZ : (p : Γ(Z, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) (P : (Y.perfection p hY).Modules)
    (hP : Scheme.Modules.isFiniteLocallyFree _ P)
    (e' : Over.mk ((e ≫ f).perfection p hE hY) ⟶ Over.mk (f.perfection p hX hY))
    (q' : Over.mk ((e ≫ f).perfection p hE hY) ⟶ Over.mk (i.perfection p hZ hY))
    (he' : e'.left = e.perfection p hE hX) (hq' : q'.left = q.perfection p hE hZ) :
    ∃! δ, Triangle.mk (biprod.lift (unit P (Over.mk (f.perfection p hX hY)))
        (unit P (Over.mk (i.perfection p hZ hY))))
      (biprod.desc (res P e') (- res P q')) δ ∈ distTriang (DerivedCategory (Ab (Y.perfection p hY)))
```
The equations for e', q' are essential: another map `E' → X'` over Y' need not give a triangle. `Phi`, `unit`, `res` are as in `StmtsT3.lean` (all defined there, without `sorry`). Lemmas to prove on the way: `unit P T' = unit P T ≫ res P a` and `res` of a composite (hence `uv = 0`); naturality of both in P; `Φ(e')` is `Rf'_*` of the coefficient map.
Then the corollaries of §4.2: functoriality of the triangle in P, the triangle in `D(Ab)` by `RGcomp`, the version for opens, and the long exact sequence of the groups `Cohomology`.

**Optional units: v-cohomology is Zariski cohomology for all qcqs X.** Not needed for §§1.1, 2.2, 2.3. (The comparison in roadmap §4.6 is on perfect affines, where T2 suffices.) Do them only if a later target asks.

*Z1, universe lemma. `TauCeti/Topology/Sheaves/Cohomology/ULift.lean`.* 150–250 lines.
```lean
def uliftSheaf (X : TopCat.{u}) : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤
    Sheaf (Opens.grothendieckTopology (TopCat.of (ULift.{u + 1} X))) AddCommGrpCat.{u + 1}
def HUliftEquiv (X : TopCat.{u}) (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (n : ℕ) :
    Sheaf.H.{u} F n ≃+ Sheaf.H.{u + 1} ((uliftSheaf X).obj F) n
theorem HUliftEquiv_naturality (φ : F ⟶ G) (n : ℕ) (x : Sheaf.H.{u} F n) :
    HUliftEquiv X G n (Sheaf.H.map φ n x) = Sheaf.H.map ((uliftSheaf X).map φ) n (HUliftEquiv X F n x)
```
Lifting the space as well as the coefficients puts the right side in `TopCat.{u+1}`, where `HasSheafify`, `EnoughInjectives`, `HasExt` are the standard instances (the statement typechecks); on `Opens X` with
`AddCommGrpCat.{u+1}` they are not found. *Proof.* Let L be `uliftSheaf X`. It is exact (`shortExact_map_sheafCompose_addCommGrpCat_uliftFunctor`), fully faithful, and carries ℤ to ℤ (`preservesSheafification_addCommGrpCat_uliftFunctor`, and
Opens X ≅ Opens (ULift X)). Define the map as `Ext.mapExactFunctor L` followed by this identification; it is natural in F and compatible with connecting maps. Degree 0: L is fully faithful. If I is injective, it is flasque; L(I) is flasque, because its restriction maps are `ULift` of those of I; so
`H^{n+1}(L I) = 0` (flasque vanishing, `Flasque/Basic.lean`, in universe u+1). Embed F in an injective I with quotient Q and compare the two long exact sequences: `H⁰(I) → H⁰(Q) → H¹(F) → 0` and `H^{n+1}(Q) ≅ H^{n+2}(F)`. Induct on n. ∎

*Z2, the direct image. `…/VTopology/ZariskiSite.lean`.* 150–250 lines. X in Perf, `X^ = ULift X`, `Q ⊂ Opens X^` the quasi-compact opens. `ω : Q → Over X`, `U ↦ (U → X)`, preserves finite limits (X is quasi-separated, and X ∈ Q) and coverings. `Q → Opens X^` is a dense subsite (quasi-compact opens form a basis), so
`Sh(Q) ≌ Sh(Opens X^)` (`Functor.IsDenseSubsite.sheafEquiv`). Let `pf : Sh(Over X) → Sh(Q) ≌ Sh(Opens X^)` and `pb` its left adjoint, exact as ω is flat. Constant sheaves: `pb ℤ = ℤ`, by `Functor.sheafPullbackConstantSheafIso` for ω and
`pushforwardContinuousSheafificationCompatibility` for the dense subsite. These are all the inputs of `Sheaf.H.lerayEdge_bijective_of_isZero_rightDerived`: that theorem is about an arbitrary adjunction `pb ⊣ pf` with `pb` exact and a map `c : ℤ → pb ℤ`, so no
separate invariance of `Sheaf.H` along `Q → Opens X^` is needed. X is perfect, so the homeomorphism `X_perf → X` does not occur either.

*Z3, the comparison. `…/VTopology/Zariski.lean`.* 200–300 lines.
```lean
def bundleSheafHEquiv (X : Big.{u} p) (N : (ULiftHom.objDown X).obj.Modules)
    (hN : Scheme.Modules.isFiniteLocallyFree _ N) (n : ℕ) :
    (bundleSheaf X N hN).H n ≃+ TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology N n
```
*Proof.* `pf F_N = L(N)`, by the sections over quasi-compact opens (`bijective_bigSectionsRestrictLE_ι`). `R^i pf F_N` corresponds under the equivalence to the sheaf on Q associated with `U ↦ H^i_v(U, F_N)` (`sheafHigherDirectImageObjIsoSheafify`), zero for i > 0 because affine opens are a basis (S3). So
`lerayEdge : H^n(X^, L N) → H^n(F_N)` is bijective; compose with Z1.
*Naturality.* In N: `lerayEdge_naturality` and `HUliftEquiv_naturality`. For `a : X₁ → X` in Perf the statement is that the square with `Scheme.Hom.cohomologyPullback a N n` and the pullback `H^n(F_N) → H^n(F_N|_{X₁}) = H^n(F_{a^*N})` commutes; it uses
`lerayEdge_comp_apply` for the two composites of morphisms of sites `Over X₁ → Over X → Opens X^` and `Over X₁ → Opens X₁^ → Opens X^`, and the iterated slice equivalence to identify the restriction of `F_N`. State both with the unit; a bare `≃+` for each X is not enough.

**Dependencies.** C1, C2 → C3 → C4 → C5. S1, S2 have no inputs from the C units. C5, S1, S2 → S3 → S4. C3 → E3 → E2 (also E1 → E2) → E4; E4, E5 → E6. E1, E5 are independent. Z1 independent; S3, Z1, Z2 → Z3. The two chains S and E do not meet.
**Order.** 1. C1–C5 (T1; port), and at the same time S1, S2, E5 (ports). 2. E3 (port), E1. 3. S3, S4 (T2) and E2, E4, E6 (T3), in parallel. 4. Z1–Z3 only on demand.

## 8. DEFERRED (edits to existing files; not to be made in these units)

* `RingTheory/Perfect/VCoverDescent.lean` proves degrees −1 and 0 for A perfect and B only reduced. For B perfect they are special cases of C5. The versions with B reduced
  follow from C4 too: if `z ∈ B` has `z^{p^e} = a ∈ A` and `a = b^{p^e}`, then `(z−b)^{p^e} = 0`, so `z = b`. So C4 could replace the universal homeomorphism argument
  there and most of `RingHom/VCoverEqualizer.lean`. Decide after C5 lands.
* The roadmap text of §§1.1, 2.2, 2.3 describes route A. The user may want to replace the Rees algebra bullets of §1.1 by Theorem V. T1 would then precede T2, and §1.1 would
  follow from Theorem V directly; the present "Needs" of §2.2 and §2.3 point the other way.
* `Amitsur/Complex.lean`: `tensorProductMulLeft_comp_lTensor_differential_succ` is the case `W = B` of `absorb_comp_succ`.

## 9. Answers to the referee

1. *Universe comparison.* Agreed: it was missing. T3 no longer uses it. It is the optional unit Z1, with a statement that typechecks and a proof. Lifting the space together with the coefficients removes the instance problem.
2. *Quasi-compact opens.* Agreed that `cohomologyPresheafObjIsoSheafCongr` does not apply. An invariance lemma for `Sheaf.H` along a dense subsite is however not needed: the Leray theorem takes an arbitrary adjunction, so the equivalence of sheaf categories is absorbed in `pf` (Z2,
   where the adjunction and the constant sheaves are listed). On Perf the homeomorphism `X_perf → X` is gone.
3. *Naturality of S4.* Agreed. Not needed for T3 now: the maps in T3 are Zariski restriction maps by construction (`T3.res`). For Z3 both naturality statements are part of the unit.
4. *Slice identification; T3 not stated.* Agreed. The v-form is no longer the source of T3 (§4.3), and T3 is stated: `T3.excision`, with its corollaries in E6.
5. *Global sheaf property.* Agreed that it had no owner. It is not needed: Cartan's criterion is applied to the site `Over X` (instances checked), where the sheaf property is proved, and the retract argument stays on `Over X`. The only comparison left is `F_𝒪 = toSchemes.op ⋙ 𝔾_a ⋙ ulift` on `Over Y`, listed in S3(c).
   (The referee's lemma, sheaf on every slice ⟹ sheaf, is correct; nothing uses it.)
6. *S2 misplaced the work.* Agreed. All three steps are now proved (`SheafPerf.lean`, `UnivPerf.lean`), with `bigPresheafCompForgetIso` and the global stack instance.
7. *S3 (a), (b).* (a) is written out in §3. `Presieve.preservesProduct_of_isSheafFor` asks for an initial object and a colimit cofan in the slice; the direct argument is shorter. (b) follows from `Prod.lean` and `algSpecTensorIsoProduct`.
8. *S3 (c), finite products.* Agreed; proved by the referee's route in `Prod.lean`.
9. *Fallback.* Agreed, removed. It is not needed.
10. *Overclaim.* Agreed. §4.2 now gives the triangle in the derived category, its uniqueness and its naturality; S4 is the statement `M[0] ≅ RΓ_v`, on Perf, and the comparison with `C_p`. S4, E1, E2, E4, E6 are **not proved**.
11. *Unit order.* Fixed: the S and E chains are independent.
12. *Cost.* Agreed; new estimates by unit in §5.4.
13. *Cleaning of C1–C3.* Added to the units.

Remaining risks. (i) E2: the bookkeeping of base change for finite products of tensor products. If it is heavy, state Theorem V's hypothesis through maps to the complexes S, T, E over V instead of an isomorphism `V⊗K ≅ cone`. (ii) E6: the identification of `H^n(Φ(e'))` with a map of cohomology
presheaves, i.e. naturality of `sheafHigherDirectImageObjIsoSheafify` in the coefficient sheaf; the tree has only the isomorphism for one F. The alternative is to go through `rightDerivedFunctorHomologyIso`, natural in F, and to test isomorphisms on stalks or on the sections over the basis.
(iii) S4: `F'_N` on `C_p/X` needs the proof of the sheaf property repeated with the perfection functor in place of the inclusion; make `presheafHomCompIso` serve both.
