# v-cohomology at Witt length one: proof plan

Target (roadmap §2.3 for m = 1, §2.2 first bullet, §1.1; BS17 Theorem 4.1(i) for n = 1).

* **T1** (§2.3) `A → B` a v-cover of perfect `F_p`-algebras, `M` finite projective over `A`:
  `0 → M → B⊗M → B⊗B⊗M → …` is exact in all degrees.
* **T2** (§2.2) `H^i_v(Spec A, M) = 0` for `i > 0`.
* **T3** (§1.1) Mayer–Vietoris sequence for an abstract blowup square.

## 0. Result of the survey

**Recommended: route C, a new elementary proof of T1.** It uses no blowups, no Noetherian induction, no
limits, no sites, no Tor and no coherent cohomology, and has no finiteness hypothesis. It is
**already machine checked** in scratch, without `sorry`, axioms `propext, Classical.choice, Quot.sound`:

| scratch file (`…/scratchpad/coho/`) | lines | content |
|---|---|---|
| `VP.lean` | 238 | valuative induction, `TauCeti.ValuativePred.holds` |
| `Chart.lean` | 232 | the two charts of `gX = fY` in `P¹`, tensored exactness, nil kernel |
| `Core.lean` | 368 | `TauCeti.AlgComplex.exists_pow_mem_range`: exact over valuation rings ⟹ exact up to Frobenius |
| `App.lean` | 227 | Amitsur complex of a v-cover of arbitrary `F_p`-algebras |
| `Perf.lean` | 169 | T1 in all degrees, in the form of `Suggested.lean`, for flat `M` |
| `Site.lean` | 69 | Cartan's criterion on a site, the abstract half of T2 |
| `Univ.lean`, `Stmts.lean` | – | statements of T2, T3 on the v-site; they typecheck, proofs are `sorry` |
| `Names.lean` | – | `#check` of every library name cited here |

Compile with `coho/run.sh <File>` (order VP, Chart, Core, App, Perf; Site, Univ, Stmts, Names).
What is left for T1 is cleaning: splitting long proofs, naming, the module header, docstrings.
T2 needs two more units of moderate size. T3 follows from T2, for **all** qcqs bases, not only Noetherian.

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

### 1.2 The general statement that is proved

**Theorem V.** Let A be a ring with `p = 0` and `K⁰ → K¹ → …` a complex of A-modules (`K⁰ = 0`; shift the
index) whose terms are commutative A-algebras and whose differentials are ℤ-combinations of A-algebra
maps. Suppose `V⊗_A K` is exact for every valuation ring V (a domain, any rank, fields included) with a map
`A → V`. Then every cocycle z has `z^{p^e}` a coboundary, and the same holds for `R⊗_A K`, R any A-algebra.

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
* **(val)** D(V) for valuation rings, by hypothesis, with `e = 0`.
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

**Universes.** `QCQSCharPScheme.{u} p` has objects in `Type (u+1)` and homs in `Type u`, and the v-topology has no
cofinal small covers, so `HasSheafify J AddCommGrpCat.{u}` is not available. `Sheaf.H'` in Mathlib needs coefficients
in the hom universe. Use `Big p := ULiftHom.{u+1} (QCQSCharPScheme.{u} p)` with the induced topology, and
coefficients in `AddCommGrpCat.{u+1}`. `Univ.lean` checks that all instances are found (`HasSheafify`,
`WEqualsLocallyBijective`, `EnoughInjectives`, `HasExt`, and the same on the slices).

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

**T2 for 𝒪.** `F(U) = Γ(U_perf, 𝒪)`.
1. *Sheaf.* The branch has the v-prestack property of `U ↦ Vect(U_perf)`. So `Hom(𝒪,𝒪)` is a v-sheaf on every slice, and it is
   F. (Or directly: Zariski sheaf, plus T1 in degrees −1 and 0 for affine v-covers.)
2. *Class B:* affine objects. A covering sieve contains a finite v-surjective family `X_k → X` (`mem_vTopology_iff`);
   refine by finite affine covers (`affineCover`), and let T be the coproduct (`sigma`), affine, a single v-cover
   (`singleton_sigmaDesc_mem_vPrecoverage_iff`). (a) holds since the inclusions of a finite coproduct are a disjoint Zariski
   covering. If X is empty, T is empty and G(∅) = 0, the empty product. (b): fibre products of affines are affine.
3. *(c).* Let `X = Spec A`, `T = Spec B`. The functor `Over X → Over X_perf` preserves finite products since perfection
   preserves pullbacks (instance in `VTopology.lean`). `X_perf = Spec A_perf` (`specColimitPerfectionIsoPerfection`), and
   `A_perf → B_perf` is a v-cover (`ColimitPerfection.map_isVCover`). With
   `Functor.exactAt_cechComplexFunctor_obj_comp_iff` and `singletonGaCechTensorIso` the Čech complex is the Amitsur complex
   of `A_perf → B_perf`, exact by T1. Then apply the exact functor `uliftFunctor`. Shortcut that avoids
   `A_perf`: the complex is `colim_φ` of the Amitsur complex of `A → B`, and Theorem ♭ says exactly that this
   colimit is exact.

**T2 for M.** On `Over X`, X affine, put `F_N(Y) = Γ(Y_perf, N|_{Y_perf})` for a finite locally free N on X_perf
(`bundlePresheaf` in `Stmts.lean`, from `Scheme.Modules.bigPresheaf`). N is a retract of `𝒪^r`, and `N ↦ F_N` is an additive functor
(`Scheme.bigPresheafFunctor`), so F_N is a retract of `F_𝒪^r`, and `H^{n+1}` is a retract of `H^{n+1}(X,F_𝒪)^r = 0`. ∎
No Čech computation with coefficients is needed. If A is perfect, X_perf = X and N is the bundle of M.

**All qcqs X.** Let ε be the comparison from the v-site of X to its Zariski site of quasi-compact opens. `R^iε_*F_N` is
the sheafification of `U ↦ H^i_v(U, F_N)` (`Functor.sheafHigherDirectImageObjIsoSheafify`), which is 0 on affine opens for `i > 0`.
So `H^i_v(X,F_N) = H^i(X_perf, N)` (`Sheaf.H.lerayEdge_bijective_of_isZero_rightDerived`).

## 4. T3: excision, from T2

**Lemma E.** In `C_p` an abstract blowup square (E,X,Z,Y) is a Mayer–Vietoris square for the v-topology, i.e.
`G(Y) → G(X)×_{G(E)}G(Z)` is bijective for every v-sheaf G of sets.
*Proof.* Injective: `{X,Z}` covers Y (`IsAbstractBlowupSquare.ofArrows_pairArrows_mem_vTopology`). Surjective: let (x,z) agree on E.
Compatibility on `Z×_YZ = Z` is trivial, on `X×_YZ = E` it is given. On `P = X×_YX`, P is covered by maps `h : W → P` with
`p₁h = p₂h` or with `W → Y` factoring through Z (`eqOrFactorsThru_mem_vTopology`). In the first case the restrictions of `p₁^*x`, `p₂^*x`
agree. In the second, `p_jh` factors through `E = X×_YZ` over the same map `W → Z`, and both restrictions equal `z|_W`. ∎
`E → X` is a monomorphism, so `MayerVietorisSquare.mk'` applies, and Mathlib gives the long exact sequence
`… → H^i_v(Y) → H^i_v(X)⊕H^i_v(Z) → H^i_v(E) → H^{i+1}_v(Y) → …` (`MayerVietorisSquare.sequence_exact`), natural in the coefficients.
With §3 this is the sequence of roadmap §1.1 for a bundle P on `Y_perf`, for every abstract blowup square in `C_p`. The Noetherian
hypothesis, the Rees algebra, finiteness of proper cohomology and the reduction to `P = 𝒪` disappear.

*Alternative without sites, affine Y, 𝒪:* the total complex of `O(Y) → Č(𝔘,𝒪_X)×O(Z) → Č(𝔘∩E,𝒪_E)` for a finite affine cover 𝔘 of X
is a complex as in Theorem V if "A-algebra maps" is relaxed to multiplicative A-linear maps (only compatibility with φ is used).
Over a valuation ring V with `IV ≠ 0`, properness gives a section s of `X_V`, `X_V = s(Spec V) ∪ E_V`, and s factors through one member of
𝔘 as V is local; closed gluing then contracts the complex up to φ. If `IV = 0`, `E_V = X_V` and `Z_V = Spec V`. This needs the
hypothesis of Theorem V weakened to "exact up to Frobenius" (the proof is unchanged). Use it only if the universe
comparison in unit S4 proves painful.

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
| B | 1200–2000 lines | as C | Noetherian first | nothing |
| **C** | **1300 lines, unpolished** | **600–1000 lines** | **any `F_p`-algebra** | **T1 and Cartan proved** |

What C reuses from the branch: `RingHom.IsVCover`, `VTopology.lean`, `VTopologyBlowupSquare.lean`, perfection functor. It does **not** need §§1.5–1.9.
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

*This branch:* `QCQSCharPScheme` with `perfection`, `vTopology`, `mem_vTopology_iff`, `affineCover`, `sigma`, `singleton_sigmaDesc_mem_vPrecoverage_iff`;
`IsAbstractBlowupSquare.{ofArrows_pairArrows_mem_vTopology, eqOrFactorsThru_mem_vTopology}`; `ColimitPerfection.map_isVCover`; `IsVSurjective.perfection`;
`Scheme.specColimitPerfectionIsoPerfection`; `RingHom.IsVCover.{injective_algebraMap_of_perfectRing, isEffective_of_perfectRing, exact_mk_one_amitsur_d₀_of_perfectRing}`;
`isPrestackFor_perfection_comp_vectPseudofunctor_specMap`; for routes A, B: `exists_blowup_flat_refinement_of_isVCover`, `exists_forall_subsingleton_cohomology_tensor_pow`,
`IsNoetherianRing.induction_on_quotient`, `isStackFor_singleton_specMap_of_isNoetherianRing_of_finiteType`.

*refs/upstream/main:* same v-cover files as before the branch (`RingHom/VCover.lean`, `RingHom/ArcCover.lean`, `Limits/Affine/VCover.lean`), no exactness of Amitsur
complexes beyond the faithfully flat case, no v-site. `Cech/Leray.lean` is `Cech/Leray/Basic.lean` there.

## 7. Units, in order

All statements below typecheck; C1–C5 and S1 are proved in scratch in this form up to names and packaging.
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
To do: `mem_of_maximal` (Step 3) and `holds` are at the 50 line limit. Split off: vanishing of `D` on `S ⧸ (I ⊔ (g^m))`, the kernel lemma, and the
construction of the `ValuationSubring`.

**C2. `TauCeti/RingTheory/Polynomial/ProjectiveLineChart.lean`** (new; the placement agent should look for a home near existing `P¹` files). Inputs: Mathlib.
Easy; port `Chart.lean`. Declarations `left`, `right : _ →ₐ[R] R[T;T⁻¹] ⧸ _`, and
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

**C3. `TauCeti/RingTheory/Valuation/FrobeniusExact.lean`** (new). Inputs: C1, C2. Easy; port `Core.lean`.
```lean
structure AlgComplex (A : Type u) [CommRing A] where
  K : ℕ → Type u
  [ring : ∀ n, CommRing (K n)]
  [alg : ∀ n, Algebra A (K n)]
  d : ∀ n, K n →ₗ[A] K (n + 1)
  d_mem : ∀ n, d n ∈ AddSubgroup.closure
    (Set.range (AlgHom.toLinearMap : (K n →ₐ[A] K (n + 1)) → _))
  d_d : ∀ n x, d (n + 1) (d n x) = 0
def ValExact (L : AlgComplex A) : Prop := ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V]
  [Algebra A V] (n : ℕ), Function.Exact ((L.d n).baseChange V) ((L.d (n + 1)).baseChange V)
theorem exists_pow_mem_range (p : ℕ) [Fact p.Prime] (i : ℕ) : ∀ {A : Type u} [CommRing A]
    (L : AlgComplex A) (_ : (p : A) = 0) (_ : Subsingleton (L.K 0)) (_ : L.ValExact)
    (z : L.K (i + 1)) (_ : L.d (i + 1) z = 0), ∃ (e : ℕ) (y : L.K i), L.d i y = z ^ p ^ e
```
To do: split `dies_of_chart` (common primitive on the overlap; conclusion). `sub_pow_p`, `subsingleton_tensor` may exist in better form.
The structure may be made private to the file if a reviewer objects to it; only the theorem of C4 is used later.

**C4. `TauCeti/RingTheory/Flat/Amitsur/VCover.lean`** (new). Inputs: C3, `Flat/Amitsur/Indexed.lean`, `RingHom/VCover.lean`. Easy; port `App.lean`. (The contraction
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
port `Perf.lean`. Context `[ExpChar A p] [PerfectRing A p] [ExpChar B p] [PerfectRing B p] [Module.Flat A M]`, `M : Type w`.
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

**S2. `TauCeti/AlgebraicGeometry/Sites/VTopology/PerfectSections.lean`** (new). The category `Big p`, its v-topology `J p`, instances (all in `Univ.lean`), the presheaves
`OPerf` and `bundlePresheaf`, and the sheaf property. Inputs: `VTopology.lean`, the prestack theorem. Medium, about 200 lines; the only work is
the identification of `Hom(𝒪,N)` with sections, and the transport along `ULiftHom.equiv`.
```lean
theorem isSheaf_bundlePresheaf (X : Big.{u} p)
    (N : ((QCQSCharPScheme.perfection.{u} p).obj (ULiftHom.objDown X)).Modules)
    (hN : Scheme.Modules.isFiniteLocallyFree _ N) :
    Presheaf.IsSheaf ((J.{u} p).over X) (bundlePresheaf p X N)
```

**S3. `TauCeti/AlgebraicGeometry/Cohomology/VTopology/Affine.lean`** (new). Inputs: C5 (or C4), S1, S2, `Cech/AffineTensor.lean`, `Cech/Functor.lean`. Medium, 250–350 lines.
```lean
theorem subsingleton_H'_FPerf_succ (X : QCQSCharPScheme.{u} p) [IsAffine X.obj] (n : ℕ) :
    Subsingleton ((FPerf.{u} p).H' (n + 1) (ULiftHom.objUp X))
theorem subsingleton_H_bundleSheaf_succ (hN : Scheme.Modules.isFiniteLocallyFree _ N)
    [IsAffine (ULiftHom.objDown X).obj] (n : ℕ) : Subsingleton ((bundleSheaf p X N hN).H (n + 1))
```
**This is T2.** Pitfall: `singletonGaCechTensorIso` indexes by `PUnit.{u+1}`, S1 by `PUnit.{u+2}`; use the lemmas of `Cech/Singleton.lean`, which are
universe generic (`singletonCechTermIso`, `singletonCech_d_comp_termIso_hom`), and `gaTensorSectionIso`, not `singletonGaCechAmitsurIso` itself. Treat the empty scheme (A = 0) separately.

**S4. `TauCeti/AlgebraicGeometry/Cohomology/VTopology/Zariski.lean`** (new). Inputs: S3, `Leray/Edge/Basic.lean`, `HigherDirectImage.lean`. Hard-ish, 300–500 lines.
```lean
def bundleSheafHEquiv (hN : Scheme.Modules.isFiniteLocallyFree _ N) (n : ℕ) :
    (bundleSheaf p X N hN).H n ≃+ TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology N n
```
Risk: coefficients in `AddCommGrpCat.{u+1}` on the left and `.{u}` on the right, and quasi-compact opens against all opens. If this blocks, use for S4 and S5 the site of finitely
presented schemes over the base, which is essentially small (`Sites/FinitePresentationH.lean`), or the site-free argument at the end of §4.

**S5. `TauCeti/AlgebraicGeometry/Cohomology/VTopology/Excision.lean`** (new). Inputs: S2, `VTopologyBlowupSquare.lean`; S4 for the Zariski form. Easy to medium, 150 lines.
State it on a slice, because the coefficient sheaf of a bundle on `Y_perf` lives on `Over Y`.
```lean
def mvSquareOver {S : Big.{u} p} {E X Z Y : Over S} (e : E ⟶ X) (q : E ⟶ Z) (f : X ⟶ Y) (i : Z ⟶ Y)
    (h : IsAbstractBlowupSquare (ULiftHom.down.map e.left).hom (ULiftHom.down.map q.left).hom
      (ULiftHom.down.map f.left).hom (ULiftHom.down.map i.left).hom) :
    ((J.{u} p).over S).MayerVietorisSquare
```
with `toSquare := ⟨q, e, i, f, _⟩`. The proof of Lemma E is unchanged on a slice, whose coverings are those of the site. The sequence is
`MayerVietorisSquare.sequence_exact` for `S = Y` and the sheaf of the bundle. **This is T3.**

Dependencies: C1, C2 → C3 → C4 → C5; S1 independent; C5, S1, S2 → S3 → S4 → S5 (S2 → S5 for the v-form).
Order of value: C1–C5 at once (T1 done), then S1–S3 (T2), then S5, S4.

## 8. DEFERRED (edits to existing files; not to be made in these units)

* `RingTheory/Perfect/VCoverDescent.lean` proves degrees −1 and 0 for A perfect and B only reduced. For B perfect they are special cases of C5. The versions with B reduced
  follow from C4 too: if `z ∈ B` has `z^{p^e} = a ∈ A` and `a = b^{p^e}`, then `(z−b)^{p^e} = 0`, so `z = b`. So C4 could replace the universal homeomorphism argument
  there and most of `RingHom/VCoverEqualizer.lean`. Decide after C5 lands.
* The roadmap text of §§1.1, 2.2, 2.3 describes route A. The user may want to replace the Rees algebra bullets of §1.1 by Theorem V. T1 would then precede T2, and §1.1 would
  follow from §2.2; the present "Needs" of §2.2 and §2.3 point the other way.
* `Amitsur/Complex.lean`: `tensorProductMulLeft_comp_lTensor_differential_succ` is the case `W = B` of `absorb_comp_succ`.
