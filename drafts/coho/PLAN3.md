# T3 (excision, BS17 Lemma 4.6 (i)) at Witt length one: corrected plan

This file replaces §4 and the units E1–E6 of `PLAN.md`. S4 is not treated here (unit K6 of another agent). It answers the
referee reports; §8 lists the answers. Statements: `Stmts3.lean` (typechecks; all definitions are given, only theorems
have `sorry`). Compile with `coho/run.sh <File>`, in the order Tri, Tri3, Der3, Edge3, Alg3, CechAlg3, Cech3, Sq3, PushZero3, CohEdge3, Stmts3. **All these files are Lean modules** (`module`, `public import`),
so no proof in them unfolds a definition the library does not expose; the versions before the conversion are in `coho/old-nomod/`.

State. "proved" = no `sorry`, axioms `propext, Classical.choice, Quot.sound`.

| file | content | unit | state |
|---|---|---|---|
| `Tri.lean` | recognition of a triangle on an object in degree 0 | E1 | proved |
| `Tri3.lean` | triangle from a short exact sequence, a cartesian square and vanishing of `RⁿF`; naturality of δ | E1 | proved |
| `Edge3.lean` | edge map `RG(F K) → R(F ⋙ G) K`: characterization, functoriality, naturality in G; naturality in G of `R(F ⋙ G) ≅ RF ⋙ RG` | E1 | proved |
| `Der3.lean` | `NatTrans.rightDerivedFunctor α : RF ⟶ RG`, its shift compatibility, its value on `X[0]` | E1 | proved |
| `Sq3.lean` | `res`, `squareIso`, `resSquare`: naturality, value on sections, `res_comp_map_res`; `cohomologyPullback_comp` | E5 (a) | proved |
| `PushZero3.lean` | `isZero_rightDerived_push` | E5 (a) | proved |
| `CohEdge3.lean` | `cohomologyEdge`: naturality, bijectivity, `cohomologyEdge_resSquare` | E5 (b) | proved |
| `Alg3.lean` | Theorem V for the ideal `I·L` of a complex of algebras; passage to perfect rings | E2 | proved |
| `Cech3.lean` | Čech complex in coordinates; Čech exactness ⟹ vanishing of `Hⁿ(W,F)`, W any open | E3 | proved |
| `CechAlg3.lean` | the augmented Čech complex of `𝒪_X` as an `AlgComplex`, contraction | E3 | proved |
| `Stmts3.lean` | the rest of E3–E8; with proofs of `cechD_eq_D` (E3), `hom_ext_of_disjoint` (E4), `isAffineOpen_iInf` (E6), `IsExcisive.existsUnique_distinguished`, `RΓedge_RΓres` (E8) | E3–E8 | statements |

Unit numbers here are not those of `PLAN.md`. Nothing here needs T1, T2, a v-site, K1, K3 or later units; only Theorem V, which is committed
(`TauCeti/RingTheory/AlgComplex/FrobeniusExact.lean`, `AlgComplex.ValExact.frobExact`).

## 0. Setting and result

(E,X,Z,Y) is an abstract blowup square of schemes with p = 0: `f : X → Y` proper, `i : Z → Y` a closed immersion,
`E = X×_Y Z`, `e : E → X`, `q : E → Z`, f an isomorphism off Z. No Noetherian, reducedness or qcqs hypothesis. `'` denotes the perfection, π the
maps `X' → X` etc. P is finite locally free on Y'. Put M = f'^*P. For `g : T → S` and a module F on S, `res g F : F → g_*g^*F` is the unit.

**Main statement (`IsExcisive`, proved in E7).** (1) `res e' M` and `res i' P` are epimorphisms.
(2) The square `P → f'_*M`, `P → i'_*i'^*P`, `f'_*(res e' M)`, `resSquare : i'_*i'^*P → f'_*e'_*e'^*M` is cartesian. (3) `R^{n+1}f'_*(ker(res e' M)) = 0` for n ≥ 0.

Consequences, formal, for any commutative square with `e`, `i` closed immersions and any P with (1)–(3):
* **first target (E5):** the long exact sequence `… → Hⁿ(Y',P) → Hⁿ(X',f'^*P) × Hⁿ(Z',i'^*P) → Hⁿ(E',e'^*f'^*P) –δ→ Hⁿ⁺¹(Y',P) → …` of the groups
  `Scheme.Modules.Cohomology`, where the first map is `(f'^*, i'^*)`, the second is `e'^* − q'^*` (`Scheme.Hom.cohomologyPullback`), δ is explicit, and all is natural in P.
  This is BS17 Lemma 4.6 (i) read on cohomology groups;
* **full T3 (E8):** one distinguished triangle in `D(Ab(Y'))`, with a unique δ, and for every open `V ⊂ Y'` its image in `D(Ab)`:
  `RΓ(V,P) → RΓ(f'^{-1}V,f'^*P) ⊕ RΓ(i'^{-1}V,i'^*P) → RΓ(e'^{-1}f'^{-1}V, e'^*f'^*P) →`, the maps being the pullback maps, natural in P and in V.
  V = Y' is roadmap §1.1.

*Is full T3 in D(Ab) too expensive?* No. With the design below there is one coherence lemma, `edgeh_comp`, and it is proved. E8 is 300–400 lines. The first
target is still the better order: it needs no derived category.

## 1. The algebra (E2, proved)

Let `L : 0 = L⁰ → L¹ → …` be an `AlgComplex` over A with p = 0 in A, and I an ideal of A. `I·Lⁿ` is a subcomplex. Its elements are the ideal
`I.map (algebraMap A (L.K n))`.

**Theorem 1** (`exists_mem_d_eq_pow`). Suppose that for every valuation ring V over A with `IV ≠ 0` there are a complex of V-algebras S, a surjective map `a : V⊗L → S`, and a
**V-linear** contraction s of S (`ds + sd = 1` in degrees ≥ 1), such that every element of `I(V⊗Lⁿ)` killed by a is nilpotent. Then for `x ∈ I·L^{n+1}` with `dx = 0` there are e and
`u ∈ I·Lⁿ` with `du = x^{p^e}`.

*Proof.* Let K be the cone of `L → L/IL`, `Kⁿ = Lⁿ × L^{n−1}/I`, `d(x,y) = (dx, x̄ − dy)`. In Lean `L/IL` is `(A⧸I) ⊗[A] L` and the shift is the
complex `shift`, with 0 in index 0 (so `K⁰ = 0`, `K¹ = L¹ × 0`). This settles the referee's first point: the term of index 1 of the quotient is `A/I` automatically, because it is the quotient of `L¹ = A`.
*K is exact up to Frobenius over V.* Let (x,ȳ) be a cocycle of `V⊗K`, y a lift of ȳ to `V⊗Lⁿ`. The kernel of `V⊗Lᵐ → V⊗(Lᵐ/I)` is contained in `I(V⊗Lᵐ)` (right exactness), so `x₁ = x − dy ∈ I(V⊗L^{n+1})`, `dx₁ = 0`.
If IV = 0 then x₁ = 0 and (x,ȳ) = d(y,0). If IV ≠ 0, `w = s(a x₁)` lies in `I·Sⁿ` as s is V-linear, and `dw = a x₁`. As a is surjective, `w = a(u)` with `u ∈ I(V⊗Lⁿ)`. Then `x₁ − du ∈ I(V⊗L^{n+1})` is
killed by a, hence nilpotent, so `x₁^{p^e} = d(u^{p^e})`, and `(x,ȳ)^{p^e} = d(u^{p^e} + y^{p^e}, 0)`.
*Conclusion.* By Theorem V, for x as in the statement (x,0) is a cocycle and `(x,0)^{p^e} = d(u,w)`: `du = x^{p^e}`, `ū = dw`. For n = 0, w = 0 and `u ∈ I·L⁰`. For n > 0 lift w to `v ∈ L^{n−1}` and replace u by `u − dv`. ∎

No quotient `S/IS`, no exactness of it, no geometric `𝒪_E`-complex and no "closed gluing" lemma is used any more (`frobExact_cone` of `Cone.lean` is dropped).

**Theorem 2** (`exists_mem_d_eq`). Let `L'` be an `AlgComplex` over A' with perfect terms, `ι : L → L'` ring maps commuting with d, each `IsPRadical`, and `Jⁿ ⊂ L'ⁿ` radical ideals with
`ι⁻¹(Jⁿ) = √(I·Lⁿ)`. If the conclusion of Theorem 1 holds, then every `z ∈ J^{n+1}` with `dz = 0` is dy with `y ∈ Jⁿ`.
*Proof.* `z^{p^k} = ι(x)`; `dx` is nilpotent since `ι(dx) = 0`, and `x ∈ √(I L)`; so `x^{p^l}` is a cocycle in I L for some l. Theorem 1 gives `du = x^{p^{l+e}}`, and y is the `p^{k+l+e}`-th root of ι(u). ∎

## 2. Čech complexes (E3, proved)

For a presheaf P of abelian groups on a space, `U : ι → Opens`, put `cechD P U n : ∏_σ P(⨅ U(σ k)) → ∏_τ P(⨅ U(τ k))`, σ over `Fin (n+1) → ι`. **Proved:**
`exactAt_cechComplexFunctor_iff`: `((cechComplexFunctor U).obj P).ExactAt (n+1)` iff `cechD n`, `cechD (n+1)` are exact as functions (coordinates `cechXIso`, `Concrete.productEquiv`, `∏ᶜ ≅ ⨅`);
`subsingleton_H'_of_exact`: if `⨆ U = W`, F is a sheaf acyclic on the finite nonempty intersections, and `cechD` is exact at n+1, then `H^{n+1}(W,F) = 0`, for any open W. (Leray's theorem on the site
`J.over W`, with `Functor.exactAt_cechComplexFunctor_obj_comp_iff` for `Over.forget W` and `Sheaf.cohomologyPresheafObjIsoOverH`.) So there is no restriction of sheaves to open subschemes.

`cechAlg r U hU : AlgComplex A` for `r : A →+* Γ(X,W)`, `U j ≤ W`, `ι : Type u`: terms `PUnit, A, CC 0, CC 1, …`, `CC m = ∏_{σ : Fin (m+1) → ι} Γ(X, ⨅ U(σ k))`. **Proved:** it is a complex, and
if r is bijective and `W ≤ U j₀`, it has an A-linear contraction (`cechAlg_contraction`). ι need not be finite here.
`cechD_eq_D` (proved in `Stmts3.lean`): `cechD_apply` with the presheaf given explicitly, then `ev_D`. `cechIdeal` is a definition.
The involution in `sum_sum_succAbove_eq_zero` is `Fin.faceSwap` (`TauCeti/Data/Fin/FaceSwap.lean`); that lemma goes in a new file `TauCeti/Algebra/BigOperators/FaceSwap.lean`.

## 3. Geometry of the square (E4)

`Y`, `X`, `T` arbitrary schemes, `V₀ ⊂ Y` affine open. Let `W₀ = (range i)ᶜ`, an open of Y; `f ∣_ W₀` is an isomorphism (`isIso_morphismRestrict`).

(a) `hom_ext_of_disjoint`: a, b : T → X with a f = b f, image off Z, are equal. *Proof.* Both factor through `f⁻¹W₀` (`IsOpenImmersion.lift`), and there f is a monomorphism.
(b) `exists_lift_of_disjoint`: t : T → Y with image off Z lifts to X. *Proof.* Factor t through W₀, compose with `(f ∣_ W₀)⁻¹` and the inclusion.
(c) `exists_lift_of_valuationRing`: `b : Spec V → Y`, V a valuation ring, generic point off Z, lifts to X. *Proof.* (b) for `Spec Frac V → Y`, then the existence part of the valuative criterion (`UniversallyClosed.eq_valuativeCriterion`).
(d) `closure_range_app_mul_eq_top` (f separated, `U ⊂ f⁻¹V₀` affine, T affine, `s : T → X` with s f landing in V₀): `Γ(T, s⁻¹U)` is generated additively by the `s^*(x)·t|`, `x ∈ Γ(X,U)`, `t ∈ Γ(T,⊤)`.
*Proof.* `T → X×_Y T` is a closed immersion (a section of a separated morphism, `isClosedImmersion_of_comp_eq_id`). Its base change along the open `U×_Y T` is a closed immersion `s⁻¹U → U×_Y T = U×_{V₀} T = Spec(Γ(X,U)⊗_{Γ(Y,V₀)}Γ(T))`. A closed
immersion into an affine scheme is surjective on global sections, and the ring of the target is generated by pure tensors (`isPushout_appTop_of_isPullback`).
(e) `exists_ringHom`: κ a field, `α : Γ(X,U) → κ`, `β : Γ(T,⊤) → κ` equal on Γ(Y,V₀), and `z ∈ ker(Γ(Y,V₀) → Γ(Z,i⁻¹V₀))` with image ≠ 0 in κ. Then α and β factor through one map `Γ(T,s⁻¹U) → κ`.
*Proof.* α and β give `a : Spec κ → U → X` and `b' : Spec κ → T`. a f and b' s f are maps to V₀ with the same ring map, so they are equal; their image is one point y with z(y) ≠ 0, so y ∉ Z. By (a) `a = b' s`. So b' lands in `s⁻¹U`, and
`Spec κ → s⁻¹U` gives γ. (No point of `X×_Y Spec V` is considered.)
(f) `ker_app`: `ker(Γ(X,U) → Γ(E,e⁻¹U)) = I·Γ(X,U)`, `I = ker(Γ(Y,V₀) → Γ(Z,i⁻¹V₀))`. *Proof.* `e⁻¹U = U×_{V₀} i⁻¹V₀`, all affine, so sections are the tensor product (`isPushout_appTop_of_isPullback` for the restricted square), and `Γ(Z,i⁻¹V₀) = Γ(Y,V₀)/I`
(`IsClosedImmersion`, `Scheme.Hom.app_surjective`).

## 4. Affine base (E6)

`V₀ ⊂ Y` affine open, `A = Γ(Y,V₀)`, `I = ker(i.app V₀)`. `f⁻¹V₀` is quasi-compact; let `(U_j)` be a finite affine open cover. As f is separated and V₀ affine, all `U_σ = ⨅ U(σ k)` are affine
(`isAffineOpen_iInf`, proved in `Stmts3.lean` from Mathlib's `isAffineHom_diagonal_iff`; `IsAffineOpen.iInf` needs an absolute affine diagonal and does not apply). `L = cechAlg (f.app V₀) U`.

**Proposition A** (`exists_mem_d_eq_pow`): the hypothesis, hence the conclusion, of Theorem 1 holds for L and I. *Proof.* Let V be a valuation ring over A with IV ≠ 0. Some z ∈ I is ≠ 0 in V, so the generic point of `b : Spec V → V₀ → Y` is off Z, and (c) gives
s with s f = b. Let `S = cechAlg (V ≅ Γ(Spec V,⊤)) (s⁻¹U_j)` over V, W = ⊤. The closed point of Spec V lies in some `s⁻¹U_{j₀}`, which is then ⊤; `cechAlg_contraction` gives the contraction. Define `aₙ : V⊗Lⁿ → Sⁿ` as the V-algebra map given by 0,
the identity `V⊗A = V`, and `s^*` in each coordinate (`Algebra.TensorProduct.lift`); it commutes with d on pure tensors.
*Surjective:* index 0, 1 clear. Index m+2: `V⊗∏_σ = ∏_σ V⊗` (`Algebra.TensorProduct.piRight`, finitely many σ), and each coordinate is onto by (d).
*Nil:* let `x ∈ I(V⊗Lⁿ)`, `aₙ(x) = 0`. Index 0 clear; index 1: a₁ is injective. Index m+2: finitely many σ, so it is enough that each coordinate `x_σ ∈ I·R_σ`, `R_σ = V⊗_AΓ(X,U_σ)`, is nilpotent. Let 𝔮 be a prime of R_σ, κ its residue field. If I maps to 0 in κ, then
`x_σ ∈ 𝔮`. Otherwise (e) gives `γ : S_σ → κ` with `R_σ → κ` equal to `γ∘a_σ` (compare on `V` and on `Γ(X,U_σ)`), so x_σ maps to 0. ∎

**Lemma B** (`isPRadical_fromPerfection_app`): for U affine open in X, `Γ(X,U) → Γ(X',π⁻¹U)` is p-radical (image contains a p-power of every element, kernel nil). *Proof.* By `fromPerfection_preimage` and `isPullback_perfectionCover`, π⁻¹U is the image of the open
immersion `Spec(colimPerf Γ(X,U)) → X'`, and by `perfectionCover_f_fromPerfection` the map on sections is `ColimitPerfection.of` up to isomorphisms; `isPRadical_toPerfectionPresheaf_app`. ∎

**Proposition C** (`exists_mem_d_eq`). Put `V' = π⁻¹V₀`, `U'_j = π⁻¹U_j`, `L' = cechAlg (f'.app V') U'`, and `J⁰ = L'⁰ = 0`, `J¹ = ker(i'.app V')`, `J^{m+2} = {x : e'^*x_σ = 0 for all σ}` (`cechIdeal`). Then every cocycle in `J^{n+1}` is dy with `y ∈ Jⁿ`.
*Proof.* Theorem 2 with ι = π^* in each coordinate (`π⁻¹(⨅ U_σ) = ⨅ U'_σ`, a finite infimum; use restriction along ≤ in both directions). ι is p-radical by Lemma B, for the finite product too; the terms of L' are perfect (`Scheme.perfectRing_sections`); J is radical because Γ(E',·), Γ(Z',·) are
reduced. `ι⁻¹(J) = √(I L)`: index 1: `i'^*π^*a = π^*i^*a = 0` iff `i^*a` is nilpotent (Lemma B for Z and the affine `i⁻¹V₀`) iff a power of a is in I. Index m+2: `e'^*π^*x_σ = π^*e^*x_σ = 0` iff `e^*x_σ` is nilpotent (Lemma B for E, `e⁻¹U_σ` affine) iff a power
of x_σ is in `I·Γ(X,U_σ)` by (f); and in a finite product `I·∏ = ∏ I·`. ∎

## 5. From 𝒪 to bundles, from affine opens to Y' (E7)

`K(P) = ker(res e' f'^*P)`, a quasi-coherent module on X', functorial and additive in P. For an open V of Y' let T(P,V) be: (a) the four groups of sections of the square (2) over V form a cartesian square; (b) `H^{n+1}(f'⁻¹V, K(P)) = 0` for n ≥ 0 (`cohomologyOn`).

**Step 1. T(𝒪,V') for V' = π⁻¹V₀, V₀ affine.** `Scheme.Hom.pullbackObjUnitIso` and `pullbackObjUnitIso_hom_app_pullbackSections` identify the sections of `f'^*𝒪`, `i'^*𝒪`, `e'^*f'^*𝒪` with those of the structure sheaves and the maps with `f'.app`, `i'.app`, `e'.app`, `q'.app`
(for `resSquare`: `resSquare_app_apply`; it is `q'.app`-semilinear and sends 1 to 1). So `Γ(W,K(𝒪)) = ker(Γ(X',W) → Γ(E',e'⁻¹W))` for `W ⊂ f'⁻¹V'`.
(b): the U'_σ are affine and K(𝒪) is quasi-coherent, hence acyclic on them (`subsingleton_cohomologyOn_succ_of_isAffineOpen`). By `cechD_eq_D`, exactness of `cechD` for K(𝒪) at n+1 is Proposition C at index n+2. Apply `subsingleton_H'_of_exact` with `W = f'⁻¹V' = ⨆ U'_j`.
(a): uniqueness: `a ∈ Γ(Y',V')` with `f'^*a = 0`, `i'^*a = 0` is in J¹ with da = 0; Proposition C with n = 0 gives a = 0. Existence: let `e'^*x = q'^*z`. i' is a closed immersion and V' is affine, so `z = i'^*a₀`. Then `x₁ = x − f'^*a₀` satisfies `e'^*x₁ = 0`, and `(x₁|_{U'_j})_j ∈ J²` is a cocycle, so it is the image
of `y ∈ J¹ = ker(i'.app V')`. As the U'_j cover, `x₁ = f'^*y`; take `a = a₀ + y`.

**Step 2. T(𝒪^r,V').** `H^{n+1}(f'⁻¹V',K(−))`, and the kernel and the homology in the middle of `P(V) → M(f'⁻¹V) ⊕ (i'^*P)(i'⁻¹V) → (e'^*M)(…)`, are additive functors of P. An additive functor that kills 𝒪 kills 𝒪^r (`𝟙 = Σ πₖ ιₖ`).

**Step 3. Invariance.** *If φ : P → P₁ is bijective on sections over every W ≤ V, then T(P,V) ⟺ T(P₁,V).* `g^*φ` is an isomorphism over g⁻¹V, for g = f', i', then e', q': restriction to an open is pullback along the inclusion, `ι_{g⁻¹V}^* g^*φ ≅ (g|_V)^* ι_V^*φ` (`pullbackComp`), and `ι_V^*φ` is an isomorphism.
So φ induces isomorphisms of the squares of sections over V (`resSquare_naturality`), and K(φ) is an isomorphism over f'⁻¹V. `Hⁿ(W,F)` depends only on F|_W, naturally (`cohomologyOnOpensRangeNatIso`).

**Step 4. T(P,V') when V₀ is affine and P|_{V'} ≅ 𝒪^r.** With `j : V' → Y'`: `P → j_*(P|_{V'}) ≅ j_*(𝒪^r|_{V'}) ← 𝒪^r` (units of `restrictAdjunction`), all bijective over every W ≤ V'. Apply Step 3 to the three maps and Step 2.
This is the point where the referee asked for a restriction lemma: none is needed, the square is never restricted; all modules stay on Y', X', Z', E'.

**Step 5.** The V' of Step 4 form a basis B of Y': π is a homeomorphism, and P is locally free of finite rank. (3) is `Scheme.Hom.isZero_higherDirectImage_succ_of_isBasis` applied to **the single module K(P)**; no naturality in the coefficients is involved. (2): the map from P to the fibre product is
bijective on sections over B by (a), so it is an isomorphism (`Scheme.Modules.Hom.isIso_of_isBasis`). (1): locally on affine opens where the module is 𝒪^r, `res` is `𝒪^r → (g_*𝒪)^r`, onto by `app_surjective`; surjectivity over a basis gives an epimorphism (`TopCat` locally surjective). For `res e' M` use the affine opens of X'
inside some f'⁻¹V' on which M is free. ∎

## 6. The long exact sequence (E5)

Definitions: `res`, `squareIso w P : q^*i^*P ≅ e^*f^*P`, `resSquare` (`Sq3.lean`); `cohomologyEdge g N : Hⁿ(S,g_*N) → Hⁿ(T,N)`, pullback followed by the counit (`CohEdge3.lean`); `IsExcisive`; `cohomologyRes = (f^*, i^*)`;
`cohomologyDiff = e^* − squareIso∘q^*`; `kernelComparison : f^* ker(res i P) → ker(res e f^*P)`; `excisionδ` (`Stmts3.lean`).

**The square (proved, `Sq3.lean`).** `squareIso` is the library's `Scheme.Modules.pullbackCompIsoOfCommSq` for the square `q ≫ i = e ≫ f`, evaluated at P; so it is natural in P, and `pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE` computes it.
* `resSquare_app_apply`: over V, `resSquare(s) = squareIso(q^*s)`, where `q^*s` is `pullbackSectionsLE` to the open `e⁻¹f⁻¹V = q⁻¹i⁻¹V`. `squareIso_naturality`, `resSquare_naturality`: naturality in P. `res_comp_map_res : res f P ≫ f_*(res e) = res i P ≫ resSquare`: both are the image of `(e≫f)^*s`.
  E5, E7 (Steps 1, 3) and E8 (hypothesis h₄ of `connecting_naturality`) use these four; they land first.
* `Scheme.Hom.cohomologyPullback_comp`: `(a ≫ b)^* x = pullbackComp(a^*(b^* x))` on `Cohomology`. The library has this only for cohomology of opens (`cohomologyOnPullback_comp`, `Cohomology/Pullback/Comp.lean`); it follows at ⊤ with `cohomologyOnTopIso`.
* `isZero_rightDerived_push` (`PushZero3.lean`): `R^n f_*M = 0` for modules implies it for the abelian sheaf, by `toSheafHigherDirectImageObjIsoSheafify` and `sheafHigherDirectImageObjIsoSheafify`. **Owned by E5**; E8 imports it.

**The edge map (proved, `CohEdge3.lean`).** For `φ : M → g_*N`: `edge(φ_* x) = (adjoint of φ)_*(g^*x)` (`cohomologyEdge_cohomologyMap`), by `cohomologyPullback_cohomologyMap`.
* `cohomologyEdge_cohomologyMap_res`: `edge ∘ Hⁿ(res g M) = g^*`; the adjoint of `res` is the identity. `cohomologyEdge_naturality` in N.
* `cohomologyEdge_bijective` if `R^{n+1}g_*N = 0` for all n: the edge is `Sheaf.H.lerayEdge`, because the comparison `g⁻¹g_*N → g^*g_*N` takes the counit to the counit (`toSheafPullbackComparison_comp_counit`; `toSheafPullbackComparison` is **not exposed**, so this is proved from
  `toSheafPullbackComparison_unit` and the triangle identities, not by unfolding). Then `lerayEdge_sheafAdjunctionContinuous_bijective` and `isZero_rightDerived_push`. For closed immersions the hypothesis is `isZero_higherDirectImage_succ_of_isClosedImmersion`.
* `cohomologyMap_squareIso_cohomologyPullback`: `squareIso(q^*i^*x) = e^*f^*x`, by `cohomologyPullback_comp`.
* `cohomologyEdge_resSquare`: for `x ∈ Hⁿ(i_*N)`, N = i^*P: `squareIso(q^*(edge_i x)) = edge_e(α(f^*x))`, α the adjoint of resSquare. The adjoint of α along e is `squareIso(i_*N)⁻¹ ≫ q^*(counit_i) ≫ squareIso(P)`: this is the library's
  `pullbackPushforwardAdjunction_homEquiv_symm_homEquiv_symm_of_comm` for the identity of `i_*N` and `res q ≫ q_*(squareIso)`. Both sides are then `squareIso(P)∘q^*(counit_i)` applied to `q^*i^*x`. (No test on sections is needed.)

**Left to prove in E5.**
* `kernelComparison_bijective`: the map is `cohomologyEdge f (ker res e)` after `Hⁿ` of `c : ker(res i P) → f_* ker(res e f^*P)` (`cohomologyEdge_cohomologyMap`). c is an isomorphism because f_* is left exact and the square is cartesian; the edge is bijective by (3).

**Exactness.** Write `A → B → C → A[1]` for the sequence of `0 → ker(res i P) → P → i_*i^*P → 0` on Y (δ₁), `A' → B' → C'` for `0 → ker → M → e_*e^*M → 0` on X (δ₂), `κ : A ≅ A'`, `β : B → B'`, `γ : C → C'`, with `C = Hⁿ(Z,i^*P)`, `C' = Hⁿ(E,e^*M)` through the edges. The squares commute:
A, B by naturality of pullback; B, C by `res_comp_map_res` and the edge lemmas; `κδ₁ = δ₂γ` by `cohomologyMap_cohomologyPullback_cohomologyδ` for the map of sequences `(kernelComparison, 𝟙, α)` and `cohomologyEdge_resSquare`. Put `δ = (A→B)κ⁻¹δ₂`. Then
(i) if `g'b' = γc`, then `κδ₁c = δ₂g'b' = 0`, so `c = gb`; `βb − b'` comes from `a' = κa`, and `b − (image of a)` maps to (b',c). (ii) `δc' = 0` iff `κ⁻¹δ₂c' = δ₁c` for some c iff `δ₂(c' − γc) = 0` iff `c' = γc + g'b'`. (iii) if βb = 0 and gb = 0, then b comes from a, κa dies in B', so `κa = δ₂c'` and `b = δc'`; and `βδ = 0`, `gδ = 0`.
(iv) in degree 0, b comes from a and κa dies in B', where H⁰ is injective, so b = 0. Do (i)–(iv) as one lemma on additive groups (a ladder with one isomorphism), then apply it.
**Naturality in P:** every map in the definition of δ is natural (`cohomologyδ_naturality`, `cohomologyPullback_cohomologyMap`, `cohomologyEdge_naturality`; for `kernelComparison` compose with the monomorphism `kernel.ι` and use naturality of `res`).

## 7. Derived categories (E1, proved; E8)

**Theorem 3** (`E1.existsUnique_distinguished_of_shortExact`, proved). F : C → D additive, left exact, C with enough injectives; `0 → K → M –g→ N → 0` exact in C; `φ : P → FM`, `r : P → R`, `s : R → FN` in D forming a cartesian square with `Fg`; `R^{n+1}F(K) = 0`. Then exactly one δ makes
`P[0] → RF(M) ⊕ R[0] → RF(N) –δ→ P[1]` distinguished, the maps being `(φ, r)` and `(RF(g), −s)` followed by `F → RF`. **Naturality** (`connecting_naturality`, proved): δ commutes with all maps of such data.

*Only one derived functor occurs*, `RF = Rf'_*`; the terms on Z' and E' enter as `i'_*i'^*P[0]` and `Rf'_*(e'_*e'^*M)`. `uv = 0` is naturality of `F → RF` and commutativity of the square. The composites `R a_* ∘ R t_*` of `StmtsT3.lean` (`RComp`, `Phi`, `unit`, `res`) and their associativity disappear.

**The triangle on Y'** (`IsExcisive.existsUnique_distinguished`): Theorem 3 with `C = Ab(X')`, `D = Ab(Y')`, F = f'_*, the short exact sequence `0 → K(P) → M → e'_*e'^*M → 0` (exact by (1)), the square (2), and (3) by `isZero_rightDerived_push` (E5). Proved in `Stmts3.lean`, 6 lines.
Use the packaged `TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X`: `SheafOfModules.toSheaf X.ringCatSheaf` has neither the `PreservesZeroMorphisms` instance nor preservation of pullbacks.

**Global sections.** For V open in S, `RΓ(V,F)` is `(sheafSections V).rightDerivedFunctor` on `F[0]`. For g : T → S, `RΓedge g V N : RΓ(V,g_*N) → RΓ(g⁻¹V,N)` is `RΓ(V, g_*N → Rg_*N)` followed by the inverse of `rightDerivedFunctorCompIso` (sections over V after g_* **are** sections over g⁻¹V, by `rfl`), with `presKInj_push g`.
(Not `rightDerivedFunctorCompIsoOfAdjunction`: it is not exposed.)
`RΓpullback g V F = RΓ(V,res g F) ≫ RΓedge g V`. By `unith_comp_edgeh` (proved) the edge is characterized by `Γ(V,g_*K) → RΓ(V,g_*K) → RΓ(g⁻¹V,K)` being `Γ → RΓ`, and (`edgeh_comp`, proved) **`RΓedge b V ≫ RΓedge a (b⁻¹V) = RΓedge (a≫b) V`**: check on K-injective K, where `a_*K`, `b_*a_*K` are K-injective and `Γ → RΓ` is an isomorphism.
(`RΓedge_comp` is `edgeh_comp` at the complex `N[0]`; pass from `rightDerivedFunctorUnith` to `rightDerivedFunctorSingleUnit` with `rightDerivedFunctorSingleUnit_app`.)
`isIso_RΓedge`: for a closed immersion g_* is exact, so `g_*N[0] → Rg_*N[0]` is an isomorphism (`TauCeti.Topology.preservesFiniteColimits_pushforward_of_isClosedEmbedding`, `rightDerivedFunctorIsoMapDerivedCategory`).

**The triangle in D(Ab)** (`exists_distinguished_RΓ`). Apply `RΓ(V,−)`, a triangulated functor, to the triangle on Y'. Isomorphisms: identity on `RΓ(V,P)`; `(comp iso) ⊕ RΓedge i'` on the middle term; `(comp iso) ≫ RΓedge e'` on the third. First square: it is the definition of `RΓpullback`. Second square, X-part: naturality of the comparison iso in M, then the definition of
`RΓpullback e'`. Z-part: with N = i'^*P, N' = e'^*M,
`RΓ(V,resSquare) ≫ RΓedge f' ≫ RΓedge e' = RΓ(V,resSquare) ≫ RΓedge (e'≫f') = RΓ(V,i'_* res q') ≫ RΓedge (q'≫i') ≫ (squareIso) = RΓedge i' ≫ RΓ(res q') ≫ RΓedge q' ≫ (squareIso) = RΓedge i' ≫ RΓpullback q' ≫ (squareIso)`: twice `RΓedge_comp`, naturality of the edge, and `e'≫f' = q'≫i'` (this equality of
morphisms is where `RΓres` for two equal opens appears: generalize the composite and `subst`). δ in D(Ab) is `RΓ(V,δ)` followed by the shift isomorphism of the functor.
*Naturality in P:* `connecting_naturality` with `RΓ(V,−)`. *Restriction to V ⊂ V':* `RΓres` is `NatTrans.rightDerivedFunctor` of `Γ(V') → Γ(V)`.
It commutes with the shift (instance `NatTrans.rightDerivedFunctor_commShift`) and with the edge maps (`RΓedge_RΓres`, proved from `rightDerivedFunctorCompIso_inv_naturality_right`), and δ is one map on Y'. ∎

**The transformation `RF → RG` of `α : F → G`** (`Der3.lean`, proved). Definition: `Functor.rightDerivedNatTrans` of `whiskerRight (NatTrans.mapHomotopyCategory α) Qh` along `rightDerivedFunctorUnith`. The earlier definition, a whiskering of `kInjectiveReplacement`, does not typecheck in a module,
because `Functor.rightDerivedFunctor` is not exposed. The name follows Mathlib's `NatTrans.rightDerivedFunctorPlus`. Shift: `NatTrans.CommShift.of_isRightDerivedFunctor` reduces to `NatTrans.mapHomotopyCategory α` (`mapHomotopyCategory_commShift`, not in Mathlib), which follows from the
instance for `mapHomologicalComplex` by `TauCeti.natTrans_commShift_of_whiskerLeft` along the quotient functor. `rightDerivedFunctorSingleUnit_app_rightDerivedFunctor_app`: on `X[0]` it is compatible with `α_X`.

## 8. Answers to the referee

1. *E2, `cechAlg`, `K 1`, shift.* Q is the termwise quotient `(A/I)⊗L`, so its index 1 is `A/I`; the shift is `AlgComplex.shift`. S is `cechAlg` over V, index 1 = V. T is not needed (§1). `P, S, a` are written in §4; the cone theorem is replaced by Theorem 1, proved. `Γ(E∩U) = Γ(U)/I` is `ker_app`, in E4 (f), used in Prop. C.
2. *E6, local to global.* Statements are over affine opens V₀ of a general Y with conclusions on `cohomologyOn` over `f'⁻¹π⁻¹V₀`; the square is never restricted (§5, Steps 3, 4; `subsingleton_H'_of_exact`).
3. *E6, main step.* The kernel argument, §5 Step 5.
4. *E4, Čech dictionary.* `exactAt_cechComplexFunctor_iff`, proved; `ι : Type u`; `cechD_eq_D`; `π⁻¹(⨅) = ⨅ π⁻¹` in Prop. C.
5. *T3 in D(Ab).* Stated with its maps, over all opens, with naturality in P and V (`exists_distinguished_RΓ`, `excision_perfection`). The coherence is `edgeh_comp`, proved.
6. *S4:* unit K6 of another agent. *C4 path, scope:* not in this plan. The first roadmap bullet of §1.1 (Frobenius colimit) and the two Rees algebra bullets are not proved by this route; the fibre sequence itself is, under weaker hypotheses. Closing §1.1 as written needs a decision of the user.
7. *Retract of 𝒪^r, additivity:* only local freeness is used, not projectivity (§5 Steps 2, 4). The additive functors are `cohomologyOnFunctor` and kernels.

**Third report (all seven issues accepted; each fix is compiled as a module).**
1. *`derivedNatTrans`*: replaced by `NatTrans.rightDerivedFunctor`, `Der3.lean`, with the missing shift lemma proved. In E1, since `Edge3.lean` uses it.
2. *`cohomologyPullback_comp`*: proved, `Sq3.lean`, in E5; and `cohomologyEdge_resSquare` is proved with it.
3. *`isZero_rightDerived_push`*: proved, moved to E5 (a); E8 imports it.
4. *Shared lemmas on the square*: `squareIso_naturality`, `resSquare_naturality`, `resSquare_app_apply`, `res_comp_map_res`, proved, in the first file of E5.
5. *`toSheaf`*: the packaged functor is used; the triangle on Y' is proved.
6. *Port of `Alg3.lean`*: all files are modules now; `lTensor_mem_intSpan` is proved with `NonUnitalAlgHom.intSpan_le`, the rest with `frobExact_iff`, `valExact_iff`.
7. *`Fin.faceSwap`*: used in `CechAlg3.lean`; new file under `TauCeti/Algebra/BigOperators`.
Optional point: naturality of `rightDerivedFunctorCompIso` in the second functor is `rightDerivedFunctorCompIso_inv_naturality_right`, proved, E1. Two more functions of the library that are not exposed were found: `toSheafPullbackComparison` and `rightDerivedFunctorCompIsoOfAdjunction` (§§6, 7).

## 9. Units, dependencies, cost

| unit | content | needs | lines | state |
|---|---|---|---|---|
| E1 | abstract homological algebra | – | 480 | proved in scratch |
| E2 | algebra: Theorems 1, 2 | committed Theorem V | 370 | proved in scratch |
| E3 | Čech in coordinates, `cechAlg` | committed `AlgComplex` | 330 | proved in scratch |
| E4 | geometry of the square | – | 200–300 | §3; (a) proved |
| E5 | (a) square, definitions; (b) edge maps; (c) long exact sequence for `IsExcisive` | – | 450–550 | §6; (a), (b) proved |
| E6 | affine base | E2, E3, E4 | 300–400 | §4 |
| E7 | `isExcisive_perfection`; first target | E3, E5 (a), E6 | 350–450 | §5 |
| E8 | D(Ab) | E1, E5 (a), E7 for the last corollary | 250–350 | §7; triangle on Y' proved |

E1–E5 are independent of each other and can start now; E5 (a) should land before the rest of E5, since E7 and E8 wait for it. First milestone: E2–E7. In all ports, proofs over 50 lines must be split: `frobExact_baseChange_quotCone`, `exists_mem_d_eq_pow` (E2), `existsUnique_distinguished`, `existsUnique_distinguished_of_shortExact`, `edgeh_comp` (E1).
In a port: narrow `import Mathlib` to what is used, replace the scratch namespaces (`E1`, `Cech3`, `Affine3`) and names by library ones, add docstrings, and cite an `_apply`/`_iff` lemma wherever a definition of the library is not exposed.

**Target paths** (under `TauCeti/`; none exists on the branch or on upstream main).

| scratch | target | unit |
|---|---|---|
| `Tri` | `Algebra/Homology/DerivedCategory/SingleTriangle/Recognition` | E1 |
| `Tri3` | `Algebra/Homology/DerivedCategory/RightDerivedFunctor/PullbackTriangle` | E1 |
| `Der3` | `Algebra/Homology/HomotopyCategory/NatTransShift` (first instance), `…/RightDerivedFunctor/NatTrans` (rest) | E1 |
| `Edge3` | `…/RightDerivedFunctor/Comp/Edge` | E1 |
| `Alg3` | `RingTheory/AlgComplex/Cone`, `RingTheory/AlgComplex/IdealExact` | E2 |
| `Cech3` | `Topology/Sheaves/Cech/Coordinates`, `Topology/Sheaves/Leray/Opens` | E3 |
| `CechAlg3`, `cechD_eq_D`, `cechIdeal` | `Algebra/BigOperators/FaceSwap`, `AlgebraicGeometry/Cohomology/Cech/AlgComplex` | E3 |
| `Sq3` | `AlgebraicGeometry/Cohomology/Excision/Basic`; `cohomologyPullback_comp` in `…/Cohomology/Pullback/Square` | E5 (a) |
| `PushZero3` | `AlgebraicGeometry/Cohomology/HigherDirectImage/AbelianSheaf` | E5 (a) |
| `CohEdge3` | `…/Cohomology/Excision/Edge`; `cohomologyMap_squareIso_cohomologyPullback` in `…/Pullback/Square` | E5 (b) |
| `isAffineOpen_iInf` | `AlgebraicGeometry/Morphisms/Separated/AffineIntersection` | E6 |

## 10. Checks

* X = ∅, Z = Y_red: over V₀ all terms `CC m` are 0 and I is nil. (2) says `P ≅ i'_*i'^*P`, true since Z' = Y'; before perfection it fails, and `J¹ = 0` in Prop. C is the perfection of the nil ideal I.
* f = id: E = Z, K(P) = ker(P → i'_*i'^*P), (2) and (3) are clear. The referee's example `A = F₂[t]`, `I = (t)`: the cocycle (0,t) of the cone with `A` in place of `A/I` does not exist here, since `t = 0` in `A/I`.
* Blowup of the plane at the origin: `H¹(X',𝒪) = H¹(E',𝒪) = 0`.
* Uses of the hypotheses: properness for the finite cover, for separatedness (affine U_σ; (d)) and for the valuative lift (c); the closed immersion i for `A → A/I` onto; p = 0 for Theorem V; perfection only in Theorem 2 and Prop. C; local freeness of P in Steps 4, 5.
