# BS17 after §4: a plan for Theorem 8.3 and coverage of the whole paper

Paper: B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, arXiv v3 (text in
`scratchpad/roadmap/paper/bs17.txt`). Keel's paper (arXiv alg-geom/9703003) was read for this plan; a
local copy is in `scratchpad/paper/keel/`. Written 24 Dec 2026, from the survey in `paper/NOTES.md`.

**Summary.** Theorem 8.3 has a complete route that avoids K-theory (§5), the valuation-ring descent
theorems of §6 (6.2–6.9, 6.13), Zhu's algebraic space (8.2), Keel's theorem with Artin's
contraction theorem, Nakai–Moishezon, Kleiman's criterion and Fujita's vanishing theorem for nef
bundles. It needs three new arguments, each proved in full below:

1. **Determinant line (§D).** A line `det(Q)` for every Witt torsion module of projective dimension
   one over a perfect base, built from complete flags. A swap lemma supplies the descent datum: a
   two-piece closed cover makes it global, the pointwise Zassenhaus isomorphism makes it coherent,
   and v-descent of sections and line bundles (already on the branch) glues it. This replaces
   Theorem 5.7, Theorem 6.8, Lemma 6.9 and Lemma 6.11.
2. **Positivity (§P).** A "Keel-lite" semiampleness theorem. It is proved by induction over closed
   subvarieties of `Gr̃_λ`, using the explicit sections of Lemma 8.9. Its only vanishing input is
   Fujita's theorem for *semiample* twists, which follows from bigraded Serre vanishing on
   `ℙ^M × ℙ^{M'}`. It replaces Keel 1.8/1.9 and Lemmas 8.10–8.11.
3. **Identification (§P7).** `Gr_{≤λ}` is identified with the image of `Gr̃_λ` in `ℙ^M` by
   separating points with sections. No Stein factorization, no curves and no nefness are needed.

The cost is about 30–36 units and 14 000–20 000 lines. The estimate is based on the branch (about
20 000 lines and 60 units for 4.1(ii) at length one) and on the per-unit estimates below. The
route depends on route C of `coho/PLAN.md` (unit C5, Amitsur exactness at length one in all
degrees, needed for higher Witt lengths), and on nothing else not yet done.

---------------------------------------------------------------------------------------------------

## 0. Inventory (checked on the branch `bs17/vdescent-sync` and on `refs/upstream/main`)

| topic | state | where |
|---|---|---|
| finite projective lattices `Λ ⊂ K^n` over `B → K`, standard lattice, `GL` action, base change along `B → B'` (for example `W(R) → W(R')`), commensurability | exists | `Algebra/Module/ProjectiveLattice.lean` (branch and upstream) |
| affine Grassmannian | **only in equal characteristic** (Laurent series): lattice charts, projective bounded pieces, Iwahori cosets | `AlgebraicGeometry/AffineGrassmannian/*`, `RingTheory/AffineGrassmannian/Lattice/*`; upstream adds `FunctorOfLattices` |
| Witt affine Grassmannian, Schubert bounds, types of torsion `W(k)`-modules, Demazure filtrations | **none** | — |
| Witt vectors | Mathlib `WittVector` (DVR for a perfect field, completeness); TauCeti truncated Witt vectors, `W(R)/p ≃ R`, base change along tensor products of rings with surjective Frobenius, `Pic W(R) ≃ Pic R`, projectivity over `W_n(R)`, Witt vector schemes | `RingTheory/WittVector/*`, `RingTheory/PicardGroup/WittVector.lean`, `RingTheory/Perfect/Projective/TruncatedWittVector.lean`, `AlgebraicGeometry/Scheme/WittVector/*` |
| Grassmannian `G(k,M)` of a module over a ring, functor of points, universal quotient, Plücker closed immersion, projectivity, properness | exists | `AlgebraicGeometry/Grassmannian/*` |
| relative Grassmannian of a quasi-coherent sheaf over any base | glued, separated, proper; **no universal property** | `Grassmannian/Relative/*` |
| projective bundles `P(E)`, `O(1)`, relatively very ample | exists | `ProjectiveBundle/*` |
| ample, relatively ample, `L ⊗ f^*A^k` ample for large k, ample ⊗ globally generated is ample, ample ⇒ semiample, semiample monoid, semiample descends along faithfully flat base change | exists | `LineBundle/Ample.lean`, `LineBundle/RelativelyAmple.lean`, `LineBundle/Semiample/*` |
| nef (degrees on proper curves), intersection numbers on curves, Nakai–Moishezon on surfaces | exists, curves and surfaces only | `IntersectionNumber/*`, `Chow/SurfaceIntersection/*` |
| Keel's theorem, Fujita vanishing, Kleiman's criterion, Snapper polynomials, Stein factorization | **none** | — |
| coherent cohomology: Čech, long exact sequences, cohomology of `ℙ^n_R`, Serre vanishing, finiteness for proper schemes over Noetherian rings, flat base change, Grauert | exists | `Cohomology/*`, `Cohomology/ProjectiveSpace/*`, `Cohomology/Proper/*` |
| perfect schemes, perfection functor and universal property, universal homeomorphisms of perfect schemes are isomorphisms (BS 3.8), approximation of pfp maps (roadmap 0.2), bundles on Frobenius limits (roadmap 1.3), Tor independence for perfect rings (BS 3.18), finite global dimension of perfections of regular rings (BS 11.31 in a form) | exists | `Frobenius/Perfect*`, `Frobenius/Perfection*`, `Descent/Perfection/*`, `RingTheory/Perfect/Tor.lean`, `RingTheory/Perfect/Projective/Dimension.lean` |
| v-covers, v-topology on `C_p` and on perfect qcqs schemes, abstract blowup squares, `IsVSurjective.of_universallyClosed` | exists | `RingTheory/RingHom/VCover*`, `Sites/VTopology/*`, `Morphisms/AbstractBlowupSquare.lean`, `Morphisms/VSurjective.lean` |
| BS 4.1(ii) at length one: `Vect` and `Pic` are v-stacks on perfect schemes; Hom and Isom sheaves of bundles; descent for finite v-surjective families; gluing along abstract blowup squares (roadmap 2.1, 2.1a, 2.5) | **proved** | `Descent/Perfection/VStack/*` |
| BS 4.1(i) at length one (v-cohomology) | in progress, route C (`coho/PLAN.md`); K1 = C1, C2 finished | scratch |
| BS 4.1 for `W_m`, `m ≥ 2`, and for `W` | **none** | — |
| subcanonicity of the v-topology on perfect schemes (BS 4.2) | **none** (only Zariski and étale) | — |
| determinants: exterior powers; graded determinant lines of complexes over fields (Reidemeister torsion, upstream only) | partial | Mathlib `ExteriorAlgebra`; upstream `Algebra/Homology/ReidemeisterTorsion/DeterminantLine.lean` |
| Picard groupoids, `Pic^ℤ`, determinant functors, K-theory spectra, `E_∞`-monoids, Segal machine, Quillen dévissage | **none**; Grothendieck groups of exact and triangulated categories exist | `CategoryTheory/GrothendieckGroup/*` |
| de Jong's alterations | definitions only, theorem not proved | `Morphisms/Alteration*` |
| loop groups, Greenberg functor, parahoric group schemes, Bruhat–Tits theory, Kottwitz map | **none** for Witt loops (there is a finite-type `WittGroup` scheme) | `Algebra/AlgebraicGroup/WittGroup/*` |

---------------------------------------------------------------------------------------------------

## 1. Decisions

### 1.1 Form of the statement

Work with functors on perfect `𝔽_p`-algebras (equivalently on affine perfect schemes; the v-sheaf
property extends them uniquely to perfect qcqs schemes, but this is not needed). Fix `p`, `n` and a
nonincreasing `λ : Fin n → ℕ`. For a perfect ring `R`, the set `Gr_{≤λ}(R)` consists of the finite
projective `W(R)`-submodules `E ⊆ W(R)^n` that satisfy two conditions:
* `p^N W(R)^n ⊆ E` for some `N`, so that the inclusion is an isogeny;
* the type is at most `λ` pointwise: for every prime `x` of `R`, the module
  `(W(R)^n/E) ⊗ W(k(x)) ≅ ⊕_j W(k(x))/p^{µ_j}` has `µ ≤ λ`.

Here `µ ≤ λ` is dominance with equal total length. Functoriality is base change: the `W(R')`-span of
the image of `E`. The upstream `ProjectiveLattice.baseChange` is exactly this.

**Theorem 8.3♭ (main statement).** There are a projective `𝔽_p`-scheme `X₀` and an isomorphism of
functors on perfect `𝔽_p`-algebras `Gr_{≤λ} ≅ (R ↦ Hom(Spec R, X₀))`. Under it, the determinant line
of §D corresponds to an ample class on `X₀^perf`.

Equivalently, the class is ample on `X₀` after a Frobenius twist (BS 3.6, unit P1). Here
`Hom(Spec R, X₀) = Hom(Spec R, X₀^perf)` for perfect `R`, by the universal property of the
perfection (branch). A Lean shape:

```lean
theorem exists_isProjective_represents_grLE (λ : Fin n → ℕ) (hλ : Antitone λ) :
    ∃ (X₀ : Scheme.{0}) (f : X₀ ⟶ Spec (.of (ZMod p))) (_ : IsProjective f)
      (e : WittGrassmannian.grLE p n λ ≅ PerfRing.restrictPoints p X₀)
      (a : LineBundleClass (X₀.perfection p _)),
      a.IsAmple ∧ ∀ (R : PerfRing p) (E : (WittGrassmannian.grLE p n λ).obj R),
        LineBundleClass.pullback (perfectionPoint (e.hom.app R E)) a =
          LineBundleClass.ofInvertible (WittGrassmannian.detLine E)
```

`PerfRing p` is the full subcategory of `CommRingCat` of perfect rings with `p = 0`. `detLine E` is
an invertible `R`-module (unit D5); it is natural in `R`. The universe can be `u`. Zhu's statement
8.2 is a corollary (a projective scheme is a proper algebraic space); it is not used.

### 1.2 Construction of the line bundle: no K-theory, no Theorem 6.8

The paper uses Theorem 6.8 (descent along `Rψ_*O = O` maps). Its proof needs w-local products of
valuation rings (6.2), the rank reduction (6.3), the valuation ring case (6.4, derived base change
over `V/g`), Lemma 6.9 (Frobenius argument on cohomology over rank-one valuation rings) and
Lemma 6.11. That is roughly 8 000–12 000 lines and is not needed. §D builds `det(Q)` directly. The
proof uses only:
* v-descent of invertible modules and of sections on perfect schemes (branch);
* the reducedness of perfect schemes: an isomorphism of line bundles, or a section, is determined by
  its values at the residue fields;
* linear algebra of finite length `W(k)`-modules over a perfect field.

### 1.3 Positivity: Keel-lite instead of Keel

Keel's Theorem 1.9 goes through his Proposition 1.6, which uses Artin's algebraization and
contraction theorems (Artin 1970, 3.1, 6.3) to build an algebraic space, and Nakai's criterion on
it. Lemma 1.8 uses Kollár's quotients by finite equivalence relations. This is out of reach. §P
proves the weaker statement that suffices here:

**Keel step.** Let `L^N ≅ A ⊗ O(D)` with `A` ample, `D` effective Cartier, and `L|_{D_red}`
semiample. Then `L` is semiample.

This holds in characteristic `p` and does not ask `L` to be nef. Its proof uses Frobenius
thickening and a chain of exact sequences that reduces the needed vanishing to Serre vanishing and
to Fujita's theorem for *semiample* twists. The latter is elementary, by bigraded Serre vanishing.

The induction over closed subvarieties that replaces Keel's induction on dimension uses the
explicit sections of Lemma 8.9(ii). These give for free the bigness, the exceptional locus and the
divisors `D` that Keel obtains from Kodaira's lemma. They also handle reducible subvarieties
without Lemma 1.8, through an extension property `Ext(Y)` for sections coming from the boundary.

The boundary is handled without constructing it as a scheme. A section on
`∂ = ⋃_{µ<λ} Gr_{≤µ}` is a compatible family; families are built by successive extension using
Serre vanishing on each projective `Gr_{≤µ}` (unit P6).

### 1.4 Algebraic spaces (8.2) are avoided

Representability is proved directly, as the image of `Gr̃_λ` in `ℙ^M` (§P7).

### 1.5 Witt descent is needed, but only affine and only through the deformation argument

The paper uses that `Gr_{≤λ}` is a v-sheaf (Theorem 4.1 and Corollary 4.4 for `W`). The branch has
length one. Units W1–W4 below provide the rest: effective descent for finite projective
`W_m(R)`-modules by deformation from length one, using the vanishing of `H¹` of Amitsur complexes
with flat coefficients (route C, unit C5); then `W` by passing to the limit. Only affine covers of
perfect rings are needed; roadmap 2.6 (non-affine Witt descent) is not needed.

---------------------------------------------------------------------------------------------------

## 2. Mathematics: complete proofs for the steps the library lacks

Conventions: `k`, `R` perfect of characteristic `p`. A *Witt torsion module* over `R` is a finitely
presented `W(R)`-module `Q` that is killed by some `p^N` and has projective dimension `≤ 1`. By
BS 7.7 these are exactly the cokernels of isogenies. `Q_x := Q ⊗_{W(R)} W(k(x))`. A *complete flag*
of `Q` is a chain `Q = F_0 ⊃ F_1 ⊃ … ⊃ F_d = 0` of `W(R)`-submodules with each `F_{i}/F_{i+1}` an
invertible `R`-module (killed by `p`). Then each `F_i` is again a Witt torsion module (BS 7.8 and
the 2-out-of-3 property of projective dimension `≤ 1`).

### A. Base change of Witt torsion modules

**A.1.** If `Q` is a Witt torsion module over `R`, `R → R'` is a map of perfect rings and
`0 → F' → F → G → 0` is exact with `G` a finite projective `R`-module, then the base change to
`W(R')` is exact.

*Proof.* `Tor_1^{W(R)}(G, W(R')) = 0`. For `G = R = W(R)/p` this group is the `p`-torsion of
`W(R')`, which is zero; projective `G` are summands of free ones. ∎

So flags base change to flags, and `(F_i)_x` is a composition series of `Q_x` with gradeds `k(x)`.

### B. Pointwise canonical isomorphism (Zassenhaus)

Let `Q` be a finite length `W(k)`-module and `F` a complete flag. For each `m ≥ 0` put
`V_m = p^mQ/p^{m+1}Q`, a `k`-vector space, and for each `i` let
`Z_{i,m} = (F_i ∩ p^mQ + F_{i+1}) / (F_i ∩ p^{m+1}Q + F_{i+1})`.

By the Zassenhaus (butterfly) lemma, `Z_{i,m}` is isomorphic to
`(p^mQ ∩ F_i + p^{m+1}Q) / (p^mQ ∩ F_{i+1} + p^{m+1}Q)`.

For fixed `i`, the `Z_{i,m}` are the gradeds of the filtration of the line `F_i/F_{i+1}` by the
images of `F_i ∩ p^mQ`. So exactly one of them is nonzero; call its index `m(i)`. For fixed `m`, the
`Z_{i,m}` are the gradeds of the filtration of `V_m` by the images of `F_i ∩ p^mQ`.

Define `ι_F : ⊗_i (F_i/F_{i+1}) ≅ ⊗_m det_k V_m` as the composite of three isomorphisms:
* `F_i/F_{i+1} = Z_{i,m(i)}`;
* the butterfly isomorphisms;
* `det V_m ≅ ⊗_{i : m(i)=m} Z_{i,m}`, the determinant of a filtered vector space with lines as
  gradeds, in increasing `i`.

Tensor factors of lines are reordered by the symmetry of ungraded lines.

**B.1 (swap compatibility).** Let `F, F'` be complete flags with `F_i = F'_i` for `i ≠ j`. Then
`P = F_{j-1}/F_{j+1}` has length 2 and two distinct composition series, hence `pP = 0` and
`P ≅ k²`. Put `θ_{F,F'} = θ'^{-1} θ`, where `θ, θ'` are the two isomorphisms `det_k P ≅ L₁ ⊗ P/L₁`
and `det_k P ≅ L'₁ ⊗ P/L'₁` (`L₁ = F_j/F_{j+1}`, `L'₁ = F'_j/F_{j+1}`). Then
`ι_{F'} ∘ (θ_{F,F'} ⊗ id) = ι_F`.

*Proof.* The two flags induce the same filtrations on each `V_m` outside the image of the interval
`[F_{j+1}, F_{j-1}]`. On that interval both definitions factor through the filtration of `P` by the
images of `F_{j-1} ∩ p^mQ`. The determinant of a vector space is compatible with refinements of
filtrations. A computation in `det(k²)` with at most two levels. ∎

**B.2 (Jordan–Hölder with swaps).** Any two complete flags of `Q` are joined by a chain of at most
`d(d-1)/2` swaps.

*Proof.* Induction on `d`. If `F_1 = F'_1`, use induction below `F_1`. Otherwise `F_1 + F'_1 = Q`
and `G = F_1 ∩ F'_1` has colength 2. Choose a flag `c` of `G`. Connect `F` to `(Q, F_1, G, c)` and
`F'` to `(Q, F'_1, G, c)` by induction; these two differ by one swap at index 1. ∎

### C. Swap lemma in families

Let `S` be a perfect scheme. Let `P` be a Witt torsion module with two filtrations `0 ⊂ L₁ ⊂ P`
and `0 ⊂ L'₁ ⊂ P` such that `L₁, L'₁, P/L₁, P/L'₁` are invertible `O_S`-modules.

**C.1.** There is a unique isomorphism `θ : L₁ ⊗ P/L₁ ≅ L'₁ ⊗ P/L'₁` whose value at every point is
the pointwise `θ` of B.1, or the identity at points where `L₁ = L'₁`.

*Proof.* Uniqueness holds because `S` is reduced. Existence:
* The map `γ : L₁ → P/L'₁` is a map of line bundles; let `Δ = V(γ)`. On `Δ` we have `L₁ = L'₁`
  and `P/L₁ = P/L'₁` (a map of invertible modules that is bijective at all points is an
  isomorphism); set `θ = id`.
* Let `Δ'` be the perfect closed subscheme whose underlying set is the closure of `S ∖ Δ`. The map
  `β : P/L₁ → L₁`, `[x] ↦ px`, is `O_S`-linear. At points of `S∖Δ` the fibre `P_x` has two distinct
  composition series, so `pP_x = 0` and `β(x) = 0` (A.1 gives exactness of fibres). Hence `β` vanishes
  on the dense subset `S ∖ Δ` of the reduced `Δ'`, so `β|_{Δ'} = 0`. Since multiplication by `p` on `P`
  factors as `P → P/L₁ → L₁ → P`, the restriction `P|_{Δ'}` is killed by `p`, so it is an
  `O_{Δ'}`-module extension of two invertible modules, a rank-2 vector bundle. Set
  `θ = θ'^{-1}θ` with the determinant isomorphisms, as in B.1.
* On `Δ ∩ Δ'` both are the identity, pointwise. `{Δ, Δ'}` is a finite closed cover, hence a v-cover,
  and isomorphisms of line bundles form a v-sheaf (branch: `isSheaf_presheafHom_ι_comp`). They glue.
  ∎

### D. The determinant line

Let `S` be perfect and `Q` a Witt torsion module over `S` of constant length `d`. Let `Fl(Q) → S`
be the scheme of complete flags. It is the tower `X_i → X_{i-1}`, where `X_i` is the perfection of
the scheme of rank-one quotients of `F_{i-1}/pF_{i-1}`, a finitely presented `O`-module, and
`F_i = ker(F_{i-1} → G_i)` (unit G1, G2). It is proper, perfectly finitely presented, and surjective
(composition series exist pointwise), hence a v-cover (`IsVSurjective.of_universallyClosed`). On
`Fl(Q)` put `D = ⊗_i F_i/F_{i+1}`.

**D.1.** There are an invertible module `det(Q)` on `S` and an isomorphism `π^* det(Q) ≅ D` that
identifies, at every point, the descent datum with `ι_{F'}^{-1} ι_F`. They are natural in `S`,
additive in short exact sequences, and independent of choices.

*Proof.* Let `Z = Fl ×_S Fl`. For `j ≤ d` let `Z_j ⊆ Z` be the closed locus where `F_i = F'_i` for
`i ≠ j`. It is closed because `Fl` is separated over `S`. For a word `w = (j_1,…,j_r)` let
`C_w = Z_{j_1} ×_{Fl} … ×_{Fl} Z_{j_r}`, with its proper map to `Z` given by the first and last
flags. By B.2, `C = ⊔_{|w| ≤ d²} C_w → Z` is surjective; it is proper, hence a v-cover.

On `C_w`, the composite of the swap isomorphisms of C.1 gives `α_w : pr_1^*D ≅ pr_2^*D`. At every
point `α_w = ι_{F'}^{-1}ι_F` by B.1, independently of `w`. So the `α_w` agree on `C ×_Z C` (a reduced
scheme; compare at points) and descend to `α` on `Z` (v-sheaf of isomorphisms). The cocycle
identity on `Fl ×_S Fl ×_S Fl`, and `α = id` on the diagonal, hold pointwise, hence hold.

v-descent of invertible modules along `Fl → S` (branch) gives `det(Q)`. Naturality: the
construction commutes with base change and the pointwise values are canonical. Additivity: a flag
of `Q'` followed by a flag of `Q''` is a flag of `Q`, and pointwise `ι` is compatible. ∎

**D.2 (comparison with Demazure filtrations, BS 8.8).** For a filtration `Fil^•` of `Q` with
finite projective gradeds, there is a canonical isomorphism `det(Q) ≅ ⊗_i det_{O}(gr^i)`.

*Proof.* Pass to the flag bundle refining each graded. It is Zariski locally a product of flag
varieties, so it has local sections and pullback of line bundles along it is fully faithful. There
the two lines agree by the determinant of filtered vector bundles; descend the isomorphism. ∎

**D.3 (BS 6.11 as a corollary).** If `Q = Q₀ ⊗_{W(k)} W(O_X)` for a finite length `W(k)`-module
`Q₀` and `X → Spec k`, then `det(Q) = f^* det(Q₀)` is trivial. Any filtration of `Q` with finite
projective gradeds then has trivial `⊗ det gr` (D.2). ∎

On `Gr_{≤λ}`, the line `L` is `det(W^n/E)`; compatibility with the inclusions `Gr_{≤µ} ⊆ Gr_{≤λ}`
is automatic, since the construction does not see `λ`.

### E. Demazure fibres are connected (replacing RΓ = k of BS 7.13–7.14)

**E.1.** Let `V` be a finite-dimensional vector space with a decreasing filtration `F^1V ⊇ … ⊇ F^NV`,
`n ≤ dim V`, and `a_m ≤ min(n, dim F^mV)`. The variety `X` of `F ⊆ V` of dimension `n` with
`dim(F ∩ F^mV) ≥ a_m` for all `m` is nonempty and connected.

*Proof.* Induction on `N` (for `N = 0` it is a Grassmannian). Let `X̃ = {(F, W) : W ⊆ F ∩ F^NV, dim W = a_N}`.
* `X̃ → X` is surjective with Grassmannian fibres, which are nonempty and connected.
* `X̃ → Gr(a_N, F^NV)` is surjective. Its fibre over `W` is the variety of the same kind for `V/W`,
  `a'_m = a_m − a_N`, `n' = n − a_N`, where the condition at `m = N` is void. The inequalities
  `a'_m ≤ dim F^mV/W` and `a'_m ≤ n'` hold, so by induction the fibre is nonempty and connected.
* A proper surjection with connected fibres onto a connected space has connected source, because it
  is a closed map. So `X̃` is connected, and so is its image `X`. ∎

**E.2.** For a field `k` and `Q` of type `≤ λ`, `Dem_λ(Q)` is nonempty and connected.

*Proof.* `Dem_λ(Q) = Dem_{λ−1}(Fil¹Q) → Quot(Q/p, n_λ(0))_{≤λ−1}`. The target is a variety as in
E.1, by the computation of BS 7.13 (which uses only BS 7.5). The fibres are connected by induction
on `λ_1`. ∎

So for a geometric point `x` of `Gr_{≤λ}`, the fibre `G = ψ^{-1}(x)` is proper, connected and
reduced, hence `H⁰(G, O) = k`. Every section of `L̃^m = ψ^*L^m` is therefore compatible with the
descent datum along `G` (its restriction to `G` is a constant times the trivialization given by
`α`). So sections of `L̃^m` descend to `Gr_{≤λ}`, without BS 6.1 and without Zariski's connectedness
theorem.

### F. Witt descent (BS 4.1 for `W_m` and `W`, affine)

**F.1 (degree 0).** For a v-cover `R → R'` of perfect rings, `W_m(R) → W_m(R') ⇉ W_m(R'⊗_R R')` is
an equalizer, and so is the same diagram for `W`.

*Proof.* Induction on `m` with the exact sequence `0 → R →^{V^{m−1}} W_m(R) → W_{m−1}(R) → 0` (the
first map is additive and natural; the twisted linearity is harmless since `R` is perfect), and the
length-one case (branch: `exact_mk_one_amitsur_d₀_of_perfectRing`). For `W`, pass to the limit. ∎

**F.2 (effective descent at `W_m`).** Finite projective `W_m(R)`-modules satisfy effective descent
along `R → R'`, compatibly with Hom.

*Proof.* Induction on `m`; `m = 1` is on the branch. First, `W_m(R'⊗_R R') = W_m(R') ⊗_{W_m(R)} W_m(R')`
for perfect rings: both are flat over `ℤ/p^m` and agree modulo `p` (`WittVector/BaseChange`).

Let `(P', φ)` be a descent datum. Its reduction modulo `p^{m−1}` descends to `P_{m−1}`. Lift
`P_{m−1}` to a finite projective `W_m(R)`-module `P` (projective modules lift along the nilpotent
surjection `W_m(R) → W_{m−1}(R)`). Choose `β : P ⊗ W_m(R') ≅ P'` lifting the descended isomorphism
modulo `p^{m−1}`. Transport `φ`; we get `φ̃ = 1 + ε` with
`ε ∈ End(P) ⊗ V^{m−1}W_1(R'⊗R') ≅ End_R(P/p)^{(φ^{m−1})} ⊗_R (R'⊗_R R')`.

Since `V^{m−1}(x)·V^{m−1}(y) = p^{m−1}V^{m−1}(xy) = 0` for `m ≥ 2`, the cocycle condition for `φ̃`
says that `ε` is a 1-cocycle of the Amitsur complex of `R → R'` with the finite projective
coefficient `End_R(P/p)` (twisted by a power of Frobenius, an automorphism). By route C (C5,
degree 1), `ε = dδ`. Replacing `β` by `β(1 + δ)` makes `φ̃ = 1`. Morphisms descend by F.1 applied
to `Hom`. ∎

**F.3 (`W`).** Descend each reduction `P'/p^m`, compatibly by full faithfulness. The inverse limit
of a compatible system of finite projective `W_m(R)`-modules is finite projective over the
`p`-complete ring `W(R)`, and its base change to `W(R')` is `P'`. ∎

**F.4 (lattices).** `Gr_{≤λ}` is a v-sheaf on perfect rings, and `Gr_{≤µ} ⊆ Gr_{≤λ}` is a closed
sub-v-sheaf.

*Proof.*
* *Separation.* By F.1 for `E'`: an element of `W(R)^n` whose image lies in `E' ⊗ W(R')` lies in
  `E'`.
* *Effectivity.* Descend the module by F.3, then the inclusion by F.1. Injectivity and
  `p^N W^n ⊆ E` descend (descend the factorization of `p^N` through `E'`); the type is pointwise and
  invariant under perfect field extensions.
* *Closedness.* BS 7.9, the image of the proper `Dem_µ`.
* *Subcanonicity* (needed so that `X₀^perf` is a v-sheaf): unit V1. ∎

### P. Positivity

All schemes in P.1–P.4 are projective over a field `k` of characteristic `p`, of finite type (not
perfected). The application passes between perfections and finite Frobenius stages with unit P1.

**P.1 (bigraded Serre).** For a coherent `G` on `ℙ^M × ℙ^{M'}` there are `a_0, s_0` with
`H^i(G(a,s)) = 0` for `i > 0`, `a ≥ a_0`, `s ≥ s_0`.

*Proof.*
* `H^i(O(a,s)) = 0` for `i > 0` and `a, s ≥ 0`: Leray along `pr_2`, using the cohomology of `ℙ^M_R`
  (library) and flat base change; or Künneth for Čech complexes over a field.
* `O(1,1)` is ample (box product of amples), so `G` is a quotient of `O(−c,−c)^m` with coherent
  kernel `K`.
* Descending induction on `i`, starting above the length of a Čech cover:
  `H^i(G(a,s)) ↪ H^{i+1}(K(a,s))` for `a, s ≥ c`. ∎

**P.2 (Fujita for semiample twists).** Let `A` be ample and `L` semiample on `Y`. There is `k_1` with
`H^i(Y, A^k ⊗ L^c) = 0` for all `i > 0`, `k ≥ k_1`, `c ≥ 0`.

*Proof.* Let `L^r = φ^*O(1)` for `φ : Y → ℙ^M`, and let `A^{k_0}` be very ample, giving `ι_A`. Then
`ι = (φ, ι_A) : Y → ℙ^M × ℙ^{M'}` is a closed immersion. Write `k = k_0 s + j`, `c = r a + b`; then
`A^kL^c = A^jL^b ⊗ ι^*O(a,s)`. Apply P.1 to the finitely many `ι_*(A^jL^b)` for `a ≥ a_0`, and
ordinary Serre vanishing for the finitely many `L^c` with `c < r a_0`. ∎

**P.3 (Keel step).** Let `A` be ample, `D` effective Cartier, `L^N ≅ A ⊗ O(D)`, and `L|_{D_red}`
semiample. Then for every section `s` of `L^m` on `D_red` there are `e` and a section of `L^{mp^e}`
on `Y` restricting to `s^{p^e}`. In particular `L` is semiample.

*Proof.*
1. *Frobenius thickening.* Let `I = O(−D)`. Choose `c` with `(√I)^c ⊆ I`. For `q = p^f ≥ c k`,
   `x ↦ x̃^q` is a well-defined ring map `O_{D_red} → O/I^k`. It is compatible with line bundles
   (`F^*L = L^p`), and sends a section `s` of `L^m` on `D_red` to a section of `L^{mq}` on `V(I^k)`
   restricting to `s^q`. In particular `L|_D` is semiample.
2. *Chain vanishing.* For `k ≥ 1` and `c ≥ 0` there is an exact sequence
   `0 → A^{k+1}L^{c−N} → A^kL^c → A^kL^c|_D → 0`. By P.2 on `D`,
   `H¹(D, A^kL^c|_D) = 0` for `k ≥ k_1`, so `H¹(A^{k+1}L^{c−N}) ↠ H¹(A^kL^c)`. Iterate
   `⌊c/N⌋` times. One reaches `A^{k'}L^{c'}` with `c' < N` and `k' ≥ k + ⌊c/N⌋`, whose `H¹` vanishes
   for `k' ≥ k_2` by Serre vanishing for the `N` sheaves `L^{c'}`. So `H¹(A^kL^c) = 0` when
   `k ≥ k_1` and `k + ⌊c/N⌋ ≥ k_2`.
3. *Lifting.* The obstruction to lifting from `V(I^{k_1})` to `Y` lies in
   `H¹(L^{m'} ⊗ I^{k_1}) = H¹(A^{k_1}L^{m'−k_1N})`, which is zero for `m' ≥ N(k_1 + k_2)`. Apply step
   1 with `k = k_1` and `q` large.
4. *Semiampleness.* Off `D`, use `a ⊗ 1_D^j ∈ H⁰(L^{Nj})` with `a ∈ H⁰(A^j)`. On `D`, use lifts of
   generating sections. Pass to a common power. ∎

Unlike Keel's theorem, no nefness and no exceptional locus appear.

**P.4 (Keel-lite).** Let `k` be infinite, `X` projective, `A` ample, `L` a line bundle,
`V ⊆ H⁰(X, L^N ⊗ A^{-1})` a finite-dimensional subspace, and `B` its common zero locus. Let `𝓡` be a
graded subring of `⊕_m H⁰(B_red, L^m)` that is closed under `p`-th powers and generates `L|_{B_red}`
(for some `m`, the sections in `𝓡_m` have no common zero). Then:

* (Ext) for every reduced closed `Y ⊆ X` and every `t ∈ 𝓡_m`, some `t^{p^e}|_{Y∩B}` extends to a
  section of `L^{mp^e}` on `Y`;
* `L` is semiample.

*Proof.* First, (Ext) implies semiampleness of `L|_Y`, which is used inside the induction.
* At `x ∈ Y ∖ B`: take `v ∈ V` with `v(x) ≠ 0` and `a ∈ H⁰(A^j)` with `a(x) ≠ 0`; then
  `v^j ⊗ a ∈ H⁰(L^{Nj})`.
* At `x ∈ Y ∩ B`: use (Ext) with `t(x) ≠ 0`.

Now (Ext), by induction on `dim Y`. Write `Y = Y' ∪ Y_B`, with `Y_B` the union of the irreducible
components contained in `B`.
1. *Extending on `Y'`.* Since `k` is infinite, there is `v ∈ V` vanishing identically on no
   component of `Y'`. Then `D = V(v|_{Y'})` is effective Cartier on `Y'`, `L^N|_{Y'} ≅ A ⊗ O(D)`,
   `Y' ∩ B ⊆ D_red` (as `B ⊆ V(v)`), and `dim D_red < dim Y'`. By induction, (Ext) holds on
   `D_red`; hence `L|_{D_red}` is semiample, and `t^{p^e}|_{D∩B}` extends to `s_D` on `D_red`. By
   P.3, `s_D^{p^f}` extends to `Y'`. Its restriction to `Y' ∩ B = D_red ∩ B` is `t^{p^{e+f}}`.
2. *Extending on `Y_B`.* There, take `t^{p^{e+f}}` itself.
3. *Gluing.* The two sections agree on `(Y' ∩ Y_B)_red`. After a further `p`-power they agree on
   the scheme-theoretic intersection, whose nilradical is nilpotent. Since `Y` is reduced,
   `O_Y → O_{Y'} × O_{Y_B}` is injective with image the agreeing pairs, so they glue. ∎

**P.5 (application to `Gr̃_λ`).** Over `k = 𝔽̄_p`, take the following data:
* `X = Gr̃_λ` (a finite Frobenius stage) and `L = L̃ = ⊗ det Q_i`;
* `A = ⊗ det Q_i^{a_i}` with `a_0 ≫ … ≫ a_{λ_1−1} > 0`, ample by BS 8.9(i) (iterated
  `IsRelativelyAmple.eventually_isAmple_mul_pullback_pow`);
* `N > a_0`, and `V` spanned by the products `⊗ s_i^{N−a_i}` of the Plücker sections
  `s_i ∈ ∧^{r_i}(k^n) → det Q_i` of BS 8.9(ii);
* `𝓡 = ψ^*` of the compatible sections on `∂` (P.6).

Then `B = ψ^{-1}(∂)` pointwise: `x ∉ B` iff all `k^n → Q_i(x)` are surjective, iff the Demazure
filtration of `Q_x` is the image of the `p`-adic one, iff the type is exactly `λ` (BS 7.13, unit
A4). By P.4, `L̃` is semiample. Semiampleness descends from `𝔽̄_p` to `𝔽_p` (library).

**P.6 (boundary sections).** Assume `Gr_{≤µ}` is projective with `L` ample for all `µ < λ`. Order
the maximal `µ < λ` as `µ_1, …, µ_s`. A section on `∂` is a compatible family (v-descent of sections
along the closed cover). Any section on `Gr_{≤µ_1}`, possibly with prescribed vanishing at finitely
many points, extends step by step to `U_j = Gr_{≤µ_1} ∪ … ∪ Gr_{≤µ_j}`: at step `j+1` one extends
from the closed subscheme `U_j ∩ Gr_{≤µ_{j+1}}` (together with the prescribed points) of the
projective `Gr_{≤µ_{j+1}}`, which works for `L^m`, `m ≥ m_0`, by Serre vanishing on a finite stage.
Hence these sections generate `L^m|_∂` and separate the points of `∂`. ∎

**P.7 (identification, BS 8.3).** By P.5, for `m` large the sections of `L̃^m` define
`Φ : Gr̃_λ → ℙ^M`. At geometric points, `Φ(x) = Φ(y)` iff `ψ(x) = ψ(y)`:
* (⇐) all sections are compatible with `α` (E.2).
* (⇒), case `x ∉ B` or `y ∉ B`: `v^j ⊗ a` with `v(x) ≠ 0`, `a` from a very ample power of `A`,
  separates `x` and `y`, and so does `v^j` when exactly one of them lies in `B`.
* (⇒), case both in `B`: extend by (Ext) the sections of P.6 that separate `ψ(x)` from `ψ(y)`.

Let `X₀` be the reduced image of `Φ` on a finite stage, and `X = X₀^perf`. Both `Gr_{≤λ}` (F.4) and
`X` (V1) are v-sheaves. Both are quotients of `Gr̃_λ` by v-covers (proper surjective), and the
closed subschemes `Gr̃ ×_{Gr} Gr̃` and `Gr̃ ×_X Gr̃` of `Gr̃ × Gr̃` are reduced with the same points,
hence equal. So `Gr_{≤λ} ≅ X`.

`L^m` and `O(1)|_X` both pull back to `L̃^m` with the same descent datum (compare at points), so
`L^m ≅ O(1)|_X` is ample, and `L` is ample (P1). Induction on `λ` in the dominance order is
complete; for the minimal `λ` the boundary is empty. ∎

*Checks.*
* `λ = (1^r)`: `Gr̃ = Gr = Gr(r,n)^perf` and `B = ∅`.
* `λ = (2,0)`, `n = 2`: `Gr̃` is the perfection of the Hirzebruch surface `F₂`, `B` is the
  `(−2)`-curve, `L̃|_B` is trivial, and `Φ` contracts `B` to the vertex of the quadric cone. P.3
  applies with `D` the divisor of a product section, which contains `B`.

---------------------------------------------------------------------------------------------------

## 3. External theorems used, with their status

| theorem | status |
|---|---|
| Serre vanishing, cohomology of `O(a)` on `ℙ^n_R`, finiteness of cohomology of proper schemes | library |
| relative ampleness of `det Q` on Grassmannian bundles (Plücker); `L ⊗ f^*A^k` ample | library (Plücker, `RelativelyAmple`) |
| ample ⊗ globally generated is ample; semiample descends along field extensions | library |
| v-descent of `Vect`, `Pic`, Hom and Isom sheaves on perfect schemes (BS 4.1(ii), length one) | branch, proved |
| universal property of perfection; BS 3.8; pfp approximation; bundles on Frobenius limits | branch |
| Tor independence for perfect rings (BS 3.18) | library |
| Amitsur exactness at length one in all degrees with flat coefficients (BS 4.1(i) core) | route C, unit C5 (scratch, proved there; porting in progress) |
| Smith normal form over the DVR `W(k)` | Mathlib (PID Smith form, `WittVector` DVR) |
| Zassenhaus lemma, determinant of filtered vector spaces | elementary; part of D1, D2 |
| projective modules lift along nilpotent ideals; limits of compatible projectives over a complete ring | Mathlib has idempotent lifting; the limit statement is part of W3 |
| Keel's Theorem 1.9, Lemma 1.8; Artin's contraction; Nakai–Moishezon; Kleiman; Fujita vanishing for nef twists; Stein factorization; Zariski connectedness; Zhu's Theorem 8.2 | **not used** |

---------------------------------------------------------------------------------------------------

## 4. Units in dependency order (route to Theorem 8.3)

Sizes are Lean lines including docstrings. "Library" means existing TauCeti or Mathlib material.

**S0. `WittGrassmannian/Basic.lean`.** Inputs: `ProjectiveLattice`, `WittVector`. 400.
Definitions: the category `PerfRing p`; the functor `grLE p n λ : PerfRing p ⥤ Type u`
(`E ∈ ProjectiveLattice (W R) (W R)[1/p] (Fin n → _)` with `E ⊆ W(R)^n`, `p^N W^n ⊆ E`, and pointwise
type `≤ λ`); base change (from `ProjectiveLattice.baseChange`); the quotient `Q E := W(R)^n ⧸ E`.
Statement: `grLE` is a functor, and `grLE ⋯ μ ⟶ grLE ⋯ λ` for `μ ≤ λ`.

**A1. `RingTheory/WittVector/TorsionType.lean`.** Inputs: Mathlib Smith form, `WittVector` DVR. 450.
* For a perfect field `k`, a finitely generated `p`-power torsion `W(k)`-module has a unique type
  `λ(Q)`.
* `lg(p^mQ) = Σ_{i≥m} n_λ(i)`.
* The equivalences of BS 7.5 (dominance ⟺ partial sums ⟺ row-length sums ⟺ lengths of `p^mQ`).
* The type of an extension of `Q'` by a module killed by `p` is `≤ λ(Q') + (1^r)` (dual form of the
  estimate in BS 7.13).

**A2. `RingTheory/WittVector/TorsionModule.lean`.** Inputs: A1, `Perfect/Tor`. 500.
* BS 7.3: constant type implies `p^iQ/p^{i+1}Q` is finite projective of rank `n_λ(i)`.
* BS 7.7: projective dimension `≤ 1` iff cokernel of an isogeny.
* BS 7.8: an `R`-module is projective iff it has projective dimension `≤ 1` over `W(R)`.
* The kernel of `E ↠ G`, with `E` finite projective over `W(R)` and `G` finite projective over
  `R`, is finite projective.
* A.1 (base change exactness).

**A4. `RingTheory/WittVector/TorsionFiltration.lean`.** Inputs: A1, A2. 450.
Over a perfect field: `Q` has a filtration with `gr^i ≅ k^{n_λ(i)}` iff `λ(Q) ≤ λ`; the filtration
is then the `p`-adic one iff `λ(Q) = λ`. The locus `Quot(Q/p, n_λ(0))_{≤λ−1}` is described by the
incidence inequalities of BS 7.13.

**A5. `AlgebraicGeometry/Grassmannian/Incidence.lean`.** Inputs: library Grassmannian, A4. 450.
E.1 and E.2 over any field (connectedness, nonemptiness), and the topological lemma: a proper
surjection with connected fibres onto a connected scheme has connected source.

**G1. `AlgebraicGeometry/Grassmannian/Relative/UniversalProperty.lean`.** Inputs:
`Grassmannian/Relative/*`, `Grassmannian/Quotient/Bundle`. 700.
For a finitely presented quasi-coherent `E` on `X`, the relative Grassmannian represents locally
free quotients of rank `r` of `E_T` over `X`-schemes `T`; its universal quotient; the perfected
version on perfect schemes.

**G2. `AlgebraicGeometry/WittGrassmannian/Demazure.lean`** (two files: representability; image and
fibres). Inputs: G1, A2, A4, A5. 900.
For a Witt torsion module `Q` on a perfect scheme `S`:
* `Dem_λ(Q) → S` and `Fl(Q) → S` are representable, proper and perfectly finitely presented
  (BS 7.11);
* the image of `Dem_λ(Q) → S` is the type `≤ λ` locus, which is closed (BS 7.9, 7.13 first part);
* `Dem_λ(Q) → S` is an isomorphism over the type `= λ` locus (pointwise uniqueness plus
  separatedness; no BS 6.10);
* geometric fibres are connected (E.2).

**G3. `AlgebraicGeometry/WittGrassmannian/Resolution.lean`.** Inputs: G1, G2, A2,
`RelativelyAmple`. 600.
* BS 8.6: `Gr̃_λ` is the perfection of a smooth projective tower of Grassmannian bundles.
* BS 8.9(i): `⊗ det Q_i^{a_i}` is ample for `a_0 ≫ … > 0`.
* BS 8.9(ii): the Plücker sections; the characterization `B = ⋂ V(σ) = ψ^{-1}(type < λ)`.

**V1. `AlgebraicGeometry/Sites/VTopology/Subcanonical.lean`.** Inputs: branch degree-0 Amitsur,
`IsVSurjective`. 400.
Every qcqs (perfect) scheme represents a v-sheaf on affine perfect schemes (BS 4.2): ring
equalizers (branch), then gluing along opens, which descend because v-covers are submersive.

**W1. `RingTheory/WittVector/VCoverEqualizer.lean`.** Inputs: branch length-one degree 0,
`WittVector/BaseChange`. 400.
F.1 for `W_m` and `W`; `W_m(R'⊗_R R') = W_m(R') ⊗ W_m(R')` for perfect rings; the identification
of `ker(W_m → W_{m−1})` with Frobenius-twisted `R`, square zero for `m ≥ 2`.

**W2. `RingTheory/WittVector/VDescent.lean`.** Inputs: W1, route C unit C5, branch length-one
descent. 700.
F.2 (effective descent of finite projective `W_m(R)`-modules along v-covers of perfect rings,
with Hom).

**W3. `RingTheory/WittVector/VDescentLimit.lean`.** Inputs: W2. 500.
F.3 for finite projective `W(R)`-modules; Hom sheaves (BS 4.4 for affine tests).

**W4. `AlgebraicGeometry/WittGrassmannian/VSheaf.lean`.** Inputs: S0, W1, W3, G2. 450.
F.4: `grLE` is a v-sheaf on perfect rings; closed sub-v-sheaves `grLE μ ⊆ grLE λ`; the open
stratum `Gr_λ`.

**D1. `LinearAlgebra/ExteriorPower/Filtered.lean`.** Inputs: Mathlib exterior powers. 400.
Determinants of finite projective modules with a finite filtration with projective gradeds;
compatibility with refinements; the determinant of a rank-2 module with two sublines (the `θ` of
B.1, globally); base change.

**D2. `RingTheory/WittVector/DeterminantPointwise.lean`.** Inputs: D1, A1. 500.
B: `ι_F` for complete flags of finite length `W(k)`-modules; B.1; B.2 with its bound.

**D3. `AlgebraicGeometry/WittGrassmannian/Swap.lean`.** Inputs: D1, D2, A2, branch Hom sheaves.
400.
C.1 (swap isomorphism in families via the closed cover `{Δ, Δ'}`); its pointwise values.

**D4. `AlgebraicGeometry/WittGrassmannian/Determinant.lean`** (two files: descent datum;
properties). Inputs: D3, G2, branch `Pic` stack. 900.
D.1: `det(Q)` for Witt torsion modules over perfect schemes; naturality; additivity;
independence of choices. D.2 (Demazure filtrations, BS 8.8). D.3 (BS 6.11).

**D5. `AlgebraicGeometry/WittGrassmannian/DetLine.lean`.** Inputs: D4, S0, A5, G2. 400.
* `detLine E` for `E ∈ grLE λ R`, natural in `R`; compatibility with `μ ≤ λ`; `ψ^* L ≅ L̃`.
* Sections of `L̃^m` on `Gr̃_λ ×_{Gr} S` descend to `S` (E.2 argument).
* `L̃` is trivial on `ψ`-fibres.

**P1. `AlgebraicGeometry/Frobenius/Perfection/LineBundle.lean`.** Inputs: branch Frobenius
limits. 600.
For `X₀` of finite type over a perfect field:
* `Pic(X₀^perf) = colim_F Pic(X₀)` (BS 3.5);
* sections are the colimit of sections on Frobenius stages;
* ample on `X₀^perf` iff ample on a stage (BS 3.6);
* Serre vanishing in the form used by P.6.

**P2. `AlgebraicGeometry/Cohomology/ProjectiveSpace/Bigraded.lean`.** Inputs: library
`ProjectiveSpace` cohomology, flat base change. 700.
P.1 (bigraded Serre vanishing on `ℙ^M × ℙ^{M'}`).

**P3. `AlgebraicGeometry/LineBundle/Semiample/FujitaVanishing.lean`.** Inputs: P2, library
`Semiample`. 400.
P.2.

**P4. `AlgebraicGeometry/LineBundle/Semiample/Lifting.lean`.** Inputs: P3. 600.
P.3 (Frobenius thickening, chain vanishing, lifting, Keel step).

**P5. `AlgebraicGeometry/LineBundle/Semiample/Induction.lean`.** Inputs: P4. 600.
P.4 (Keel-lite, abstract).

**P6. `AlgebraicGeometry/WittGrassmannian/Boundary.lean`.** Inputs: P1, W4, D5, induction
hypothesis as a hypothesis. 500.
P.6: compatible sections on `∂ = ⋃ Gr_{≤µ}` generate and separate points.

**P7. `AlgebraicGeometry/WittGrassmannian/Projective.lean`** (two files: semiampleness of `L̃`; the
identification and Theorem 8.3♭). Inputs: P5, P6, G3, D5, W4, V1, P1. 800.
P.5, P.7, the induction on dominance, and the statement of §1.1.

Dependency order: `S0, A1 → A2 → A4 → A5 → G1 → G2 → G3`; `V1`; `W1 → W2 (+C5) → W3 → W4`;
`D1 → D2 → D3 → D4 → D5`; `P1, P2 → P3 → P4 → P5`; `P6 → P7`.

Total: 25 units (5 of them can be split in two), about 13 500 lines, plus 15–25 % for reviews,
splitting and API. This gives the 14 000–20 000 lines of the summary.

---------------------------------------------------------------------------------------------------

## 5. Coverage of the whole paper (sections 2–12)

"Branch" means proved and committed on `bs17/vdescent-sync`. Size estimates use two bases: the
branch (20 000 lines and 60 units for 4.1(ii) at length one), and the per-unit sizes of §4 and of
`coho/PLAN.md`.

| part | state | missing | size |
|---|---|---|---|
| §2.1–2.6 v-covers, valuation tests, h-covers, inductive level | mostly done (branch: v-covers, v-topology, refinement by blowups, Noetherian case) | inductive level of proper maps (2.6) as stated | 800, 2 units |
| §2.7–2.15 h-topology, Theorem 2.9, Corollaries 2.11, 2.14, 2.15 | partly done: the h-site exists; descent of vector bundles proved by the branch route | Theorem 2.9 for sheaves of sets and groupoids (1-truncated, honest in 1-categories); for spaces it needs ∞-categories; 2.11/2.15 for abelian sheaves are route C's S1–S4, E1–E6 | 1-truncated: 2 500, 6 units; cohomological: in `coho/PLAN.md` |
| §3.1–3.9 perfect schemes, BS 3.5, 3.6, 3.7, 3.8 | mostly done (3.1–3.4, 3.8 on branch) | 3.5–3.6 (unit P1); 3.7 (étale sites of `X` and `X^perf`) | 1 200, 3 units |
| §3.10–3.15 pfp maps, models, properness | mostly done (roadmap 0.2) | statement of 3.13 for non-affine targets | 400, 1 unit |
| §3.16–3.18 Tor independence | done (`Perfect/Tor.lean`) | — | — |
| Theorem 4.1(ii), length one; Corollary 4.4 (length one); Proposition 4.5; Lemma 4.6 | done | — | — |
| Theorem 4.1(i), length one (v-cohomology) | partly done (route C: C1, C2 finished, C3–C5 proved in scratch) | C3–C5, S1–S4, E1–E6 | 2 500–3 500, 13 units (`coho/PLAN.md`) |
| Theorem 4.1 and Corollary 4.4 for `W_m`, `W`, affine | not started | W1–W3 (deformation); v-cohomology for `W_m` by induction on `m` (roadmap 2.2) | 1 600 + 600, 4 units |
| Theorem 4.1 for `W_m`, non-affine (roadmap 2.6) | not started | Zariski gluing with Witt localization | 800, 2 units |
| §5.1–5.2 `Pic^ℤ`, graded lines, stack | not started; elementary at the level of Picard groupoids | symmetric monoidal groupoid with Koszul sign; v-stack from 4.1(ii) | 700, 2 units |
| §5.3–5.7 determinant on K-theory spectra, dévissage, supported K-theory | **needs ∞-categories and K-theory spectra** | see §6 | not estimated |
| §6.1 full faithfulness for proper maps with connected fibres | not started | Zariski connectedness, or Stein factorization over non-Noetherian bases by approximation | 1 500, 3 units |
| §6.2–6.4, 6.6, 6.8 fibral descent criterion with `Rf_*O = O` | not started (**not needed for 8.3**) | w-local products of valuation rings, rank reduction, derived base change over valuation rings | 4 000–6 000, 10 units |
| §6.9, 6.10 cohomological criterion; points ⇒ isomorphism | not started (6.10 by the referee's route is cheap) | 6.9: Frobenius argument over rank-one valuation rings | 6.9: 1 500, 3 units; 6.10: 400, 1 unit |
| §6.11 triviality of `⊗ det gr` | corollary of D4 | — | 200, in D4 |
| §6.12–6.14 connected-fibre criterion | not started | spherically complete fields, finite presentation of normalizations (BGR), Raynaud–Gruson flatness | 4 000+, 8 units |
| §7.1–7.11 types, dominance, isogenies, Demazure scheme | not started | A1, A2, A4, G1, G2 | 3 000, 6 units |
| §7.13–7.14 image and fibres of the Demazure scheme | not started | image and connectedness by A4, A5, G2; the stronger `RΓ = k` needs 6.9 | 450 (+1 500 for `RΓ`) |
| §8.1, 8.4–8.6, 8.9 functor, resolution, ampleness on the resolution | not started | S0, G3 | 1 000, 2 units |
| §8.8 line bundle `L` | not started | D1–D5 (geometric, no K-theory) | 2 600, 5 units |
| §8.10–8.11 strict nefness, bigness | not needed; 8.10 follows from 8.3; 8.11 from G3 | — | 150 |
| Theorem 8.3 | not started | V1, W4, P1–P7 | 4 800, 9 units |
| Theorem 8.2 (Zhu) | citation in the paper; follows from 8.3 | — | 50 |
| §9.1–9.2 loop groups, Greenberg realization | not started | Greenberg functor for perfect `k`, ramified Witt vectors `W_{O_K}` (TauCeti has ramified Witt vectors), strict ind-schemes | 2 500, 5 units |
| §9.4–9.5 `Gr_G` as fpqc quotient; lattices for `GL_n` | not started | torsors over `W_{O_K}(R)`, fpqc sheafification, Kreidl's theorem | 2 000, 4 units |
| §9.6 ind-quasi-projectivity for general `G`; ind-projectivity for parahorics | **blocked by missing theory**: faithful representation with quasi-affine quotient over a DVR (Pappas–Rapoport 1.b), Zhu 1.20, Bruhat–Tits ind-properness of parahorics (Zhu 1.5.2) | Bruhat–Tits theory of parahoric group schemes | >10 000; supplier roadmap ReductiveGroupsPartII |
| §9.7 `π_0` via the Kottwitz map | **blocked by missing theory** (Iwahori–Weyl group, Kottwitz map) | as above | >5 000 |
| §10.1 `Gr_{SL_n}`, ample `L` | partly reduced to 8.3: restriction of scalars to `GL_{ne}` | ramified version of S0; normalized determinant | 1 000, 2 units |
| §10.2–10.3 central extension | not started | `H⁰(Gr_{SL_n} ⊗ R, O) = R`: bounded pieces are connected (images of connected `Gr̃`), plus flat base change over `𝔽_p` | 800, 2 units |
| §10.4 comparison with Steinberg's extension and the tame symbol | **needs `K₂`**: Steinberg group, Matsumoto's theorem, tame symbol | supplier roadmaps AlgebraicKTheory, K2SymbolsBrauer | >5 000 |
| §10.5 sections infinite-dimensional, restriction surjective | not started; elementary given 8.3 and P1 | Serre vanishing on Frobenius stages, countable exhaustion | 500, 1 unit |
| Question 10.6 | open questions | — | — |
| §11.1 perfect simplicial rings are discrete; 11.9–11.11 | **needs simplicial commutative rings** (Mathlib has simplicial objects but no animated rings) | underived content is BS 3.18 (done) | animated rings: >5 000 |
| §11.2 descendable maps (11.14–11.26) | **needs `E_∞`-rings / stable ∞-categories** for 11.15 and 11.26 | a homotopy-category form (index of descendability, 11.17–11.23, 11.25) is 1-categorical in `D(A)`; descent of objects (11.15) is not | 1-categorical part: 3 000, 7 units |
| §11.3–11.4 h-descent of `D_qc`, `Perf` (Theorem 11.2) | **needs ∞-categories** | for `Perf^{[0,0]}` = vector bundles it is done (4.1); for `Perf^{[a,b]}` one needs `(b−a+1)`-categorical descent; 11.29–11.31, 11.35 (Kunz) are classical and partly done (`Perfect/Projective/Dimension`) | classical part: 1 500, 4 units |
| §11.5 Witt vector cohomology with `F` or `p` inverted | needs spectra or at least derived limits of cosimplicial complexes; lemma 11.45 uses derived fibre products | a cohomology-group version on Noetherian bases is classical (Berthelot–Bloch–Esnault) | 3 000+, 7 units |
| §12 determinants, `E_∞`-monoids, Segal machine, K-theory spectra | **needs ∞-categories**; 12.1–12.3 (strict symmetric monoidal categories, `det : Vect → Pic^ℤ`) are 1-categorical; 12.18 on `π_0, π_1` is classical (`K₀ = ℤ`, `K₁ = R^×` for local rings) | Segal's theorem 12.9, group completion | 1-categorical part: 1 000, 3 units |

Totals:
* without the parts that need ∞-categories, `K₂` or Bruhat–Tits theory: about 45 000–55 000
  further lines and 110–130 units, of which the route to 8.3 is 14 000–20 000;
* the parts marked "needs": their foundations alone exceed 30 000 lines.

---------------------------------------------------------------------------------------------------

## 6. Infinity-categories, K-theory spectra, `E_∞`-rings: what exists, what is the smallest foundation, what substitutes

* **What exists.** Mathlib has quasicategories, simplicial sets, simplicial objects, model
  categories and the derived category of an abelian category as a triangulated 1-category.
  TauCeti adds Grothendieck groups of exact and triangulated categories, DG and `A_∞` material,
  spectral objects and Reidemeister determinant lines over fields (upstream). There are no stable
  ∞-categories, no spectra, no `E_∞`-monoids or rings, no K-theory spaces and no animated rings.
* **§5 (determinant on supported K-theory).** In the paper it serves the line bundle `L` (8.8,
  10.1), the triviality 6.11 and remark 7.12. The 1-truncated substitute of §D:
  * a determinant on the exact category of Witt torsion modules of projective dimension one;
  * additive on exact sequences and natural in perfect schemes;
  * built by v-descent of a groupoid-valued stack.

  It gives the same theorems 6.11, 8.3, 8.8, 10.1. It does not give Theorem 5.7 as stated (a map
  of spectra on `Perf(W(X) on X)`). Supported perfect complexes include objects such as
  `W(R)/(p, [x])` of projective dimension 2, which have no flag by vector bundles. The smallest
  foundation for 5.7 itself is:
  * connective K-theory of exact categories as a 1-truncated object (Deligne's virtual category,
    a Picard groupoid), which suffices because the target `Pic^ℤ` is 1-truncated;
  * Quillen dévissage in that 1-truncated form (`π_0`, `π_1` only);
  * the comparison of the virtual category of `Perf(W(R) on R)` with that of `R` for perfections of
    regular rings (BS 5.6);
  * de Jong's alterations to reach all perfect schemes by h-descent;
  * v-sheafification of Picard groupoids, available through 4.1(ii) on the branch.

  De Jong's theorem is the most expensive item (>15 000 lines by itself). Footnote 10 of the paper
  confirms that 1-truncated objects (a 2-category of groupoids) suffice.
* **§10.4.** Needs `K₂` of fields (Matsumoto) and the boundary map of the localization sequence in
  degree 2. The low-degree substitute is classical algebra (Steinberg group, symbols, tame symbol),
  not ∞-categorical, but large.
* **§11.** Theorem 11.2 is genuinely ∞-categorical for `D_qc`. For bounded Tor-amplitude it is
  `n`-truncated and could be done in `(n+1)`-categories, but there is no such framework in the
  library. The classical consequences used elsewhere are:
  * `Perf^{[0,0]}` descent = 4.1, done;
  * finite Tor dimension 11.29;
  * finite global dimension 11.31 (partly done);
  * Kunz 11.35;
  * boundedness 11.30.

  These are underived and cost about 1 500 lines. Descendability (11.14–11.25) has a meaningful
  1-categorical part (nilpotence of `F^{⊗m} → A` in the homotopy category).
  * Theorem 11.15 (descent of module categories) needs ∞-categorical limits.
  * Theorem 11.26 needs Bhatt–Halpern-Leistner's Tannaka duality for compact localizations
    (`E_∞`).
  * Roadmap 4.4 contains an alternative argument over discrete valuation rings that replaces
    BHL 1.10 by a classification of idempotent algebras in `D(V)`. That alternative needs only
    symmetric monoidal derived categories of a DVR, but still uses descent of algebras.
* **§12.** Only 12.1–12.3 and 12.18 at the level of `π_0, π_1` are 1-categorical; Segal's machine
  (12.9) is the smallest missing foundation, and the paper uses §12 only to feed §5.

---------------------------------------------------------------------------------------------------

## 7. Risks and checks before starting

* **G1.** The relative Grassmannian's universal property for finitely presented (non-locally-free)
  `E` is the largest geometric gap. If it is hard, represent `Fl(Q)` over affine `S` with the module
  Grassmannian `G(1, M)` (which has its functor of points), and glue by Zariski descent.
* **P2.** The size depends on whether the library's Leray or `PushforwardAcyclic` material applies
  to `ℙ^M × ℙ^{M'} → ℙ^{M'}`. If not, use Künneth for Čech complexes over a field.
* **P.4** needs an infinite field. Do P5–P7 over `𝔽̄_p`; descend semiampleness and ampleness
  (library); build `Φ` over `𝔽_p` from the descended semiample `L̃`.
* **Sign conventions** in D1–D3 must be fixed once (ungraded lines, `det(V) ≅ det(V') ⊗ det(V/V')`
  sub first). B.1 is then a tautology of the definitions; write D2 with the swap lemma in mind.
* **C5 (route C)** is the only dependency on unfinished work. W2 uses it in degree 1 only.
* **Statement placement:** S0 and the `WittGrassmannian/` files belong beside
  `AlgebraicGeometry/AffineGrassmannian/`. The placement rubric may ask for
  `AffineGrassmannian/Witt/`.

## DEFERRED (edits of existing files; not made)

* `Grassmannian/Relative/Basic.lean`: add the universal property (G1 would otherwise be a new file
  depending on it).
* `Algebra/Module/ProjectiveLattice.lean`: a lemma that base change along `W(R) → W(R')` preserves
  isogenies (`p^N`-saturation), used in S0 and W4.
