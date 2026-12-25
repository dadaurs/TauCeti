# BS17 after §4: a plan for Theorem 8.3 and coverage of the whole paper

Paper: B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, arXiv v3 (text in
`scratchpad/roadmap/paper/bs17.txt`). Keel's paper (arXiv alg-geom/9703003) was read for this plan; a
local copy is in `scratchpad/paper/keel/`. Written 24 Dec 2026, revised the same day after a referee
report. The previous version is `paper/PLAN.old.md`; §8 lists what changed and why.

**Summary.** Theorem 8.3 has a complete route that avoids K-theory (§5), the descent theorems of §6
(6.2–6.9, 6.13), Demazure schemes as schemes (7.11), Zhu's algebraic space (8.2), Keel's theorem,
Artin's contraction theorem, Nakai–Moishezon, Kleiman, Stein factorization and Fujita's theorem for
nef bundles. It rests on five arguments, each proved in §2:

1. **Everything on the Witt side is affine (§V).** Each perfect ring `R` has a v-cover by a product
   `∏ V_i` of perfect valuation rings. Over it all flags and Demazure filtrations exist. No Witt
   module on a non-affine scheme and no moduli scheme of flags is needed.
2. **Determinant line (§B, §D).** `det(Q)` over a perfect ring is built from complete flags. A
   pointwise map into the exterior algebra of `gr_p Q` gives the canonical isomorphisms, signs
   included. This replaces 5.7, 6.8, 6.9, 6.11.
3. **Natural functions on Demazure filtrations are constant (§E).** This replaces `RΓ = k` of 7.13–7.14
   and all connectedness statements. It is linear algebra and `k[t] ∩ k[t⁻¹] = k`.
4. **Positivity (§P).** A "Keel-lite" semiampleness theorem, by noetherian induction over closed
   subschemes of the resolution, with the explicit sections of 8.9. It replaces Keel 1.8, 1.9 and
   8.10–8.11, and works over `𝔽_p` directly.
5. **Identification (§P.7).** Descended sections map `Gr_{≤λ}` to a projective space; the image is
   the representing scheme.

Cost: 28 units, about 13 000 lines as specified in §4; with reviews, splitting and API expect 28–34
units and 16 000–20 000 lines. The only input not yet committed is the Amitsur exactness of `coho/`
unit C5 in degree one, being ported now, and it has a short substitute (§F). R0, R1, A1, A2, A5, D1
(after A2), G1 and P2 can start now.

---------------------------------------------------------------------------------------------------

## 0. Inventory

Checked by reading files on the branch `bs17/vdescent-sync` (Lean 4.37.0) and on `refs/upstream/main`
(Lean 4.38.0-rc2, 21 Dec). Names marked * were elaborated in `paper/chk/Chk.lean`.

| topic | state | where |
|---|---|---|
| finite projective lattices, base change along `W(R) → W(R')` | exists | `Algebra/Module/ProjectiveLattice.lean` |
| affine Grassmannian | **only equal characteristic** (Laurent series) | `AlgebraicGeometry/AffineGrassmannian/*`, `RingTheory/AffineGrassmannian/Lattice/*`; upstream adds `FunctorOfLattices` |
| Witt affine Grassmannian, Schubert bounds, types of torsion `W(k)`-modules, dominance of partitions, Demazure filtrations | **none** | — |
| Witt vectors of rings | `W(∏ R_i) ≅ ∏ W(R_i)` (`WittVector.piEquiv`*), `W(R)/p ≅ R`, completeness, DVR for a perfect field, Picard groups | `RingTheory/WittVector/*`, `RingTheory/PicardGroup/WittVector.lean` |
| finite projective modules lift along complete ideals | exists (`TauCeti.exists_finite_projective_lift`*) | `Algebra/Module/Projective/Lift.lean` |
| Witt vectors on schemes | the sheaves of rings `WO_X`, `W_nO_X` and Witt ideals only; **no modules over them** | `AlgebraicGeometry/Scheme/WittVector/*` |
| Grassmannian `G(k,M)` over a ring: functor of points on affine schemes, universal quotient bundle, rank-condition loci, Schubert loci, projectivity | exists (`schemeHomEquiv`*) | `Grassmannian/{Points,Quotient/Bundle,RankLocus,Schubert,Projective}.lean` |
| Plücker | absolute closed immersion `G(k,M) → G(1, ⋀^k M)` over `Spec R` (`pluckerHom`*), described on points | `Grassmannian/Plucker.lean` |
| `O(1)` on `G(k,M)` = determinant of the universal quotient, its ampleness; relative Plücker map | **none**, on the branch or upstream | — |
| relative Grassmannian `G(k,E)`, any base, any quasi-coherent `E` | branch: glued, separated, proper. Upstream also: classifying sections, universal quotient, mutually inverse bijections between `T → G(k,E)` over a fixed `g` and rank-`k` quotients of `g^*E`; compatibility with base change in `T` is stated there as not proved | branch `Grassmannian/Relative/*`; upstream adds `Relative/{Quotient,Classified}.lean` |
| relative flag bundles, properness, local projectivity | upstream (branch has `RelativeFlag/{Basic,Forget}`) | upstream `Schubert/RelativeFlag/*` |
| determinants of vector bundles | `⋀^r`, locally constant rank, pullback, `det E ⊗ det G ≅ det F` for short exact sequences (sub first), naturality, associativity for `A ⊆ B ⊆ C`; the same over rings | `VectorBundle/Determinant/{Basic,Pullback,LocallyConstantRank,ShortExact/*}.lean`, `LinearAlgebra/ExteriorPower/{ShortExact,ProjectiveDeterminant,ProjectiveDeterminant/BaseChange}.lean` |
| Picard groupoids | `PicardGroupoid` with `π₀`, `π₁`; the Picard groupoid of a scheme, its pseudofunctor, fpqc stack, v-stack on perfections and on perfect schemes | `CategoryTheory/Monoidal/PicardGroupoid.lean`, `LineBundle/PicardGroupoid/{Basic,Pseudofunctor,Descent}.lean`, `Descent/Perfection/VStack/{Invertible,Perfect}.lean` |
| `ℤ`-graded lines with Koszul sign, determinant functors, K-theory spectra, `E_∞`-monoids | **none**; `K₀` of exact and triangulated categories exists; upstream has determinant lines of complexes over fields | `CategoryTheory/GrothendieckGroup/*` |
| ample: affine pullback*, products*, `L ⊗ f^*A^k` for `L` relatively ample*, global generation of `F ⊗ A^k`, ample + proper ⇒ projective (`IsProjectiveOver.of_isAmple`*), descent from a limit of schemes | exists | `LineBundle/{Ample,RelativelyAmple,GlobalGeneration/Ample,Limit}.lean`, `ProjectiveSpectrum/ProjectiveOver/Ample.lean` |
| maps to projective space from sections, recovery of the line bundle | exists | `LineBundle/ProjectiveMap/*` |
| semiample classes | exists | `LineBundle/Semiample/*` |
| coherent cohomology: long exact sequences, Serre vanishing for an ample bundle on a proper scheme over a Noetherian ring, finiteness, vanishing above the size of an affine cover | exists | `Cohomology/{LongExactSequence,Ample,FiniteCover,Proper/*}.lean` |
| Frobenius through thickenings: `V(J^n) → V(J)` for `n ≤ p^e` (`subschemePowFrobenius`*) | exists | `Frobenius/IdealPower.lean` |
| perfection as limit of the Frobenius tower; bundles, morphisms and sections on `X^perf` come from a stage (BS 3.5, Stacks 0EXB) | exists | `Frobenius/Perfection/*`, `VectorBundle/Perfection.lean` |
| gluing sheaves of modules along open immersions; Zariski descent of bundles | exists | `Modules/Gluing.lean`, `LineBundle/Zariski/Descent.lean`, `Descent/Perfection/Fppf.lean` |
| v-covers of rings, v-surjective families, `IsVSurjective.of_universallyClosed`*, degree-0 descent of functions and flat modules along v-covers of perfect rings (`isEffective_of_perfectRing`*) | exists | `RingTheory/RingHom/VCover*`, `Morphisms/VSurjective.lean`, `RingTheory/Perfect/VCoverDescent.lean` |
| BS 4.1(ii) at length one: `Vect`, `Pic`, Hom, Isom, fixed rank on perfect schemes | **proved** | `Descent/Perfection/VStack/*` |
| BS 4.1(i) at length one | route C of `coho/PLAN.md`: C1–C3 committed, C4–C5 being ported, rest open | `RingTheory/AlgComplex/*` and scratch |
| BS 4.1 for `W_m`, `m ≥ 2`, and `W`; subcanonicity (4.2) | **none**; also no statement that v-covers are topological quotient maps | — |
| closed image of `Spec` under specialization | Mathlib (`isClosed_range_of_stableUnderSpecialization`*) | — |
| Keel, Fujita, Kleiman, Stein factorization, homogeneous prime avoidance | **none** | — |
| de Jong's alterations | definitions only | `Morphisms/Alteration*` |
| Witt loop groups, Greenberg functor, parahorics, Kottwitz map | **none** (ramified Witt vectors exist) | `RingTheory/WittVector/Ramified/*` |

---------------------------------------------------------------------------------------------------

## 1. Decisions

### 1.1 Form of the statement

Work with functors on the category `PerfRing p` of perfect `𝔽_p`-algebras. Fix `n` and an antitone
`lam : Fin n → ℕ`. For a perfect ring `R`, `Gr_{≤λ}(R)` is the set of `W(R)`-submodules
`E ⊆ W(R)^n` that are finite projective, contain `p^N W(R)^n` for some `N`, and have type at most
`λ`: for every prime `x` of `R`, `(W(R)^n/E) ⊗ W(k(x)) ≅ ⊕_j W(k(x))/p^{µ_j}` with `µ ≤ λ`
(dominance with equal total). Functoriality: `E ↦` the `W(R')`-span of its image. It is
`E ⊗ W(R')`, because `E ⊗ W(R')` is projective, hence `p`-torsion free, and `E → W(R)^n` is
invertible up to `p^N`.

A *system* `M` on a functor `F : PerfRing p ⥤ Type` assigns to `ξ ∈ F(R)` an `R`-module `M_ξ` and to
`f : R → R'` an `f`-semilinear map `M_ξ → M_{f ξ}`, functorially, inducing `R' ⊗_R M_ξ ≅ M_{f ξ}`
(unit R0). A *line system* has invertible values. The natural line bundle of BS 8.3 is the line
system `E ↦ det(W(R)^n/E)` on `Gr_{≤λ}` (§D). For a scheme `X` over `𝔽_p`, a line bundle on `X^perf`
restricts to a line system on `R ↦ Hom(Spec R, X) = Hom(Spec R, X^perf)`.

**Theorem 8.3♭.** There are a projective `𝔽_p`-scheme `X`, an isomorphism of functors
`e : Gr_{≤λ} ≅ (R ↦ X(R))` on perfect rings, an **ample** line bundle `𝓛` on `X^perf`, and an
**isomorphism of line systems** `e^*𝓛 ≅ det(W^n/E)`. The Lean shape (checked to parse with
placeholders in `paper/chk/Chk.lean`; `λ` is a reserved token, so the variable is `lam`):

```lean
theorem WittGrassmannian.exists_isProjective_iso_grLE (lam : Fin n → ℕ) (hlam : Antitone lam) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Spec (.of (ULift.{u} (ZMod p)))) (_ : IsProjective f)
      (e : grLE p lam ≅ perfectPoints p X) (L : InvertibleSheaf (X.perfection p _)),
      (LineBundleClass.mk L).IsAmple ∧
        Nonempty ((L.system p).pullback e.hom ≅ detLine p lam)
```

The isomorphism is one of invertible modules `L_{e(E)} ≅ det(W(R)^n/E)`, compatible with every
`R → R'`; equality of Picard classes on each test ring would be weaker and is not used. The proof
gives more, kept as intermediate results: some power `𝓛^m`, `m ≥ 1`, is the pullback of `O(1)` under
the embedding of `X`, and the inclusions `Gr_{≤µ} ⊆ Gr_{≤λ}` are closed. By BS 3.5 (branch), `𝓛`
comes from an ample bundle on `X` after a Frobenius twist, which is BS's "perfectly finitely
presented, with ample `L`". Zhu's 8.2 is a corollary.

### 1.2 Affine test objects only, on the Witt side

The first version used `Fl(Q)`, `Dem_λ(Q)` and their fibre products as schemes, hence Witt torsion
modules on non-affine perfect schemes, a theory that does not exist. §V removes the need. The one
scheme built from Witt data is the resolution `Gr̃_λ`. Only the reductions `E_i/pE_i`, honest vector
bundles, have to be sheaves on it, and they come from systems (units N1, G2, G3). So no unit defines
a `WO_X`-module. §2.6 of the roadmap (non-affine Witt descent) is not needed either.

### 1.3 Positivity: Keel-lite

Keel's 1.9 uses Artin's algebraization and contraction and Nakai on an algebraic space; 1.8 uses
Kollár's quotients. Instead: **if `L^N ≅ A ⊗ O(D)` with `A` ample, `D` effective Cartier and
`L|_{D_red}` semiample, then `L` is semiample.** `L` is not assumed nef. The proof is Frobenius
thickening plus a chain of exact sequences that uses Serre vanishing and a uniform vanishing for
semiample twists (P.2), itself a short induction from Serre vanishing.

### 1.4 The relative Grassmannian is not needed

The tower `Gr̃_λ` is a sequence of Grassmannian bundles. A step can be cut out of
`X × G(r, 𝔽_p^M)`: if `E ⊗ A^k` is a quotient of `O^M`, rank-`r` quotients of `E` are rank-`r`
quotients of `O^M` that kill a kernel, a closed condition (§G). Projectivity and ampleness of
`A^j ⊗ det` then come from the absolute Plücker embedding, which is on the branch. The alternative
is to wait for upstream's `Relative/Classified.lean`, add naturality in `T`, and prove a relative
Plücker theorem. That costs more. **Do not** develop a second universal property of
`Grassmannian/Relative` on this branch.

### 1.5 Base field

Everything is done over `𝔽_p`. The infinite field of the first version is replaced by homogeneous
prime avoidance (P.4). No passage to `𝔽̄_p` and no descent of semiampleness.

---------------------------------------------------------------------------------------------------

## 2. Mathematics: complete proofs of the steps the library lacks

Conventions: rings `R`, `R'`, fields `k`, `K` are perfect of characteristic `p`. The residue fields
of a perfect ring are perfect, and `R' ⊗_R R''` is perfect (library). Perfect rings are reduced.
So an element, or a map to a projective module, is zero if it is zero at all residue fields.

A *Witt torsion module* over `R` is a finitely generated `W(R)`-module `Q`, killed by some `p^N`, of
projective dimension `≤ 1`; equivalently (BS 7.7) `Q = P/E` with `P` finite free, `E` finite
projective and `p^N P ⊆ E`. `Q_{R'} := Q ⊗_{W(R)} W(R')`. A *filtration with projective gradeds* is
`Q = F_0 ⊇ F_1 ⊇ … ⊇ F_r = 0` with each `F_i/F_{i+1}` killed by `p` and finite projective over `R`.
It is a *complete flag* if all gradeds are invertible.

### A. Witt torsion modules

**A.1.** Let `0 → F → Q → G → 0` be exact, `Q` a Witt torsion module, `G` finite projective over `R`.
Then `F` is a Witt torsion module, and the sequence stays exact after `⊗ W(R')`. Extensions of Witt
torsion modules are Witt torsion modules.

*Proof.* `pd G ≤ 1`: `G` is a summand of `R^m = W(R)^m/p`. Choose `P → Q` onto with `P` finite free
and kernel `E`. The kernel `K` of `P → G` is finitely generated projective, and `F = K/E`.
`Tor_1^{W(R)}(R, W(R')) = W(R')[p] = 0`, so `Tor_1(G, W(R')) = 0`. Extensions: horseshoe. ∎

So all `F_i` and `Q/F_i` of a filtration with projective gradeds are Witt torsion modules, and the
filtration base changes.

**A.2.** If `R → S` is injective, `S` perfect, then `Q → Q_S` is injective.

*Proof.* `W(S)/W(R)` has no `p`-torsion: if `py ∈ W(R)` then all `y_i^p ∈ R`, and `y_i ∈ R` because
`R` is perfect and `S` reduced. Let `x ∈ P` be zero in `Q_S`: `x ∈ E_S ⊆ P_S`. Then
`p^N x ∈ p^N P ⊆ E`, so `x` is `p^N`-torsion in `E_S/E = E ⊗ W(S)/W(R)`, which has no `p`-torsion.
So `x ∈ E`. ∎

**A.3.** Let `u : Q → Q'` be a map of Witt torsion modules and assume that, over some v-cover, `Q'`
has a complete flag (always true, V.3). If `u_x = 0` for all residue fields, then `u = 0`. In
particular two lattices `E_1, E_2 ⊆ W(R)^n` as in 1.1 with `(E_1)_x = (E_2)_x` for all `x` are equal.

*Proof.* v-covers of perfect rings are injective, so by A.2 we may assume that `Q'` has a flag. The
map `Q → Q'/F_1` factors through `Q/pQ` and is a map to a projective `R`-module which is zero at all
`x`, so it is zero as `R` is reduced (test on generators of `Q`). So `u` lands in `F_1`; by A.1
`(F_1)_x ⊆ Q'_x`, and we go on. For lattices, apply it to `E_1/p^N → W^n/E_2`; more simply, to
`W^n/p^N ⊇ E_1/p^N → W^n/E_2`, tested on generators of `E_1`. ∎

(The last step does not need `E_1/p^N` to be a Witt torsion module: the argument uses only that `Q`
is generated by elements whose images vanish at all points. State it that way.)

### V. Products of valuation rings

**V.1.** Let `R` be a perfect ring. Let `I` be the set of pairs `(𝔭, V)` with `𝔭` a prime of `R` and
`V` a valuation subring of `k(𝔭)` containing the image of `R`. Then `R → R' := ∏_I V` is a v-cover,
and `R'` and all `V` are perfect.

*Proof.* `V` is integrally closed in the perfect field `k(𝔭)`, so it is perfect. Given `φ : R → V₁`
with `V₁` a valuation ring and `𝔭 = ker φ`, `k(𝔭) ⊆ Frac V₁`, and `V := V₁ ∩ k(𝔭)` is a valuation
subring containing the image of `R`. So `φ` factors as `R → R' → V → V₁`, and no extension of `V₁` is
needed. The index set lies in the universe of `R`. ∎

**V.2 (saturation).** Let `V` be a perfect valuation ring, `K = Frac V`, `Q` a Witt torsion module
over `V`. `F_i := Q ∩ F_{i,K}` is a bijection from filtrations with projective gradeds of `Q_K` to
those of `Q`, preserving ranks and inclusions between filtrations.

*Proof.* `Q ⊆ Q_K` by A.2. Let `G_K = Q_K/F_{1,K}`, a `K`-vector space of dimension `r`. The image `G`
of `Q` in `G_K` is a finitely generated torsion-free `V`-module, so it is free (Mathlib: torsion-free
over a Bezout domain is flat; finite flat over a local ring is free), and it spans `G_K`, so its rank
is `r`. By A.1 its kernel `F_1` is a Witt torsion module and `(F_1)_K = F_{1,K}`. Iterate. ∎

**V.3.** Let `R' = ∏_I V_i` be a product of perfect valuation rings with `K_i = Frac V_i`, and let `Q`
be a Witt torsion module over `R'`. If each `Q_{K_i}` has a filtration with gradeds of dimensions
`r_0, …, r_{s-1}` independent of `i`, then `Q` has one with free gradeds of these ranks.

*Proof.* `W(R') = ∏ W(V_i)` (library). `Q = ∏ Q_{V_i}`: true for finite projective modules, and for
`P/E` because products are exact. Take the product of the filtrations of V.2; the gradeds are
`∏_i V_i^{r_j} = R'^{r_j}`. ∎

So for `R` perfect and `Q` of pointwise length `d`, a complete flag exists on the v-cover of V.1. If
`Q` has pointwise type `≤ λ`, a `λ`-Demazure filtration (gradeds of rank `n_λ(i)`) exists there, since
it exists over each `K_i` (T.1 below). Base change of a filtration to any point `y` of `Spec ∏ V_i`,
also a point of an ultraproduct, is again a filtration with the same ranks.

**V.4 (closedness, BS 7.9).** For a Witt torsion module `Q` over `R`, the set
`T = {x ∈ Spec R : type(Q_x) ≤ µ}` is closed.

*Proof.* Let `S = ∏_{x∈T} k(x)`. By V.3 (fields are valuation rings) `Q_S` has a `µ`-Demazure
filtration, so `Q_y` has one for each `y ∈ Spec S`, hence type `≤ µ` by T.1. So the image of
`Spec S → Spec R` is contained in `T`; it contains `T`; so it is `T`. It is stable under
specialization: if `x ∈ T` specializes to `y`, choose a valuation subring `V` of `k(x)` dominating the
local ring of `R/𝔭_x` at `y`. By V.2 `Q_V` has a `µ`-Demazure filtration, so the closed point of `V` has
type `≤ µ`; types do not change under extension of perfect fields. Now use
`isClosed_range_of_stableUnderSpecialization`. ∎

**T.1 (types, BS 7.5, 7.13).** Over a perfect field: `Q` has a `λ`-Demazure filtration iff
`type(Q) ≤ λ`; if `type(Q) = λ`, the only one is `p^iQ`. Let `λ⁻` be `λ` with each positive part
decreased by one. Kernels `F` of quotients `Q → k^{n_λ(0)}` with `type(F) ≤ λ⁻` correspond to subspaces
`F̄ ⊆ Q/p` of codimension `n_λ(0)` with `dim(F̄ ∩ F^m) ≥ a_m` for all `m`, where
`F^m = ker(p^m : Q/p → p^mQ/p^{m+1}Q)`, an increasing chain compatible with extension of the field.

*Proof.* As in the paper: `0 → p^mF → p^mQ → coker(F̄ → p^mQ/p^{m+1}Q) → 0` and BS 7.5(iv) give the
inequalities, with the paper's `a_m`. Its two estimates `a_m ≤ dim F^m`, `a_m ≤ dim F̄` make the locus
nonempty: in a basis adapted to the chain, the span of the first `dim F̄` vectors meets each `F^m` in
dimension `min(dim F̄, dim F^m)`. ∎

### B. The pointwise canonical isomorphism, with signs

Let `Q` be a `W(k)`-module of finite length `d`. Put `gr Q = ⊕_m p^mQ/p^{m+1}Q`, a `d`-dimensional
`k`-vector space. For `0 ≠ x ∈ Q`, let `m(x)` be the largest `m` with `x ∈ p^mQ`, and let
`σ(x) ∈ gr Q` be its class in degree `m(x)`, the *symbol*. If `ℓ ⊆ Q` is a line (a submodule of length
one), `σ` is linear and injective on `ℓ`.

**B.0.** The kernel of `gr Q → gr(Q/ℓ)` is `σ(ℓ)`.

*Proof.* Let `m = m(ℓ)`. In degree `i` the map is `p^iQ/p^{i+1}Q → p^iQ/(p^{i+1}Q + p^iQ ∩ ℓ)`, by the
modular law. For `i < m`, `ℓ ⊆ p^{i+1}Q`; for `i > m`, `p^iQ ∩ ℓ = 0`; for `i = m` the kernel is `σ(ℓ)`. ∎

For a complete flag `F = (Q = F_0 ⊃ … ⊃ F_d = 0)` with `G_i = F_i/F_{i+1}`, put
`D(F) = G_{d−1} ⊗ G_{d−2} ⊗ … ⊗ G_0` (bottom line first). Define `ι_F : D(F) ≅ ⋀^d(gr Q)` by recursion:
with `ℓ = F_{d−1}`,

`ι_F(x ⊗ t) = σ(x) ∧ (any lift to ⋀^{d−1}(gr Q) of ι_{F/ℓ}(t) ∈ ⋀^{d−1}(gr(Q/ℓ)))`.

By B.0 this is well defined and an isomorphism. The target does not depend on `F`. **The exterior
algebra carries the Koszul sign**: written with `⊗_m det(p^mQ/p^{m+1}Q)` as target, `ι_F` is the
reordering of lines multiplied by the sign of the permutation that sorts the levels. This is the
correction of the first version, where the lines were reordered without sign and B.1 failed for
`p` odd (`Q = W_2(k) ⊕ k`).

**B.1.** Let `P ⊆ Q` have length 2 with `pP = 0`, and fix a flag `c` of `Q/P`. For a line `ℓ ⊂ P` let
`F_ℓ = (c, P, ℓ, 0)`, and let `θ_ℓ : ⋀²P ⊗ D(c) ≅ ℓ ⊗ P/ℓ ⊗ D(c) = D(F_ℓ)` be the inverse of
`x ⊗ [y] ↦ x ∧ y`. Then `ι_{F_ℓ} ∘ θ_ℓ` does not depend on `ℓ`.

*Proof.* Let `Σ = ker(gr Q → gr(Q/P))`, of dimension 2 by B.0 applied twice. It suffices to show that
the map `⋀²P → ⋀²Σ`, `x ∧ y ↦ σ_Q(x) ∧ σ_{Q/ℓ}([y])` (second factor lifted to `gr Q`), does not
depend on `ℓ`.
* *One level.* All nonzero elements of `P` have the same `m`. Then `P ∩ p^{m+1}Q = 0`, `σ` is linear on
  `P`, and `σ_{Q/ℓ}([y]) ≡ σ(y)`: if `y ∈ p^{m+1}Q + ℓ`, then `y − x' ∈ P ∩ p^{m+1}Q = 0`. The map is
  `⋀²σ`.
* *Two levels `m₁ < m₂`.* `M = P ∩ p^{m₂}Q` is a line `⟨e⟩`; choose `f ∈ P ∖ M`. Set
  `δ(e ∧ f) = σ(e) ∧ σ(f)`; this does not depend on the choices, since `σ(f + ce) = σ(f)`. If `ℓ = M`,
  the level of `[f]` in `Q/M` is `m₁` (if `f ∈ p^{m₁+1}Q + M`, then, as `M ⊆ p^{m₁+1}Q`, `f ∈ p^{m₁+1}Q`,
  a contradiction) and the map is `δ`. If `ℓ = ⟨x⟩`, `x = f + ce`, the level of `[e]` in `Q/ℓ` is `m₂`:
  if `e = q + x'` with `q ∈ p^{m₂+1}Q`, `x' ∈ ℓ`, then `e − x' ∈ P ∩ p^{m₂+1}Q = 0`, so `e ∈ ℓ`, a
  contradiction. So the value at `x ∧ e` is `σ(x) ∧ σ(e) = σ(f) ∧ σ(e) = δ(f ∧ e) = δ(x ∧ e)`. ∎

`paper/chk/zass.py` checks this for all pairs of flags that differ in one step, for `p = 3` and the types
`(2,1)`, `(1,1)`, `(2,1,1)`, `(2,2)`, `(3,1)`, `(1,1,1)`: 1428 swaps, no failure.

**B.2 (vector bundle gradeds).** Let `Fil` be a filtration of `Q` with gradeds `gr^i` killed by `p`, and
let `F` be a flag refining it. The multiplication maps `c_F : D(F) ≅ ⋀^{top}gr^{r−1} ⊗ … ⊗ ⋀^{top}gr^0`
satisfy: `ι_F ∘ c_F^{−1}` does not depend on `F`. Call it `κ_Fil`.

*Proof.* Induction on `d`. Let `B` be the last nonzero step of `Fil`, and `ℓ, ℓ' ⊆ B` the bottom lines
of `F, F'`. If `ℓ = ℓ'`, use induction for `Q/ℓ` with the image filtration, and
`⋀^{top}B = ℓ ⊗ ⋀^{top}(B/ℓ)`. If not, let `P = ℓ + ℓ' ⊆ B` and let `c` be a flag of `Q/P` refining `Fil`.
By the first case, `F` may be replaced by `(c,P,ℓ,0)` and `F'` by `(c,P,ℓ',0)`. For these, B.1 compares
the `ι`, and `x ∧ y ∧ …` in `⋀^{top}B` compares the `c_F` in the same way. ∎

All of this commutes with extension of perfect fields `k ⊆ k'`.

### D. The determinant line over a perfect ring

Let `Q` be a Witt torsion module over `R` of pointwise length `d`. For a flag `F` over `R`,
`D(F) = G_{d−1} ⊗ … ⊗ G_0` is an invertible `R`-module, and `D(F)_x = D(F_x)`. For flags `F, F'` over `R`,
an isomorphism `α : D(F) ≅ D(F')` is **canonical** if `α_x = ι_{F'_x}^{−1} ι_{F_x}` for all `x`.
Canonical isomorphisms are unique (`R` is reduced), compose, and base change.

**D.1.** A canonical isomorphism `α_{F,F'}` exists for all `R`, `Q`, `F`, `F'`.

*Proof.* *Case 1: `R = ∏_I V_i`, a product of perfect valuation rings.* Induction on `d`. Let
`ℓ = ∏ ℓ_i`, `ℓ' = ∏ ℓ'_i` be the bottom lines. Decompose `I = I_= ⊔ I_≠` by whether `ℓ_i = ℓ'_i`; then
`R` is the product of the two partial products, and we treat them separately.
* On `I_=`: `ℓ = ℓ'`. Apply induction to the flags `F/ℓ`, `F'/ℓ` of `Q/ℓ` and set
  `α = id_ℓ ⊗ α_{F/ℓ,F'/ℓ}`. It is canonical by the recursive definition of `ι`.
* On `I_≠`: let `K_i = Frac V_i`. In `Q_{K_i}` the lines `ℓ_{i,K_i} ≠ ℓ'_{i,K_i}` (they are saturated)
  span `P_{K_i}` of length 2, killed by `p`. Choose a flag `c_i` of `Q_{K_i}/P_{K_i}`. By V.2 and V.3 the
  flags `(c_i, P, ℓ)` and `(c_i, P, ℓ')` saturate, and their products are flags `(c,P,ℓ,0)`, `(c,P,ℓ',0)`
  over `R`. By the case of equal bottom lines, `F` and `F'` may be replaced by them. Now `pP = 0`, as
  `P ⊆ ∏ P_{K_i}`. So `P` is an extension of invertible `R`-modules, projective of rank 2, and
  `ℓ ⊗ P/ℓ ≅ ⋀²P ≅ ℓ' ⊗ P/ℓ'` gives `α`. It is canonical by B.1. At points where `ℓ_y = ℓ'_y` this is
  also correct: both sides of B.1 then use the same line.

*Case 2: general `R`.* Take the v-cover `R → R'` of V.1 and `α'` over `R'`. Its two pullbacks to
`R' ⊗_R R'` are canonical, hence equal. By degree-0 descent for the flat module
`Hom(D(F), D(F'))` (branch), `α'` and its inverse descend; the result is canonical because
`Spec R' → Spec R` is surjective and extension of residue fields is faithful. ∎

**D.2 (definition and universal property).** There is an invertible `R`-module `det(Q)` with
isomorphisms `c_F : R' ⊗_R det(Q) ≅ D(F)` for each perfect `R`-algebra `R'` and each flag `F` of
`Q_{R'}`, compatible with base change `R' → R''`, with `α_{F,F'} ∘ c_F = c_{F'}`. It is unique up to
unique isomorphism. So `det(Q) ⊗_R R₁ ≅ det(Q_{R₁})` canonically and functorially, and `det` is a
functor on isomorphisms.

*Proof.* Let `R'` be the cover of V.1 and `F` a flag of `Q_{R'}` (V.3). Over `R' ⊗_R R'`,
`α : pr_1^*D(F) ≅ pr_2^*D(F)` satisfies the cocycle condition by uniqueness. Descend by effective
descent for invertible modules along v-covers of perfect rings (branch). For another `R''` and `F''`,
define `c_{F''}` over `R' ⊗_R R''` by `α`, and descend it to `R''` by uniqueness again. ∎

**D.3 (BS 8.8, 6.11).** For a filtration `Fil` of `Q` with projective gradeds of constant rank there is
a canonical isomorphism `det(Q) ≅ ⋀^{top}gr^{r−1} ⊗ … ⊗ ⋀^{top}gr^0`, compatible with base change.

*Proof.* On a Zariski cover of `R` the gradeds are free and `Fil` is refined by a flag `F`; take
`c_F` of B.2. Two choices give isomorphisms that agree at all points by B.2; so they agree and
descend. ∎

If `Q = Q₀ ⊗_{W(k)} W(R)` then `det(Q) = det(Q₀) ⊗_k R` is trivial, which is BS 6.11 on affine perfect
`k`-schemes.

No scheme `Fl(Q)`, no closed loci `Z_j`, no words of swaps and no bound on their number occur.

### E. Natural functions on Demazure filtrations are constant (replaces BS 7.13–7.14 and 6.1)

For `Q` over `k`, let `Dem_λ(Q)` be the functor on perfect `k`-algebras `R ↦ {λ-Demazure filtrations of
Q_R}`. A *natural function* is a natural transformation `s : Dem_λ(Q) → (R ↦ R)`.

**E.1 (pencils).** Let `V` be a finite-dimensional `K`-vector space with a chain of subspaces `F^•`, and
let `X` be the set of `n`-dimensional `F ⊆ V` with `dim(F ∩ F^m) ≥ a_m` for all `m`. Let `F ≠ F'` in `X`.
Let `F^*` be the smallest member of the chain (or `V`) with `F' ∩ F^* ⊄ F`, `v ∈ (F' ∩ F^*) ∖ F`, `H` a
hyperplane of `F` containing `F ∩ F'`, and `u ∈ F ∖ H`. Then `H + ⟨u + tv⟩ ∈ X` for all `t ∈ K`,
`F'' := H + ⟨v⟩ ∈ X`, and `dim(F'' ∩ F') > dim(F ∩ F')`.

*Proof.* Let `F_t` be a member of the pencil and `F^m` a member of the chain.
* If `F^m ⊇ F^*`, then `v ∈ F^m`. If `F ∩ F^m ⊆ H`, then `F_t ∩ F^m ⊇ F ∩ F^m`. If not, some
  `cu + h ∈ F^m` with `c ≠ 0`, `h ∈ H`, so `c(u + tv) + h ∈ F_t ∩ F^m`, and
  `dim(F_t ∩ F^m) ≥ dim(H ∩ F^m) + 1 ≥ dim(F ∩ F^m)`. For `F''` use `v` in place of this vector.
* If `F^m ⊊ F^*`, then `F' ∩ F^m ⊆ F ∩ F' ⊆ H ⊆ F_t`, so `dim(F_t ∩ F^m) ≥ dim(F' ∩ F^m) ≥ a_m`.

`F'' ∩ F'` contains `F ∩ F'` and `v ∉ F`. ∎ (`paper/chk/pencil.py` checks this exhaustively in small
cases.)

So `F` and `F'` are joined by at most `n` pencils inside `X`. The hypotheses on `F, F', H, v, u` are
preserved by extension of the field, so the statement also applies to `t` in any extension of `K`.

**E.2.** Let `type(Q) ≤ λ`. Each natural function on `Dem_λ(Q)` is constant, with value in `k`.

*Proof.* Induction on `λ_1`, for all perfect `k` and all `Q`. For `λ_1 = 0`, `Q = 0`. Let
`X(R)` be the set of kernels `F ⊆ Q_R` of quotients onto projective `R`-modules of rank `n_λ(0)`, with `F`
of pointwise type `≤ λ⁻`. A filtration is a pair `(F, z)`, `F ∈ X(R)`, `z ∈ Dem_{λ⁻}(F)(R)`.
1. *`s` descends to `X`.* Let `F ∈ X(R)`. For a perfect `R`-algebra `T` and `z₁, z₂ ∈ Dem_{λ⁻}(F_T)`,
   `s(F_T, z₁) = s(F_T, z₂)`: this holds at each residue field `K` of `T` by induction for `F_K`, and `T`
   is reduced. By V.3 some `z` exists over a v-cover `R'` of `R`. Its value in `R'` has equal images
   in `R' ⊗_R R'`, so it comes from a unique `s̄(F) ∈ R`. `s̄` is a natural function on `X`.
2. *`s̄` is constant on `X(k)`.* By E.1 it suffices to compare the ends of a pencil. Let
   `R₀ = k[t^{1/p^∞}]`, `R_∞ = k[t^{−1/p^∞}]`, `R₀₁ = k[t^{±1/p^∞}]`. The preimages in `Q_{R₀}`,
   `Q_{R_∞}` of `H + ⟨u + tv⟩` and `H + ⟨t^{−1}u + v⟩` lie in `X(R₀)`, `X(R_∞)`: the quotients are free,
   and the type is checked at points by T.1 and E.1. They agree over `R₀₁`. So `s̄` gives elements of
   `R₀` and `R_∞` with the same image in `R₀₁`, that is an element of `R₀ ∩ R_∞ = k`. Evaluate at `t = 0`
   and at `t^{−1} = 0`: `s̄(H + ⟨u⟩) = s̄(H + ⟨v⟩)`.
3. So `s` has one value `c` on `Dem_λ(Q)(k)`, which is not empty (T.1). For `z` over `R` and a residue
   field `K` of `R`, `s(z_K) = c`: apply 1–2 over `K` and compare with the base change of a `k`-point.
   So `s(z) = c`. ∎

**E.3 (descent of sections).** Let `E ∈ Gr_{≤λ}(R)`, `Q = W(R)^n/E`, `m ≥ 0`. Let `s` assign to each
perfect `R`-algebra `T` and each `z ∈ Dem_λ(Q)(T)` an element of `T ⊗ det(Q)^m`, naturally. Then `s` is
given by a unique element of `det(Q)^m`.

*Proof.* As step 1 of E.2: pointwise independence of `z` is E.2; then descend along a v-cover on
which a `z` exists. ∎

### F. Descent of lattices (BS 4.1 for `W`, in the case needed)

**F.1.** Let `R → R'` be a v-cover of perfect rings, `R'' = R' ⊗_R R'`, and `E' ⊆ W(R')^n` finite
projective with `p^N W(R')^n ⊆ E'` and `pr_1^*E' = pr_2^*E'` in `W(R'')^n`. Then
`E := E' ∩ W(R)^n` is finite projective over `W(R)`, contains `p^N W(R)^n`, and `E_{R'} = E'`.

*Proof.* Let `C⁰ = E'`, `C¹`, `C²` be the base changes to `W(R')`, `W(R'')`, `W(R' ⊗_R R' ⊗_R R')`, inside
the powers of these rings, with the alternating differentials. All are `p`-torsion free and
`p`-complete.
1. `E = ker(C⁰ → C¹)`: `W(R)` is the equalizer of `W(R') ⇉ W(R'')`, coordinatewise from length one.
2. `C^•/p` is the Čech complex of the descent datum on the `R'`-module `E'/p`. By effective descent
   at length one (branch), `E'/p = R' ⊗_R M` with `M` finite projective, so `C^•/p` is the Amitsur
   complex of `R → R'` with coefficients in `M`. Its `H¹` is zero by unit C5 of `coho/`.
   *Substitute for C5:* a 1-cocycle `ε ∈ M ⊗ R''` gives the descent datum `(1, ε; 0, 1)` on
   `(M ⊕ R) ⊗ R'`. It descends to an extension of `R` by `M`; the extension splits, and a splitting is
   a `δ` with `ε = dδ`.
3. `H¹(C^•) = 0`: a cocycle `ε` is `dδ₀ + pε₁`, `ε₁` is a cocycle since `C²` is torsion free; iterate,
   and `δ = Σ p^iδ_i` converges in `C⁰`.
4. Hence `0 → E —p→ E → M → 0` is exact: if `c ∈ C⁰` lifts `m ∈ M`, then `dc = pc₁` with `c₁ = db`, and
   `c − pb ∈ E`. If `c = pc₀ ∈ E`, then `c₀ ∈ E`. So `E/p = M`, `E` is torsion free, and complete as a
   closed subgroup with the induced topology.
5. Lift `M` to a finite projective `W(R)`-module `P` (`exists_finite_projective_lift`) and `P → M` to
   `P → E`. It is an isomorphism modulo `p` between complete torsion-free modules, so an isomorphism.
6. `E ⊗ W(R') → E'` is a map of finite projective modules over a `p`-complete ring which is modulo
   `p` the isomorphism `M ⊗ R' ≅ E'/p`; so it is an isomorphism. ∎

Types are pointwise and invariant under extension, so `Gr_{≤λ}` is a sheaf for v-covers of rings:
separation is A.3 or step 1. The truncated levels `W_m` and the identity `W_m(R') ⊗ W_m(R') = W_m(R'')`
are not used.

### G. The resolution as a projective scheme with an ample class

A *model* of a functor `F : PerfRing p ⥤ Type` is a projective `𝔽_p`-scheme `X` with a natural
bijection `e : F(R) ≅ X(R)`. If `(X, e)` is a model, so is `(X, Fr_X^{−j} ∘ e)`: the absolute Frobenius acts
bijectively on `X(R)` for perfect `R`. Call this a *twist*. If a vector bundle `𝓥` on `X` represents a
system `M` on `F` for `e` (`M_ξ ≅ e(ξ)^*𝓥` naturally), then `(Fr^j)^*𝓥` represents it for the twist.

**G.1 (systems are bundles).** Let `(X, e)` be a model of `F` and `M` a system on `F` with finite
projective values. After a twist, `M` is represented by a vector bundle on `X`. Isomorphisms and
sections of systems are isomorphisms and sections on `X^perf`.

*Proof.* For an affine open `U` of `X^perf`, `Γ(U)` is perfect, and `Spec Γ(U) → X` is a point of `F`. Its
module `M_U` is finite projective, and the maps for `V ⊆ U` satisfy base change. So the `M_U` are the
sections of a vector bundle on `X^perf` (`Modules/Gluing.lean`, or Zariski descent on a finite affine
cover). It represents `M` at any `Spec R → X^perf`, by locality on `Spec R`. A vector bundle on `X^perf`
is the pullback of one on `X` along a projection `X^perf → X` to a stage (branch), which is the
structure map of a twist. ∎

**G.2 (one step).** Let `(X, e)` be a model of `F`, `a` an ample class on `X`, `M` a system on `F` of
finite projective modules of rank `n`, and `r ≤ n`. The functor `F'` of pairs (`ξ ∈ F(R)`, a quotient
`q : M_ξ → N` onto a projective module of rank `r`, that is, its kernel) has a model `X'`, with a
morphism `π : X' → X` inducing `F' → F`, on which `N` is represented by a vector bundle `𝓝` and
`π^*a^j · det 𝓝` is ample for some `j ≥ 1`. (`a` here is the pullback of the given class to a twist, a
`p`-power of it, which is ample.)

*Proof.* After a twist `M` is a bundle `𝓥` on `X` (G.1). Let `A` have class `a`. For some `s ≥ 1` there is
a surjection `u : O^h → 𝓥 ⊗ A^s` (library). Let `G = G(r, 𝔽_p^h)`, with universal quotient
`O^h → 𝓤`. Let `X' ⊆ X × G` be the reduced closed subscheme on the set of points where
`ker(u) → O^h → 𝓤` is zero; this is closed, as `ker(u)` is a bundle. Let `R` be perfect. A point of
`(X × G)(R)` is a pair `(x, O^h → N')`. It factors through `X'` iff `ker(u_x) → N'` is zero at all
residue fields, iff it is zero, iff `O^h → N'` factors through `x^*(𝓥 ⊗ A^s)`. So `X'(R)` is the set of
pairs `(x, x^*𝓥 → N)` with `N = N' ⊗ A_x^{−s}`, that is `F'(R)`. Put `𝓝 = 𝓤 ⊗ A^{−s}`; then
`det 𝓝 = det 𝓤 ⊗ A^{−rs}`. `det 𝓤` is ample on `G` (G.3), so its pullback to `X × G` is relatively ample
over `X`, and `det 𝓤 ⊗ A^i` is ample for `i` large
(`IsRelativelyAmple.eventually_isAmple_mul_pullback_pow`). Restrict to `X'` and put `j = i − rs ≥ 1`.
`X'` is proper with an ample class, so projective (`IsProjectiveOver.of_isAmple`). ∎

**G.3.** On `G(r, k^h)` the class of `det 𝓤` is ample, and the wedges `e_{i_1} ∧ … ∧ e_{i_r}` of the
coordinate sections generate it.

*Proof.* The Plücker morphism is a closed immersion into `G(1, ⋀^r k^h) ≅ Proj Sym` (branch) which on
points sends `R^h → N` to `⋀^r R^h → ⋀^r N`. So the universal rank-one quotient pulls back to `det 𝓤`; on
`Proj Sym` it is `O(1)`. ∎

**G.4 (the resolution, BS 8.4–8.6, 8.9).** Let `r_i = n_λ(i)`, `0 ≤ i < l := λ_1`. Let `T_i(R)` be the set of
chains `W(R)^n = E_0 ⊇ E_1 ⊇ … ⊇ E_i` with `Q_j := E_j/E_{j+1}` finite projective of rank `r_j` over `R`.
Then `T_{i+1}` is obtained from `T_i` by G.2 for the system `E_i/pE_i`, of rank `n`, since `E_{i+1}` is the
kernel of `E_i → Q_i`, finite projective by A.1. Starting from `T_0 = Spec 𝔽_p`, `Gr̃_λ := T_l` has a model
`X̃`, with bundles `𝓠_0, …, 𝓠_{l−1}`, and an ample class `a = ∏ det(𝓠_i)^{a_i}` with all `a_i ≥ 1`. The map
`ψ : Gr̃_λ → Gr_{≤λ}`, `E_• ↦ E_l`, is well defined by T.1. Its fibre over `E` is `Dem_λ(W^n/E)`. By D.3,
`ψ^*det(W^n/E) ≅ ⊗_i det Q_i =: L̃`.

*Plücker sections.* Multiplication by `p^i` maps `W^n` into `E_i`, hence gives `O^n → 𝓠_i`; after a twist
these maps, finitely many, are defined on `X̃`. Let `s_{i,I}` be their `r_i × r_i` minors, sections of
`det 𝓠_i`. For `z ∈ Gr̃_λ(K)`, all maps `K^n → Q_{i,z}` are onto iff `E_{i} = p^iW^n + E_{i+1}` for all `i`,
iff the filtration of `W^n/E` is the `p`-adic one, iff `type(W^n/E) = λ` (T.1).

### P. Positivity

Schemes in P.1–P.4 are projective over a field `k` of characteristic `p`. `L|_Z` denotes restriction;
for a closed subset, the reduced structure is used.

**P.1 (sections on the perfection).** Let `X` be quasi-compact quasi-separated over `𝔽_p`, `L` a line
bundle. For `s ∈ Γ(X^perf, L^m)` there are `e` and `s' ∈ Γ(X, L^{mp^e})` restricting to `s^{p^e}`. If `X` is
reduced, `Γ(X, L) → Γ(X^perf, L)` is injective.

*Proof.* `s` comes from a section `s'` of `(Fr^e)^*L^m = L^{mp^e}` at a stage (branch,
`exists_pullbackFreeHom_eq_of_finiteLocallyFree`), and the bottom projection is `Fr^e` composed with
that stage. ∎

**P.2 (uniform vanishing).** Let `Y` be projective over a Noetherian ring, `A` ample, `B` globally
generated, `F` coherent. There is `k₁` with `H^i(Y, F ⊗ A^k ⊗ B^c) = 0` for all `i ≥ 1`, `k ≥ k₁`, `c ≥ 0`.
Hence the same for `B` semiample.

*Proof.* Descending induction on `i₀`: for all coherent `F` there is `k₁(F, i₀)` that works for all
`i ≥ i₀`. For `i₀` at least the number of members of an affine cover this is clear (library). Assume it
for `i₀ + 1`. As `B` is generated by finitely many sections, there is a surjection
`(F ⊗ B^{−1})^M → F`; let `G` be its kernel, which is coherent. For `k ≥ k₁(G, i₀+1)` and `c ≥ 0`,
`H^{i₀}(F A^k B^{c−1})^M → H^{i₀}(F A^k B^c) → H^{i₀+1}(G A^k B^c) = 0` is exact. So vanishing at `c − 1` implies
vanishing at `c`. At `c = 0` it is Serre vanishing, for `k ≥ k₂(F)`. Induct on `c`. If `B^r` is globally
generated, apply this to `B^r` and to `F ⊗ B^b`, `0 ≤ b < r`. ∎

(This replaces bigraded Serre vanishing on `ℙ^M × ℙ^{M'}`; no Künneth or Leray is needed.)

**P.3 (Keel step).** Let `A` be ample on `Y`, `D` effective Cartier, `N ≥ 1`, `L^N ≅ A ⊗ O(D)`, and `L|_{D_red}`
semiample. For every `m ≥ 1` and every section `s` of `L^m` on `D_red` there are `e` and a section of
`L^{mp^e}` on `Y` restricting to `s^{p^e}`. In particular `L` is semiample.

*Proof.*
1. *Thickening.* Let `I = O(−D)`, `J = √I`, `J^c ⊆ I`. Then `V(I^k) ⊆ V(J^{ck})`, and for `p^e ≥ ck` the `e`-th
   Frobenius of `Y` maps `V(J^{ck})` to `V(J) = D_red` (branch). Pulling back `s` gives a section of `L^{mp^e}` on
   `V(I^k)` restricting to `s^{p^e}` on `D_red`. In particular `L|_D` is semiample.
2. *Chain vanishing.* For `k ≥ 1`, `c ≥ N`, `0 → A^{k+1}L^{c−N} → A^kL^c → A^kL^c|_D → 0` is exact. By P.2 on
   `D`, there is `k₁` with `H¹(D, A^kL^c) = 0` for `k ≥ k₁`, `c ≥ 0`. So `H¹(A^{k+1}L^{c−N}) → H¹(A^kL^c)` is onto.
   Iterate `⌊c/N⌋` times: one reaches `A^{k'}L^{c'}`, `c' < N`, `k' = k + ⌊c/N⌋`. By Serre vanishing for the
   sheaves `L^{c'}`, `0 ≤ c' < N`, there is `k₂` with `H¹(A^kL^c) = 0` if `k ≥ k₁` and `k + ⌊c/N⌋ ≥ k₂`.
3. *Lifting.* The obstruction to lifting a section of `L^{m'}` from `V(I^{k₁})` to `Y` lies in
   `H¹(L^{m'} ⊗ I^{k₁}) = H¹(A^{k₁}L^{m'−k₁N})`, zero for `m' ≥ N(k₁ + k₂)`. Use 1 with `k = k₁`, `m' = mp^e` and
   `e` large; this is where `m ≥ 1` is needed.
4. *Semiample.* Off `D`: `b ⊗ 1_D^j ∈ Γ(L^{Nj})` with `b ∈ Γ(A^j)`. On `D`: lifts of generating sections of a
   positive power. Pass to a common multiple; `Y` is quasi-compact. ∎

For `m = 0` the statement is false: on `ℙ¹` with `D` two points, `L = O(3)`, `A = O(1)`, `N = 1`, the
section `(0,1)` of `O_D` has no power that lifts.

**P.4 (Keel-lite).** Let `X` be projective over `k` (any field of characteristic `p`), `A` ample, `N ≥ 1`,
`V ⊆ Γ(X, L^N ⊗ A^{−1})` a finite-dimensional subspace with common zero set `B`. For `m ≥ 1` let
`𝓡_m ⊆ Γ(B_red, L^m)` be subsets, closed under `t ↦ t^p` (`𝓡_m → 𝓡_{mp}`), such that each point of `B` has some
`m ≥ 1` and `t ∈ 𝓡_m` not vanishing there. Then
* (Ext) for every reduced closed `Y ⊆ X`, `m ≥ 1` and `t ∈ 𝓡_m`, some `t^{p^e}|_{(Y∩B)_red}` extends to a
  section of `L^{mp^e}` on `Y`;
* `L` is semiample.

*Homogeneous avoidance.* Let `η_1, …, η_r` be points at each of which some `v ∈ V` does not vanish. There
are `j ≥ 1` and `f` in the image of `Sym^j V → Γ((L^N A^{−1})^j)` with `f(η_i) ≠ 0` for all `i`.
*Proof* (Stacks 00DS). In `S = Sym V` let `𝔭_i` be the homogeneous prime of forms vanishing at `η_i`; none
contains `V`. Discard repetitions and order them so that `𝔭_r` is minimal. By induction choose `f` of
positive degree outside `𝔭_1, …, 𝔭_{r−1}`. If `f ∈ 𝔭_r`, choose homogeneous `g_i ∈ 𝔭_i ∖ 𝔭_r` and
`v ∈ V ∖ 𝔭_r`, and `g = v ∏ g_i`; then `f^{deg g} + g^{deg f}` works. ∎

*Proof of P.4.* (Ext) for `Y` implies that `L|_Y` is semiample: at `x ∈ Y ∖ B` take `v ∈ V` and `b ∈ Γ(A^j)`,
`j ≥ 1`, not vanishing at `x`; `v^j ⊗ b ∈ Γ(L^{Nj})`. At `x ∈ Y ∩ B` use (Ext). Now (Ext) by noetherian
induction on `Y`. Let `Y = Y' ∪ Y_B`, `Y_B` the union of the components contained in `B`. If `Y' = ∅`, take
`t`. Otherwise:
1. Avoidance at the generic points of `Y'` gives `f ∈ Γ(L^{Nj} ⊗ A^{−j})`. On the reduced `Y'`, `f` is a
   regular section; `D = V(f|_{Y'})` is effective Cartier, `L^{Nj}|_{Y'} ≅ A^j ⊗ O(D)`, and `Y' ∩ B ⊆ D_red`, a
   proper closed subset of `Y`. By induction (Ext) holds on `D_red`: some `t^{p^e}` extends to `s_D` there,
   and `L|_{D_red}` is semiample. By P.3 for `(A^j, Nj)`, some `s_D^{p^f}` extends to `Y'`.
2. On `Y_B` take `t^{p^{e+f}}`. The two sections agree on `(Y' ∩ Y_B)_red`; after a further `p`-power they
   agree on the scheme-theoretic intersection, whose nilradical is nilpotent. `Y` is reduced, so
   `O_Y → O_{Y'} × O_{Y_B}` identifies `O_Y` with the pairs that agree on `Y' ∩ Y_B`, and they glue. ∎

**P.5 (patching).** Let `𝓜` be a finite set of types closed downwards, `∂_𝓜(R)` the lattices with
pointwise type in `𝓜`. Let `µ ∉ 𝓜` have all `ν < µ` in `𝓜`, `𝓜' = 𝓜 ∪ {µ}`. A section of the line system
`L^m` on `∂_{𝓜'}` is the same as a pair of sections on `∂_𝓜` and on `Gr_{≤µ}` that agree on `∂_{<µ}`.

*Proof.* Let `E ∈ ∂_{𝓜'}(R)`. On the cover `∏_I V_i` of V.1 let `ν_i` be the type at the generic point of
`V_i`. For each `ν ∈ 𝓜'` let `I_ν = {i : ν_i = ν}`. Over `∏_{I_ν} V_i` there is a `ν`-Demazure filtration (V.3), so
`E` lies in `Gr_{≤ν}` there, hence in `∂_𝓜` or in `Gr_{≤µ}`. This defines a value over the finite product.
The two pullbacks to `R' ⊗_R R'` agree at all points, hence agree. Descend. ∎

**P.6 (boundary sections).** Assume Theorem 8.3♭ for all `µ < λ`, and let `𝓜 = {µ < λ}`, `∂ = ∂_𝓜`. Then for every
perfect field `K` and `x ∈ ∂(K)` there are `m ≥ 1` and `s ∈ Γ(∂, L^m)` with `s(x) ≠ 0`; for `x ≠ y` in `∂(K)`
there are `m ≥ 1` and `s, t ∈ Γ(∂, L^m)` with `s(x)t(y) ≠ s(y)t(x)`.

*Proof.* Add the `µ` one at a time in an order compatible with dominance; prove both statements for each
`∂_𝓜`. Let `𝓜' = 𝓜 ∪ {µ}`, and `X_µ` the model of `Gr_{≤µ}`; after a twist `L` is an ample bundle on `X_µ` (8.3♭ and
G.1). `Z = ∂_{<µ}` is a closed subset of `X_µ` by V.4 (check on affine opens of `X_µ^perf`). For `c ≥ c₀`,
`H¹(X_µ, I_Z ⊗ L^c) = 0`, and `I_Z ⊗ L^c` is globally generated.
* *Extension.* If `s ∈ Γ(∂_𝓜, L^m)`, `m ≥ 1`, then by P.1 some `s^{p^e}|_Z` is a section of `L^{mp^e}` on `Z_red`,
  `mp^e ≥ c₀`; it extends to `X_µ`. By P.5, `s^{p^e}` extends to `∂_{𝓜'}`.
* *New points.* For `x ∈ Gr_{≤µ}(K)` not in `Z`, some `s ∈ Γ(X_µ, I_Z ⊗ L^c)` has `s(x) ≠ 0`; extend it by zero
  to `∂_𝓜`.
* *Separation.* `x, y ∈ ∂_𝓜`: extend `s^{p^e}, t^{p^e}`. `x ∉ ∂_𝓜`, `y ∈ ∂_𝓜`: `s` of degree `c` as above and `g` of
  degree `b` with `g(y) ≠ 0`; use `s^b`, `g^c`. `x, y ∉ ∂_𝓜`: if `s(x) ≠ 0 = s(y)`, take `s'` with `s'(y) ≠ 0` and
  `s, s'`; if `s(x), s(y) ≠ 0`, take `su, su'` with `u, u'` from a very ample power of `L` separating
  `x` and `y`. ∎

(Points in `K` for all `K`: sections of a very ample bundle on `X/𝔽_p` separate `X(K)`, since `X → ℙ^M` is
injective on `K`-points.)

**P.7 (semiampleness and separation on the resolution).** Let `X̃`, `a = ∏ det(𝓠_i)^{a_i}`, `s_{i,I}` be as in G.4,
`L̃ = ⊗ det 𝓠_i`, `N > max a_i`. Let `V` be spanned by the products `∏_i s_{i,I_i}^{N−a_i} ∈ Γ(X̃, L̃^N ⊗ A^{−1})`. Its
common zero set is `B = {z : type(ψ(z)) < λ}`: at `z ∉ B` some product is nonzero, and at `z ∈ B` some `i` has all
`s_{i,I}(z) = 0`. Let `𝓡_m` be the set of `t ∈ Γ(B_red, L̃^m)` whose restriction to `B^perf` is `ψ^*` of a section of
`L^m` on `∂`. By P.1 and P.6 the hypotheses of P.4 hold. So `L̃` is semiample, and (Ext) holds for `X̃`.

*Claim.* There is `m ≥ 1` such that `L̃^m` is globally generated and for all `x, y ∈ X̃(K)`, `K` a perfect
field: `Φ_m(x) = Φ_m(y)` iff `ψ(x) = ψ(y)`, where `Φ_m : X̃ → ℙ(Γ(X̃, L̃^m))`.

*Proof.*
* (⇐), for all such `m`: a section `s` of `L̃^m` defines, for `E = ψ(x) = ψ(y)`, a natural map
  `Dem_λ(W^n/E) → det(W^n/E)^m`, constant by E.2.
* (⇒), for some `m` depending on `x, y`. If one point, say `x`, is not in `B`: take `v ∈ V`, `v(x) ≠ 0`. If
  `v(y) = 0`, take `v^j b` with `b ∈ Γ(A^j)`, `b(x) ≠ 0`, and a section of a power of `L̃` not vanishing at `y`. If
  `v(y) ≠ 0`, take `v^jb, v^jb'` with `b, b'` separating `x ≠ y`, `A^j` very ample. If both lie in `B`: take `s, t`
  from P.6 for `ψ(x) ≠ ψ(y)`; by (Ext) `ψ^*s^{p^e}`, `ψ^*t^{p^e}` extend to `X̃` for a common `e`, and still
  separate.
* *Uniform `m`.* For `m` with `L̃^m` globally generated let `T_m ⊆ X̃ × X̃` be the closed set where `Φ_m ∘ pr_1`
  and `Φ_m ∘ pr_2` agree. `T_{mr} ⊆ T_m`: if `Φ_m(x) ≠ Φ_m(y)`, choose `g ∈ Γ(L̃^m)` with `g(x) ≠ 0`. If `g(y) = 0`, `g^r` and a
  section nonzero at `y` separate; if not, normalize `g(x) = g(y) = 1`, choose `s` with `s(x) ≠ s(y)`, and use
  `g^r, sg^{r−1}`. So the `T_m` are directed downwards under divisibility, and by the noetherian property
  some `T_m` is contained in all others. By the previous points it is `{ψ(x) = ψ(y)}`. ∎

**P.8 (identification; Theorem 8.3♭).** Induction on `λ` in the dominance order; for minimal `λ`, `∂` is empty.
Fix `m` as in P.7 and a basis `s_0, …, s_M` of `Γ(X̃, L̃^m)` (finite-dimensional, library).
1. By E.3 each `s_i` is `ψ^*` of a section `s̄_i` of the line system `L^m` on `Gr_{≤λ}`. They generate `L^m` at each
   point, since `ψ` is onto on perfect fields. So `E ↦ (s̄_0(E) : … : s̄_M(E))` is a natural map
   `Φ̄ : Gr_{≤λ}(R) → ℙ^M(R)` with `Φ̄ ∘ ψ = Φ_m`, and `Φ̄^*O(1) ≅ L^m` as line systems.
2. Let `X ⊆ ℙ^M` be the reduced image of `Φ_m`, closed as `X̃` is proper. `Φ̄(E) ∈ X(R)`, because `R` is reduced and
   this holds at points.
3. *Injective.* If `Φ̄(E_1) = Φ̄(E_2)`, then at each residue field `(E_1)_x = (E_2)_x` by P.7, so `E_1 = E_2` by A.3.
4. *Surjective.* Let `x ∈ X(R)`. `X̃ → X` is proper and onto, so `X̃ ×_X Spec R → Spec R` is v-surjective
   (`of_universallyClosed`). Let `R'` be the perfection of the ring of a finite affine cover of it; `R → R'`
   is a v-cover and `x` lifts to `z ∈ X̃(R') = Gr̃_λ(R')`. The two pullbacks of `E' = ψ(z)` to `R' ⊗_R R'` have the same
   image under `Φ̄`, so they agree by 3. By F.1, `E' = E_{R'}` with `E ∈ Gr_{≤λ}(R)`. `Φ̄(E)` and `x` agree over `R'`,
   hence at all points of the reduced `Spec R`, hence are equal.
5. So `e = Φ̄ : Gr_{≤λ} ≅ X`. By G.1 the line system `L` is a line bundle `𝓛` on `X^perf`, with `𝓛^m ≅ O(1)|_{X^perf}`. The
   latter is ample, as `X^perf → X` is affine; so `𝓛` is ample. ∎

*Checks.* `λ = (1^r)`: `Gr̃ = Gr = G(r,n)` on perfect rings, `B = ∅`. `λ = (2,0)`, `n = 2`: `X̃` is the Hirzebruch
surface `F₂` up to Frobenius twists, `B` the `(−2)`-curve, `L̃|_B` trivial, `Φ` contracts `B` to the vertex of the
quadric cone, `∂` is one point `E = pW²`, and (Ext) lifts constants on `B` in positive degree.

*Not circular.* P.8 for `λ` uses 8.3♭ only for `µ < λ` (P.6). Subcanonicity of the v-topology is not used.

---------------------------------------------------------------------------------------------------

## 3. External theorems used, with their status

| theorem | status |
|---|---|
| Serre vanishing, finiteness, vanishing above an affine cover, long exact sequence | library |
| global generation of `F ⊗ A^k`; products, powers, affine pullback of ample; relatively ample twist | library |
| Plücker closed immersion and its description on points | library; **identification of `O(1)` with `det 𝓤` and its ampleness: unit G1** |
| effective descent of finite projective and invertible modules, and of maps to flat modules, along v-covers of perfect rings at length one | branch (as stacks on schemes; ring forms in unit R0) |
| bundles, maps and sections on `X^perf` come from a stage | branch |
| Frobenius through thickenings; `IsVSurjective.of_universallyClosed`; closed image under specialization | library |
| `H¹` of the Amitsur complex with finite projective coefficients | `coho/` C5 (being ported); substitute in F.1 |
| torsion-free over a valuation ring ⇒ flat; Smith normal form over `W(k)`; lifting projectives | library |
| relative Grassmannian and its universal property; relative Plücker; Keel 1.8, 1.9; Artin; Kleiman; Fujita; Stein; Zariski connectedness; BS 4.2, 6.x; Zhu 8.2 | **not used** |

---------------------------------------------------------------------------------------------------

## 4. Units in dependency order (route to Theorem 8.3)

Sizes are raw Lean lines including docstrings. Directory `WG/` stands for
`AlgebraicGeometry/AffineGrassmannian/Witt/`.

| unit | file | deps | lines |
|---|---|---|---|
| R0 test rings, systems, ring-level v-descent | `RingTheory/Perfect/TestRing/{Basic,System,Descent}.lean` | — | 600 |
| R1 v-cover by a product of valuation rings (V.1) | `RingTheory/RingHom/VCover/ValuationRings.lean` | — | 250 |
| A1 types and dominance (BS 7.1–7.2, 7.5) | `RingTheory/WittVector/TorsionType.lean` | — | 450 |
| A2 Witt torsion modules (A.1–A.3) | `RingTheory/WittVector/TorsionModule.lean` | — | 600 |
| L0 the functors `grLE` | `WG/Basic.lean` | R0, A1 | 400 |
| A3 saturation, products (V.2–V.3) | `RingTheory/WittVector/TorsionModule/ValuationRing.lean` | R1, A2 | 500 |
| A4 Demazure filtrations over fields (T.1) | `RingTheory/WittVector/DemazureFiltration.lean` | A1, A2 | 450 |
| A5 pencils (E.1) | `LinearAlgebra/Incidence/Pencil.lean` | — | 250 |
| A6 natural functions (E.2, E.3) | `WG/NaturalFunction.lean` | R0, A3, A4, A5 | 500 |
| A7 closedness (V.4) | `RingTheory/WittVector/TorsionType/Closed.lean` | A3, A4 | 200 |
| W1 descent of lattices (F.1) | `RingTheory/WittVector/VDescent.lean` | L0, A2 | 550 |
| D1 pointwise (B) | `RingTheory/WittVector/DeterminantLine/Field.lean` | A2 | 450 |
| D2 canonical isomorphisms (D.1) | `RingTheory/WittVector/DeterminantLine/Canonical.lean` | R0, A3, D1 | 550 |
| D3 `det(Q)` (D.2) | `RingTheory/WittVector/DeterminantLine/Basic.lean` | D2 | 450 |
| D4 filtrations; the line system on `grLE` (D.3) | `RingTheory/WittVector/DeterminantLine/Filtration.lean`, `WG/DetLine.lean` | D3, L0 | 450 |
| N1 systems and bundles on `X^perf`, twists (G.1) | `AlgebraicGeometry/Frobenius/Perfection/System.lean` | R0 | 700 |
| G1 `det 𝓤` on `G(r,k^h)` (G.3) | `AlgebraicGeometry/Grassmannian/PluckerAmple.lean` | — | 350 |
| G2 one step (G.2) | `AlgebraicGeometry/Grassmannian/PerfectBundle.lean` (two files) | N1, G1 | 700 |
| G3 the resolution (G.4) | `WG/Resolution.lean` | G2, L0, A2, A4, D4 | 500 |
| G4 Plücker sections, exact locus (G.4) | `WG/Resolution/Sections.lean` | G3 | 350 |
| P1 sections on the perfection | `AlgebraicGeometry/Frobenius/Perfection/Sections.lean` | N1 | 300 |
| P2 uniform vanishing | `AlgebraicGeometry/Cohomology/Ample/GloballyGenerated.lean` | — | 300 |
| P3 Keel step | `AlgebraicGeometry/LineBundle/Semiample/Lifting.lean` (two files) | P2 | 600 |
| P4 homogeneous avoidance, Keel-lite | `RingTheory/GradedAlgebra/PrimeAvoidance.lean`, `…/Semiample/Extension.lean` | P3 | 650 |
| P5 patching of sections | `WG/Patching.lean` | R0, A3, A4, A7, D4 | 350 |
| P6 boundary sections | `WG/Boundary.lean` | P5, P1, N1 | 550 |
| P7 semiampleness, uniform separation | `WG/Resolution/Semiample.lean` (two files) | P4, P6, G4, A6 | 550 |
| P8 identification, Theorem 8.3♭ | `WG/Projective.lean` (two files) | P7, W1 | 600 |

28 units, 13 150 lines. P6 and P7 take Theorem 8.3♭ for `µ < λ` as a hypothesis (a named structure
"projective model with ample `L`", defined in P5 or L0); only P8 runs the induction.

Order: `R0, R1, A1, A2, A5, G1, P2` in parallel; then `A3, A4, L0, D1, N1, P3`; then
`A6, A7, W1, D2, G2, P1, P4`; then `D3 → D4 → G3 → G4`, `P5 → P6`; then `P7 → P8`. The longest chain is
`A2 → D1 → D2 → D3 → D4 → G3 → G4 → P7 → P8`, 9 units.

*Basis of the sizes.* The branch has 24 000 lines in 119 files for about 60 units (400 per unit). The first
two units of route C were committed with 712 lines, the next with 644. Raw sizes above are per-statement
estimates; with splitting for the 50-line limit, API and reviews, add 25–50 %: 16 000–20 000 lines, 28–34
units. The largest uncertainties are R0/N1 (dependent types of systems), G2 and P7.

---------------------------------------------------------------------------------------------------

## 5. Coverage of the whole paper (sections 2–12)

"Branch" means proved and committed on `bs17/vdescent-sync`.

| part | state | missing | size |
|---|---|---|---|
| §2.1–2.6 v-covers, valuation tests, h-covers, inductive level | mostly done | inductive level of proper maps (2.6) as stated | 800, 2 units |
| §2.7–2.15 h-topology, 2.9, 2.11, 2.14, 2.15 | partly done | 2.9 for sheaves of sets and groupoids; for spaces it needs ∞-categories; 2.11/2.15 for abelian sheaves are in `coho/` | 2 500, 6 units |
| §3.1–3.9 perfect schemes | mostly done: 3.1–3.4, 3.8, and 3.5 in the form of Stacks 0EXB | 3.6 (corollary of the limit and affine-pullback results on ample bundles); 3.7 (étale sites) | 900, 2 units |
| §3.10–3.15 pfp maps, models | mostly done | 3.13 for non-affine targets | 400, 1 unit |
| §3.16–3.18 Tor independence | done | — | — |
| 4.1(ii), length one; 4.4 (length one); 4.5; 4.6 | done | — | — |
| 4.1(i), length one | partly done: C1–C3 committed, C4–C5 being ported | S1–S4, E1–E6 | 2 500, 11 units with C4–C5 |
| 4.1, 4.4 for `W`, lattices with affine base | not started | W1 | 550, 1 unit |
| 4.1, 4.4 for `W_m`, `W` in general (affine and not), with cohomology | not started | the argument of F.1 for `W_m` and for modules with a descent datum; induction on `m` for cohomology; Zariski gluing | 2 000, 5 units |
| 4.2 subcanonicity | not started, not needed for 8.3 | v-covers are topological quotient maps, then gluing | 500, 1 unit |
| §5.1–5.2 `Pic^ℤ`, graded lines | partly done: Picard groupoids of schemes and their v-stack are on the branch | the `ℤ`-graded, Koszul-signed version, `det` with its sign | 500, 1 unit |
| §5.3–5.7 determinant on K-theory spectra, dévissage | **needs ∞-categories and K-theory spectra** | §6 | not estimated |
| §6.1 full faithfulness, connected fibres | not started; case of 8.3 is E.3 | Zariski connectedness or Stein factorization | 1 500, 3 units |
| §6.2–6.4, 6.6, 6.8 fibral criterion with `Rf_*O = O` | not started, not needed for 8.3 | w-local products, rank reduction, derived base change over valuation rings; V.1 gives the cover | 4 000–6 000, 10 units |
| §6.9, 6.10 | not started; 6.10 not needed for 8.3 | 6.9: Frobenius argument over rank-one valuation rings | 1 900, 4 units |
| §6.11 triviality of `⊗ det gr` | not started; corollary of D4 | glue the canonical isomorphism over affine opens of `X` | 200, with D4 |
| §6.12–6.14 | not started | spherically complete fields, Raynaud–Gruson flatness | 4 000+, 8 units |
| §7.1–7.2, 7.5–7.9 types, dominance, isogenies, closedness | not started | A1, A2, A3, A4, A7 | 2 200, 5 units |
| §7.3 constant type ⇒ `p^iQ/p^{i+1}Q` projective | not started, not needed for 8.3 | reduced rings, constant rank | 150, with A2 |
| §7.10–7.11 Demazure scheme | not started, not needed for 8.3 | representability over a base; uses upstream's relative Grassmannian and systems; `Dem` over non-affine `X` as systems | 900, 2 units |
| §7.13–7.14 image and functions on `Dem` | not started | A5, A6 give `H⁰ = k`; `RΓ = k` needs 6.9 | 750, 2 units; `RΓ`: +1 500, 3 units |
| §8.1, 8.4–8.6, 8.9 functor, resolution, sections | not started | L0, N1, G1–G4 (smoothness in 8.6: +300) | 3 000, 6 units |
| §8.7–8.8 line bundle `L` | not started | D1–D4 | 1 900, 4 units |
| §8.10–8.11 strict nefness, bigness | not needed; 8.10 follows from 8.3, 8.11 from G4 | — | 150 |
| Theorem 8.3 | not started | R0, R1, P1–P8 | 4 750, 10 units |
| Theorem 8.2 (Zhu) | follows from 8.3 | — | 50 |
| §9.1–9.2 loop groups, Greenberg realization | not started | ramified Witt vectors over perfect rings, strict ind-schemes | 2 500, 5 units |
| §9.4–9.5 `Gr_G` as quotient; lattices for `GL_n` | not started | torsors over `W_{O_K}(R)`, sheafification | 2 000, 4 units |
| §9.6 general `G`, parahorics | **blocked by missing theory** | Bruhat–Tits theory, Pappas–Rapoport 1.b, Zhu 1.20, 1.5.2 | >10 000 |
| §9.7 `π_0` via the Kottwitz map | **blocked by missing theory** | Iwahori–Weyl group, Kottwitz map | >5 000 |
| §10.1 `Gr_{SL_n}`, ample `L` | not started, partly reduced to 8.3 | ramified version of L0, normalized determinant | 1 000, 2 units |
| §10.2–10.3 central extension | not started | `H⁰(Gr_{SL_n} ⊗ R, O) = R` | 800, 2 units |
| §10.4 Steinberg extension, tame symbol | **needs `K₂`** | Matsumoto's theorem | >5 000 |
| §10.5 sections of `L` | not started | Serre vanishing at stages, exhaustion | 500, 1 unit |
| 10.6 | open questions | — | — |
| §11.1 perfect simplicial rings; 11.9–11.11 | **needs simplicial commutative rings** | underived content (3.18) is done | >5 000 |
| §11.2 descendable maps | **needs `E_∞`-rings, stable ∞-categories** for 11.15, 11.26 | homotopy-category part is 1-categorical | that part: 3 000, 7 units |
| §11.3–11.4 h-descent of `D_qc`, `Perf` | **needs ∞-categories**; vector bundles done | 11.29–11.31, 11.35 are classical, partly done | classical part: 1 500, 4 units |
| §11.5 Witt vector cohomology with `F` or `p` inverted | not started; needs derived limits | `W(O_X)[1/F]` and its invariance under nilpotents exist; cohomology-group version is classical | 3 000+, 7 units |
| §12 | partly done: 12.14 (Picard groupoids) and `π₀`, `π₁` | 12.1–12.3 and 12.18 on `π₀`, `π₁`: 1-categorical; the rest **needs ∞-categories** (Segal 12.9, group completion) | 1-categorical part: 800, 2 units |

Totals (raw lines, sum of the table; midpoints of ranges).
* Route to 8.3: rows `W` with affine base, 7.1–7.9, 7.13–7.14 (`H⁰`), 8.1–8.9, 8.7–8.8, 8.3:
  550 + 2 200 + 750 + 3 000 + 1 900 + 4 750 = 13 150 lines, 1 + 5 + 2 + 6 + 4 + 10 = 28 units.
* All other rows, or parts of rows, with an estimate that is not marked "needs" or "blocked": about
  40 000 lines and 90 units.
* Together about 53 000 raw lines and 120 units; with the overhead of §4, 65 000–80 000 lines.
* The parts marked "needs" or "blocked" are not in these totals; their foundations exceed 30 000 lines.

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
  * natural in perfect rings, and additive on exact sequences (join a flag of the submodule and one of
    the quotient; two choices are compared by B.1 as in the proof of B.2);
  * built by v-descent of invertible modules.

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

  Picard groupoids themselves (12.14), `π₀`, `π₁` and the Picard groupoid of a scheme are on the branch;
  what is missing for 5.1–5.2 is only the `ℤ`-grading with the Koszul sign.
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
* **§12.** 12.14 is done. Beyond it, only 12.1–12.3 and 12.18 at the level of `π_0, π_1` are 1-categorical; Segal's machine
  (12.9) is the smallest missing foundation, and the paper uses §12 only to feed §5.

---------------------------------------------------------------------------------------------------

## 7. Risks and checks before starting

* **R0 and N1.** Systems on functors invite dependent-type trouble (`F.map (g ∘ f) ξ` against
  `F.map g (F.map f ξ)`). Index the maps by a morphism `f` and a proof `F.map f ξ = η`, use semilinear maps
  and `IsBaseChange`, never chosen isomorphisms `R' ⊗ M_ξ ≅ M_η` as data. Write R0 first and let one
  consumer (D3 or N1) try it before the others start.
* **Ring forms of descent.** The branch states effective descent for `Spec`-valued stacks. R0 must give, for a
  v-cover `R → R'` of perfect rings: effective descent of finite projective and invertible modules, and descent
  of elements of `P` and of maps to `P`, `P` flat. The last two are on the branch at ring level.
* **Universe.** V.1 stays in the universe of `R`; `RingHom.IsVCover` tests in one universe, fine.
* **D1.** Define `ι_F` by recursion on the bottom line with `⋀(gr Q)` as target. Do not introduce
  `⊗_m det V_m` or a reordering of tensor factors.
* **G2.** The rank `n` of `M` and `r` are constant; `r = 0` cannot occur for `i < λ_1`, but the statement should
  allow it. The kernel of `u` is a bundle, so its sections generate it on affine opens; closedness is a
  statement about matrix entries.
* **P2.** Tensoring with line bundles must be available for exact sequences of coherent sheaves;
  `Cohomology/AmpleUniform.lean` does this in a similar argument and is the model to follow.
* **Upstream.** If the branch is rebased past `Grassmannian/Relative/Classified.lean`, G2 may use it, but
  still needs base change in `T` and the ampleness of `det`; do not copy that file here.
* **Placement.** `WG/` is proposed inside `AffineGrassmannian/`; the placement rubric decides. The roadmap is
  `PerfectSchemeVDescent`; before opening PRs check that Theorem 8.3 is a target there (project rule).

## 8. Changes after the referee report

All thirteen points of the report were checked and are accepted. What was done:

1. **Sign in B.1.** Correct objection; the counterexample `W_2(k) ⊕ k` was recomputed. `ι_F` now takes values in
   `⋀^d(gr Q)`, which contains the Koszul sign. B.0, B.1, B.2 are new, with full proofs and a computer check.
2. **Witt modules on non-affine schemes.** The missing foundation is real for the old route. The new route
   does not use them: V.1–V.4 work over rings, and only bundles `E_i/p` live on schemes (G.1).
3. **Cycle A5 ↔ G2.** Both units are gone. E.2 is linear algebra over `W(k)` and three rings `k[t^{±1/p^∞}]`.
4. **Dependencies of S0 and D5.** S0 is now L0 with A1; D5 is split between D4 (rings only) and A6, G3.
5. **Degree 0.** `m ≥ 1` in P.3 and P.4, with the counterexample recorded.
6. **Closedness of `Z_j`, and of `Gr̃ ×_Gr Gr̃`.** Neither is used. D.1 has no `Z_j`; P.8 compares points over
   rings with A.3. The locus `{ψ(x) = ψ(y)}` is closed because it equals some `T_m`.
7. **Bound in B.2.** No bound and no words of swaps are needed: D.1 runs the induction over the whole product.
   (The claimed bound `d(d−1)/2` was not proved by the old argument, which gives `2^{d−1} − 1`.)
8. **Relative Grassmannian.** Inventory corrected. The unit G1 of the old plan is dropped, not ported.
9. **Determinants.** Inventory corrected. The old D1 is dropped; D2–D4 use `LinearAlgebra/ExteriorPower/*`
   and `VectorBundle/Determinant/*`.
10. **Picard groupoids.** Inventory, §6 and the rows for 5.1–5.2 and 12 corrected.
11. **Ampleness of `det 𝓤`.** Now unit G1 (absolute) and used in G2 through `eventually_isAmple_mul_pullback_pow`.
12. **Sizes.** Re-estimated from the new list; P7 of the old plan is now P5–P8. The numbers in the summary,
    §4 and §5 agree.
13. **Main statement.** `lam` instead of `λ`; natural isomorphism of line systems instead of classes.

Also from the remarks: the dependency on C5 is optional (F.1, substitute); subcanonicity (old V1) is not
needed. Further simplifications found in this round: P.2 without products of projective spaces; `𝔽_p` as the
base field.

## DEFERRED (edits of existing files; not made)

* `Algebra/Module/ProjectiveLattice.lean`: base change along `W(R) → W(R')` preserves `p^N L₁ ⊆ L₂ ⊆ L₁`, if L0 is
  stated with lattices in `W(R)[1/p]^n`.
* `Grassmannian/Plucker.lean`: that `pluckerHom` pulls the universal rank-one quotient back to `det 𝓤` could be
  stated there instead of in G1.
