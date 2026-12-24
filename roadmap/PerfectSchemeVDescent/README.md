# Roadmap: v-descent on perfect schemes and the Witt vector affine Grassmannian

**Summary.** A lattice in `W(R)[1/p]ⁿ` over a perfect ring R varies in families. For a positive
dominant bound λ, the lattices inside `W(R)ⁿ` with quotient of type at most λ form a bounded
Witt vector affine Grassmannian. Bhatt and Scholze prove that it is the perfection of a
projective scheme over `𝔽_p`. Its ample line plays the role of the Plücker line even when
the quotient is killed only by a higher power of p and has no R-module structure.

The descent theorem behind this construction concerns every quasi-compact quasi-separated
perfect `𝔽_p`-scheme X. Vector bundles on X, on its finite Witt thickenings and on their
formal limit satisfy effective v-descent. On a perfect affine `Spec A` the v-cohomology of a
bundle associated to a finite projective module over `W_m(A)` or `W(A)` recovers that module
in degree zero and vanishes in higher degrees. For an abstract blowup square of Noetherian
`𝔽_p`-schemes, a bundle on the perfected base amounts to bundles on the perfected modification
and centre identified over the perfected exceptional fibre.

**SchemeAndStackFoundations** supplies perfection, Witt schemes and quasi-coherent cohomology.
**ArcTopologyAndDescent** compares h- and v-descent. **GeometricSatakeAndFusion** constructs
the bounded spaces, the geometric line and its ampleness. **KTheoryLowDegrees** supplies the
determinant of a perfect complex supported in characteristic p. Here the two determinant
constructions are identified, including their grading, and the loop group extension is
compared with the localization boundary. **EnhancedDerivedSheaves** supplies h-descent for
quasi-coherent complexes.

Layer 0 treats perfection and limits. Layer 1 proves cohomological excision and develops
effective descent for generating covers. Layer 2 assembles the v-stack and cohomology theorems.
Layer 3 relates loops, torsors and lattices. Layer 4 compares the two determinants, central
extensions and the descent results in the appendices.

## Conventions

- Fix a prime p. Write `C_p` for qcqs schemes on which p vanishes and `Perf` for its full
  subcategory of perfect schemes. Unless specified otherwise, schemes are qcqs. Perfection
  `U_perf → U` is the inverse limit of absolute Frobenius, corresponding on affine rings to
  the direct limit along Frobenius. Write pfp for perfectly finitely presented.
- A v-cover is a qcqs morphism that lifts every valuation-ring test after an injective local
  extension of valuation rings, of arbitrary rank. A finite family covers when its disjoint
  union does. For affines use `RingHom.IsVCover`. Over a qcqs base the h-site uses finitely
  presented schemes and finite v-covering families. On perfect schemes use the h-site of
  EnhancedDerivedSheaves §E2.8a and the v-site of SchemeKTheoryOperations §4.10a.
- In an abstract blowup square write `f : X → Y` for the proper map, `Z → Y` for the closed
  immersion and `E = X ×_Y Z`. The map f is an isomorphism off Z. The covering family is
  `{X → Y, Z → Y}`. Use finitely presented maps and centres on the h-site.
- `Vect(X)` is the category of finite locally free modules, with all linear maps.
  `gVect(X)` is its core and `gPic(X)` the groupoid of lines. A stack in groupoids includes
  descent of isomorphisms. For categories require descent of all morphisms as well as
  effectivity of objects. Fibre products of categories or groupoids are 2-fibre products.
- For `m ≥ 1`, `W_m(X)` has space `|X|` and sheaf `W_m(𝒪_X)`. Use m for Witt length and n
  for lattice rank. `Vect(W(X))` denotes compatible systems under reduction, of locally
  uniformly bounded rank. `RΓ` without a topology denotes Zariski cohomology.
- Bounds are weakly decreasing n-tuples of nonnegative integers. Dominance compares types
  of the same total length `|λ| = ∑ⱼ λⱼ`. Write `n_λ(i) = #{j | λⱼ > i}`. Use the
  positive quotient `W(R)ⁿ/Λ`. In examples k is a perfect field of characteristic p.

## Layer 0: perfect schemes and limits

### 0.1 Universal homeomorphisms

Prove that a universal homeomorphism between perfect schemes is an isomorphism, without qcqs
hypotheses. More generally a universal homeomorphism of `𝔽_p`-schemes becomes an isomorphism
after perfection. Prove the affine version with perfect base A and reduced A-algebra B.
The kernel is nil and each element of B has some p-power in the image. Unique roots in A
give surjectivity by reducedness of B. Check naturality under pullback.
This proof of [BS17, Lemma 3.8] is independent of v-descent.

*Needs:* SchemeAndStackFoundations §§0.23, 0.24; Mathlib `IsPRadical`, `PerfectRing`.

**Checks.** The relative Frobenius of the affine line becomes invertible. The reduction
of `Spec k[ε]/(ε²)` has the same perfection but a different ordinary structure sheaf.

### 0.2 Approximation of pfp maps

For a cofiltered system `Xᵢ` in `Perf` with affine transition maps, prove that its limit X
agrees with the scheme limit. Pullback induces an equivalence from the filtered 2-colimit of
the categories of pfp `Xᵢ`-schemes to the category of pfp X-schemes. Descend objects, maps
and equalities at a common stage. Prove the restrictions to separated maps, perfectly proper
maps and pfp closed immersions. Use finite-presentation models and invariance under changing
models by finite purely inseparable maps. [BS17, Propositions 3.11–3.13, Corollary 3.15.]

*Needs:* §0.1; SchemeAndStackFoundations §§0.9, 0.24, 0.25.

**Check.** A perfected affine scheme given by finitely many polynomial equations descends once
the finitely many coefficients do. Its perfection can have infinitely many ordinary generators.

## Layer 1: excision and effective descent for generating covers

Cohomological excision uses a filtration of the ideal of the centre. The proof of effective
descent for objects proceeds independently, using uniform vanishing on an actual blowup
and induction on closed subsets.

### 1.1 Cohomological excision on perfections

For an abstract blowup square of Noetherian `𝔽_p`-schemes and a bundle P on `Y_perf`,
prove the following fibre sequence in the derived category of abelian groups, natural in P.
Pullbacks of P are implicit. The second arrow is the difference of restrictions.

`RΓ(Y_perf,P) → RΓ(X_perf,P) ⊕ RΓ(Z_perf,P) → RΓ(E_perf,P)`.

Construct the connecting maps and the Mayer–Vietoris sequence. Check compatibility with
restriction to opens. Reduce locally on Y to a free bundle and an affine base `Spec A`.
Prove the following intermediate results.

- For a qcqs U in characteristic p, identify `Hⁱ(U_perf,𝒪)` naturally with the Frobenius
  colimit of `Hⁱ(U,𝒪)` using affine pushforward and filtered colimits.
- Let I define Z and `J = I𝒪_X`. Show that `⊕ᵣ Hⁱ(X,Jʳ)` is finite over `⊕ᵣ Iʳ`.
  The relative Spec of `⊕ᵣ Jʳ` embeds as a closed subscheme of the base change of X to the
  Rees algebra of I. Apply finiteness of proper cohomology and commutation with direct sums.
- In positive degrees these graded modules, and in degree zero the kernel and cokernel of
  `⊕ Iʳ → ⊕ H⁰(X,Jʳ)`, vanish off the centre. Finite generation gives a uniform annihilating
  power of I. Use generation in bounded grades to show that for each r the transition from
  a sufficiently large grade s to r is zero on the error groups. Factor iterated Frobenius
  on the positive ideal powers through grade `r pᵉ`. Pass to the colimit in the two ideal
  sequences to get the asserted square. [BS17, Lemma 4.6(i).]

*Needs:* SchemeAndStackFoundations §§0.1, 0.2, 0.9, 0.24, 0.29, 2.6; Tau Ceti `IdealSheafData.reesAlgebra` and `CategoryTheory.Functor.IsProZero`.

**Checks.** With X empty and Z the reduction of the dual numbers the comparison reduces to
`k ≅ k`. Before perfection the class ε survives on Y. On the blowup of the affine plane at
the origin the exceptional line gives `H¹(X_perf,𝒪) = 0`.

### 1.2 Gluing data for an abstract blowup square

Let F be a prestack for a topology J on a category with pullbacks. Let `Z → Y` be mono,
`X → Y` arbitrary, and suppose the pair covers. Assume also that the diagonal and
`E ×_Z E → X ×_Y X` cover the double intersection. Identify the category of descent data
for the pair with triples `(M,N,φ)`, where `M ∈ F(X)`, `N ∈ F(Z)` and `φ : M|_E ≅ N|_E`.
Morphisms are pairs commuting with φ. Construct the self-comparison on X by gluing the
identity on the diagonal to the comparison via N on `E ×_Z E`. Check the cocycle after
pullback to a cover of the triple intersection.

Deduce that the pair has effective descent exactly when every such triple is in the
essential image of `F(Y)`. Prove that belonging to this image can be checked after any
cover of Y along which F has effective descent. For an abstract blowup square verify the
two covering conditions for the v-topology, using properness and the two jointly surjective
closed immersions into the self-product. Prove stability under base change. Apply the
criterion to the original square, evaluating the pseudofunctor on perfections.

*Needs:* PrismaticCohomology §2.0a; Mathlib `CategoryTheory.Pseudofunctor.IsPrestack`, `CategoryTheory.Pseudofunctor.DescentData` and `AlgebraicGeometry.IsProper`.

**Check.** If f is the identity, the comparison on E determines N from M. For a blowup,
the diagonal alone can miss pairs of distinct points in an exceptional fibre.

### 1.3 Bundles on limits and Frobenius stages

For cofiltered limits of qcqs schemes with affine transition maps, prove that finite locally
free sheaves descend to a stage and the map from the filtered colimit of Hom sets to Hom on
the limit is bijective. Descend finite diagrams, isomorphisms and their equalities after a
common refinement. On affines use finite projective models and finitely presented Hom
descent. Glue over a finite affine cover, refining the overlaps by finite affine covers.

Apply this to the Frobenius tower of U in `C_p` to obtain `colim_F Vect(U) ≃ Vect(U_perf)`.
An object at stage i is a bundle M on U. Maps from `(M,i)` to `(N,j)` are the colimit over
`r ≥ i,j` of maps `F^{r−i,*}M → F^{r−j,*}N`. Prove naturality in U, compatibility with
tensor, dual and restriction, and the versions for cores and lines. [Stacks, Tag 0EXB.]

*Needs:* SchemeAndStackFoundations §§0.9, 0.24, 0.29, 1.1; Mathlib `Module.FinitePresentation` and `Module.Projective`.

**Checks.** The transition functors for perfect U are equivalences. For the dual numbers
Frobenius kills ε, giving automorphism groups `GL_n(k)` at the limit.

### 1.4 Descent of morphisms

Construct the pseudofunctor `F(U) = Vect(U_perf)` on `C_p` from pullback of finite locally
free sheaves. Prove it is a Zariski stack and a v-prestack.

For any ring v-cover `A → B`, let D be the equalizer of the two maps `B ⇉ B ⊗_A B`.
Show that `Spec D → Spec A` is a universal homeomorphism. Use valuation lifting to prove
integrality and the field test for universal injectivity. When A is perfect and B reduced,
§0.1 identifies D with A. Tensor the resulting exact sequence with a finite projective
A-module. Apply it to Hom modules after perfecting an affine cover.

Verify that perfection preserves v-covers and pullbacks. For a cover pass each valuation
ring and its injective local extension to their perfections and use the universal property
of perfection. Prove that a Zariski stack on `C_p` is a v-prestack, respectively a v-stack,
if it has the corresponding descent property for single affine v-covers of affines. Supply
the reduction using finite affine refinements and disjoint unions. Prove the pullback
compatibility of the affine module dictionary.

*Needs:* §0.1; PrismaticCohomology §2.0a; SchemeAndStackFoundations §§0.24, 1.1; Tau Ceti `RingHom.IsVCover` and `FiniteLocallyFreeSheaf.finiteProjectiveEquiv`.

**Check.** For `𝔽_p[t³,t⁴] ⊂ 𝔽_p[t]` the element `t⁵` belongs to the equalizer but not to
the source. Indeed `x³ = y³` and `x⁴ = y⁴` imply `x⁵ = y⁵` in the tensor square. This
finite surjective example detects omission of perfectness.

### 1.5 Flat covers and closed pairs

Perfection preserves flat maps by SchemeAndStackFoundations §0.24. A finite jointly surjective
flat family remains an fpqc cover after perfection. Prove that finite local freeness of a
quasi-coherent module can be tested after pullback to such a family, by reduction to the
affine faithfully flat case. Hence F has effective descent for the family. Also prove
descent along universal homeomorphisms by §0.1.

For a covering pair of closed subschemes of `Spec A` cut out by I and J, identify the
perfected ring square as a pullback with surjective restriction maps. In the reduced perfect
ring the two defining ideals have zero intersection. Use Milnor patching of finite projectives
and the affine pullback comparison to prove effectivity, including the case `I J = 0`
with nonreduced A. Verify compatibility with restriction and isomorphisms.

*Needs:* §§0.1, 1.2, 1.4; SchemeAndStackFoundations §§0.24, 1.1; Tau Ceti `RingHom.milnor_patching` and `isFiniteLocallyFree_of_pullback_specMap`.

**Check.** The two coordinate axes of `Spec k[x,y]/(xy)` recover the perfected node by
gluing along their intersection. Nilpotents on either side disappear after perfection.

### 1.6 Uniform vanishing and lifting a trivialization

Let `f : X → Spec A` be proper with A Noetherian, and let J be an effective Cartier ideal
whose associated invertible sheaf is ample. Find `r₀` depending only on X and J such that
`H¹(X,G ⊗ Jʳ) = 0` for every `r ≥ r₀` and every finite locally free G trivial on `V(J)`.
First choose the bound by Serre vanishing for the graded pieces on `V(J)`. For each G start
at its own Serre bound on X and descend in r using the exact sequences for successive powers.
The trivialization makes the bound on the graded pieces independent of G.

Now assume p vanishes and `J = I𝒪_X`. Given a trivialization of a bundle M along `V(J)`,
prove that after a Frobenius pullback it extends on the inverse image of an open neighbourhood
of `V(I)`. For `r₀ ≤ r ≤ pᵉ` with r positive, Frobenius iterated e times on `V(Jʳ)` factors
through `V(J)`. Lift the resulting frame using the vanishing for `G = F^{e,*}M`. Remove
the proper image of the locus where the lift fails to be a frame. Prove compatibility on the
exceptional fibre and the relative version over affine opens of a locally Noetherian base.

*Needs:* SchemeAndStackFoundations §§0.29, 2.6; Tau Ceti `IdealSheafData.surjective_pullbackSectionsLE_of_subsingleton_cohomology_one`; Mathlib `AlgebraicGeometry.IsProper`.

**Check.** On the blowup of the plane at the origin the exceptional ideal restricts to
`𝒪(1)` on the exceptional line. Its dual restricts to `𝒪(−1)` and fails the positivity test.

### 1.7 Effective descent for the blowup and its centre

For a Noetherian `𝔽_p`-algebra A and an ideal I, prove effective descent of F for
`{Bl_I(Spec A) → Spec A, V(I) → Spec A}`. Show that the exceptional ideal on the blowup
is effective Cartier and relatively ample. Use §1.2 to treat a triple. Work locally near
the centre where its bundle is free. Descend the other bundle and the prescribed comparison
to a common Frobenius stage by §1.3, and use §1.6 to extend that specific comparison.
On the complement of the centre the cover has a section. Apply locality of the essential
image and Zariski descent. Include the degenerate ideals and the empty scheme.

*Needs:* §§1.2–1.6; Tau Ceti `IdealSheafData.blowup`, `isEffectiveCartier_comap_blowupToBase` and `isRelativelyAmple_comap_blowupToBase`.

**Check.** For a blowup of a smooth surface at a point, the bundle `𝒪(E)` on the blowup
restricts to `𝒪(−1)`. Even after perfection this line cannot be the restriction of a
bundle pulled back from the point. It cannot occur in a gluing triple.

### 1.8 Refinement over a domain

For a finite type v-cover `A → B` of a Noetherian domain, find a nonzero ideal I and a finite
fppf covering family of `Bl_I(Spec A)` whose members map to `Spec B` over A. Prove both steps.

- A torsion-free algebra of finite type over a valuation domain is finitely presented by
  LocalFieldsRamificationPartII §1.5a [Stacks, Tag 053E]. Given a valuation subring V of
  `Frac A` containing A, take the image of `B ⊗_A V` in a lifting extension of V. It is
  flat by torsion-freeness and faithful because the closed point lifts. Descend a flat
  finitely presented model and the map from B to a finitely generated subalgebra
  `D ⊆ V` over A. Invert an element of D that is a unit of V to ensure surjectivity,
  using openness of a flat finitely presented map.
- Compactness in the constructible topology gives finitely many such tests on valuation
  subrings, each prescribing finitely many fractions and units. For a presentation
  `Dⱼ = A[aⱼ₁/bⱼ,…,aⱼᵣ/bⱼ]` with unit test `hⱼ`, blow up the product of the nonzero ideals
  `(bⱼ,aⱼ₁,…,aⱼᵣ)`. Prove that the opens on which the fractions are regular and `hⱼ` is a
  unit cover this blowup. At a point choose a dominating valuation ring and use invertibility
  of the transformed ideals to see that the selected denominator generates its ideal there.
  Pull the fppf models back along these opens.

*Needs:* PrismaticCohomology §2.0a; LocalFieldsRamificationPartII §1.5a; SchemeAndStackFoundations §0.9; Tau Ceti `RingHom.IsVCover`, `ValuationSpectrum.compactSpace_patchTopology` and `IdealSheafData.blowup`; Mathlib `ValuationSubring` and `Module.Flat`.

**Check.** For a faithfully flat finitely presented cover take the unit ideal and the
original cover. Nonvanishing of I ensures that its centre is a proper closed subset.

### 1.9 Noetherian induction and continuity of descent data

For a v-prestack on `C_p` with descent for the three families below, prove effective descent
for every finite type affine v-cover of a Noetherian affine base.

- Finite jointly surjective flat families locally of finite presentation.
- Pairs of closed immersions defined by ideals with product zero on a Noetherian affine.
- Blowup pairs for a nonzero ideal in a Noetherian domain.

Induct on closed quotients. Handle the zero ring separately. If two nonzero elements have
zero product use the two principal closed subschemes, and on a domain use §1.8 together
with the inductive hypothesis over the centre. State and prove the descent rules for
refinement, composition and checking effectivity on base changes used in this induction.

Separately, for a cofiltered limit of affine arrows with affine transitions, prove that
effective descent passes to the limit for a prestack continuous on all levels of the Čech
nerve through the triple product, including the base. Here the prestack is on qcqs schemes
over an arbitrary base with the v-topology, and the characteristic plays no role. Descend
the object, the transition isomorphism and its inverse, then the cocycle equation to one
stage. This uses both existence and eventual equality of maps. Prove this continuity for
`U ↦ Vect(U_perf)` using §1.3 and commutation of perfection with cofiltered limits.

*Needs:* §§1.2–1.4, 1.8; SchemeAndStackFoundations §§0.9, 0.24; Mathlib `CategoryTheory.Pseudofunctor.DescentData` and `IsNoetherianRing`.

**Check.** When a nonzero element has square zero the two closed subschemes in the induction
can coincide. The argument must handle nonreduced quotients.

## Layer 2: v-descent and cohomology

### 2.1 Vector bundles on perfections form a v-stack

Prove that `U ↦ Vect(U_perf)` on `C_p` has effective v-descent. Use the prestack and
affine reduction of §1.4. For Noetherian affine bases and finite type affine covers apply
the induction theorem of §1.9 with the flat, closed-pair and blowup results of §§1.5, 1.7.
The cover furnished by §1.8 refines the original one over the blowup. Over the centre
use the inductive hypothesis.

For a general affine v-cover `Spec B → Spec A` use both parts of ArcTopologyAndDescent
§1.6. First write B as a filtered colimit of finitely presented A-algebras mapping to B.
For each resulting cover, spread the arrow out over finitely presented `𝔽_p`-algebras
and choose a stage where it is a v-cover. Apply the continuity theorem to the cartesian
system of base changes from that stage and then to the original fixed-target system.

Deduce the statement for `gVect` and for lines by checking rank at geometric points.
[BS17, Theorem 4.1(ii) at Witt length one. Stacks, Tags 0EXB–0EXE.]

*Needs:* §§1.3–1.5, 1.7–1.9; ArcTopologyAndDescent §1.6; SchemeAndStackFoundations §§0.9, 0.24, 1.1.

**Check.** Pullback to a surjective closed subscheme is an equivalence after perfection.
Without perfection, reduction of the dual numbers kills the nonidentity automorphism `1+ε`.

### 2.1a Effective gluing for general abstract blowups

For every abstract blowup square in `C_p`, prove the natural equivalence

`Vect(Y_perf) ≃ Vect(X_perf) ×_{Vect(E_perf)} Vect(Z_perf)`.

Use §2.1 for the covering pair and §1.2 for its descent category. Give the induced equivalences
for the two groupoids, including compatibility with pullback, tensor products and duals.
This proves [BS17, Lemma 4.6(ii)] for Noetherian schemes and extends it to qcqs bases.

By restriction, deduce h-descent on finitely presented schemes over any base in `C_p`.

*Needs:* §§1.2, 2.1; ArcTopologyAndDescent §1.3.

**Check.** For X empty and a nilpotent thickening `Z → Y` the right side is `Vect(Z_perf)`.

### 2.2 v-cohomology of Witt bundles on perfect affines

For `X = Spec A` perfect and M finite projective over `W_m(A)`, let P be its bundle on
`W_m(X)`. On `Perf` over X use the presheaf `(g : Y → X) ↦ Γ(W_m(Y),W_m(g)^*P)`.
Prove that it is a v-sheaf and the natural map `M[0] → RΓ_v(X,P)` is an equivalence.
Prove the same for finite projectives over `W(A)` using the inverse limit of sections of
the reductions. Compare with the site of all qcqs schemes over X by precomposing with
perfection. [BS17, Theorem 4.1(i), Proposition 4.5.]

- Start on `C_p` over `𝔽_p` with `U ↦ Γ(U_perf,𝒪)`. Identify its fppf cohomology with
  `RΓ(U_perf,𝒪)`. Use preservation of flat covers and pullbacks under perfection, flat
  Amitsur exactness on affines and Zariski descent. Apply ArcTopologyAndDescent §3.4a.
  Sections commute with filtered colimits of rings. The finitely presented tests over
  `𝔽_p` are Noetherian, so §1.1 supplies excision. Restrict to the slice over X, then use
  finite sums and retracts to treat M at length one.
- For `m ≥ 2` the map from `P/p` by multiplication of a lift by `p^{m−1}` identifies
  it with the kernel of reduction to `P/p^{m−1}`. Prove exactness on perfect affines
  and then for sheaves. Use the cohomology sequence.
- For the formal case the affine sections of each reduction are acyclic in positive degrees
  and the transition maps are surjective on the whole affine basis. Evaluate the derived
  inverse limit on this basis. The Milnor sequence gives zero in positive degrees, so
  sheafification identifies the homotopy limit with the ordinary inverse limit sheaf.
  Use p-adic completeness of the finite projective module to recover M.

*Needs:* §§1.1, 1.5; SchemeAndStackFoundations §§0.24, 0.26, 2.2, 2.6, 2.9; ArcTopologyAndDescent §§1.5, 3.4a; Tau Ceti `TauCeti.Amitsur.complex` and `ModuleTower.subsingleton_limOne_of_isMittagLeffler`.

**Checks.** Over `𝔽_p` at length two the degree-zero group for the unit bundle is `ℤ/p²`.
For the ordinary structure presheaf on the unperfected site the reduction cover of the
dual numbers already fails the sheaf test in degree zero.

### 2.3 Exactness of the augmented Witt Čech complex

Let `A → B` be a v-cover of perfect `𝔽_p`-algebras. For `m ≥ 1` and M finite projective over
`W_m(A)` put `B_q = B^{⊗_A(q+1)}`. Prove exactness of the augmented cochain complex with
term M in degree −1 and

`C^q = W_m(B_q) ⊗_{W_m(A)} M` for `q ≥ 0`.

Apply Witt vectors to the face maps of the ordinary Čech nerve **before** taking the
alternating sum. Each `B_q` is perfect. Use §2.2 and Čech-to-cohomology to prove
injectivity at the augmentation, equality of its image with the kernel in degree zero,
and exactness in positive degrees. Give the analogous result for `W`, and for a jointly
v-covering finite family by replacing B by the product. Include naturality in coefficients
and refinement.

At `m = 1` identify the complex with `TauCeti.Amitsur.complex`. For `d ∈ A` compare
localization of this complex with the complex of `A[1/d] → B[1/d]`. For finite Witt
length prove the termwise comparison by inverting the Teichmüller lift of d. No
identification of full Witt vectors with an uncompleted localization is required.

*Needs:* §2.2; SchemeAndStackFoundations §§0.26, 2.2; Tau Ceti `TauCeti.Amitsur.complex` and `RingHom.IsVCover`.

**Checks.**

- For `A → A × A` the augmentation splits. At length one this agrees with flat Amitsur exactness.
- For `A = (k[x,y]/(xy))_perf` and `B = k[x]_perf × k[y]_perf`, degree zero at length one
  recovers the pairs of polynomials with equal constant terms. The cover is finite and nonflat.
- The localization `k[t^{1/p^∞}] → k[t^{1/p^∞}][1/t]` misses the origin. Its two maps to
  the tensor square agree everywhere, so injectivity alone would miss the failure of exactness.

### 2.4 Hom sheaves of Witt bundles

For perfect qcqs X, and P and Q on `W_m(X)` or on the formal system `W(X)`, prove that
the Hom sets between their pullbacks define a v-sheaf over X. Apply §2.2 on affines to
`P^∨ ⊗ Q` and glue, passing to compatible maps in the formal case. Preserve identity,
composition and tensor products. Descent of an isomorphism follows by descending its inverse.
[BS17, Corollary 4.4.]

*Needs:* §2.2; ArcTopologyAndDescent §1.5; SchemeKTheoryOperations §4.10a.

### 2.5 Bundles and line bundles on perfect schemes

Restrict §2.1 to `Perf`. Prove the v-stack property of `gVect` and `gPic` there, together
with descent for all bundle maps, functorial in refinements and compatible with rank,
duals and tensor. Apply the perfection transfer to the groupoids and the corresponding
Hom sheaves. [BS17, Theorem 4.1(ii) at length one and Proposition 4.5.]

*Needs:* §2.1; ArcTopologyAndDescent §1.5; SchemeKTheoryOperations §4.10a.

**Check.** Descent of automorphisms of the trivial line gives the equalizer on units even
for the normalization cover of the perfect node.

### 2.6 Witt-bundle descent on all perfect schemes

Prove that `X ↦ Vect(W_m(X))` for every `m ≥ 1` and `X ↦ Vect(W(X))` have effective
v-descent on qcqs perfect schemes. Use §2.5 for length one. For higher lengths use
GeometricSatakeAndFusion §0.22 on perfect affines. Identify restrictions on the Witt
schemes of affine opens using Witt localization. Refine a given cover over each affine
open by a finite affine family. Descend there, use §2.4 to compare the objects on
overlaps, and glue by Zariski descent. Prove independence of refinements using the
same Hom sheaf. For the formal case descend the reduction isomorphisms as well as
objects. The local uniform bound on rank is detected modulo p. Show that the resulting
equivalence agrees with the affine tower equivalence, respects pullback and tensor,
and induces descent on cores. [BS17, Theorem 4.1(ii).]

*Needs:* §§2.4–2.5; GeometricSatakeAndFusion §0.22; SchemeAndStackFoundations §§0.26, 1.1.

**Check.** For the formal unit line its automorphism sheaf on affines is the limit of
`W_m(R)^×`, hence `W(R)^×`. A compatible tower has the same rank function at every level.

## Layer 3: loop groups and the quotient presentation

Throughout this layer and §4.2, K is a complete discretely valued field of mixed
characteristic `(0,p)` with perfect residue field k. Write π for a uniformizer and
`A_R = W(R) ⊗_{W(k)} O_K` for a perfect k-algebra R.

### 3.1 Positive loop schemes

Construct the canonical coefficient map `W(k) → O_K` by Teichmüller expansions.
Prove that `1,π,…,π^{e−1}`, where `e = v_π(p)`, form a basis over `W(k)` by reduction
modulo p and completeness. Deduce that `A_R` is π-torsion-free, separated and
complete with `A_R/π = R`. Give its functorial expansion, reductions and comparison
under change of uniformizer.

For an affine finite-type `O_K`-scheme 𝒳, represent `R ↦ 𝒳(A_R/πⁱ)`, `i ≥ 1`, by a
perfected finite-type affine k-scheme. Extend the finite-residue-field construction
of ReductiveGroupsPartII to perfect k. Use truncated Witt coordinates for the ambient
space, choosing a basis adapted to the elementary divisors of `πⁱO_K ⊂ O_K` over
`W(k)`. Impose the defining equations of 𝒳 in those coordinates. Prove independence
of the presentation and compatibility with truncation. The inverse limit along
affine transition maps represents `L⁺𝒳(R) = 𝒳(A_R)`. Prove functoriality and
preservation of products, closed immersions and group objects.
([BS17], Definition 9.1 and Proposition 9.2, p. 36, [Gre61].)

*Needs:* ReductiveGroupsPartII RG2.3.7; SchemeAndStackFoundations §§0.9, 0.24; Mathlib `WittVector`, `PerfectRing`, `Module.Free`, `Module.Finite`.

**Checks.**

- The first level of `𝔾_m` is the perfected punctured line. Its coordinate is a unit.
- In the unramified case `L⁺𝔾_a(k) = W(k)`, with one Witt coordinate per level.

### 3.2 Loop groups as strict ind-schemes

For an affine finite-type K-scheme X, prove that `LX(R) = X(A_R[1/p])` is a strict
ind-(perfect affine) scheme, a filtered colimit of perfect affine schemes along
closed immersions. Embed X in affine space and bound its coordinates by
`π^{−N}A_R`. Scaling and clearing denominators gives equations on a positive
loop space since π acts injectively. Show that changing the embedding gives
cofinal filtrations. Prove compatibility with products and closed immersions,
and construct the group structure on LG for affine algebraic groups G.
For smooth affine 𝒢 over `O_K` with generic fibre G, identify `L⁺𝒢 → LG` as a
closed subgroup by proving that its pullback to each bounded stage is closed. ([BS17], Proposition 9.2, p. 36.)

*Needs:* §3.1; Mathlib `Matrix.GeneralLinearGroup`.

**Checks.**

- For `GLₙ` bound both g and its inverse. The scalars `π^m`, `m ≥ 0`, have no
  common bound on their inverses.

### 3.3 Torsors, bounded pieces and components

For a smooth affine group scheme 𝒢 over `O_K`, form the fpqc sheafification
`Gr_𝒢` of the left cosets `g·L⁺𝒢` in `LG/L⁺𝒢` on perfect k-algebras. Identify its R-points
functorially with 𝒢-torsors on `Spec A_R` trivialized over `A_R[1/p]`.
Automorphisms preserving the trivialization are trivial by schematic density.
Lift sections of the reduced torsor after an étale cover of R using smoothness
and completeness. Two choices differ by a positive loop. For `GLₙ` identify the
pairs with finite projective lattices in `A_R[1/p]ⁿ` spanning after inversion.
Lift local bases modulo π to obtain sections Zariski-locally on `Spec R`.
For finite k compare with GeometricSatakeAndFusion §0.16 by identifying
`A_R` with the ramified Witt lift by strict-lift uniqueness.
([BS17], Definition 9.4 and Proposition 9.5, p. 37, [Kre14], Theorem 5.)

Prove effective v-descent of these pairs. For finite projective `A_R`-modules
descend the underlying Witt bundle and its `O_K`-action by GeometricSatakeAndFusion
§0.22 on the Witt vectors of the Čech nerve. The algebra `A_R` is finite free
over `W(R)` of rank e, the ramification index. At a closed point of `Spec W(R)`
with residue field κ its fibre is `κ[π]/(π^e)`. The module becomes free over
this algebra after a residue field extension from the cover. Descend projectivity
along that extension and use locality of the fibre algebra to choose a basis.
Lift the basis near the point and test the resulting map between finite
projectives over `W(R)` on the fibre. For 𝒢 use the closed immersion into `GL_d`
over `O_K` with quasi-affine fppf quotient `GL_d/𝒢` supplied by ReductiveGroupsPartII
RG2.3.1 ([PR08], Proposition 1.3). Descend reductions
of structure group as sections of the twisted quotient. Locally trivialize the
ambient bundles, descend affine coordinates, and test the open condition on
the special fibre since π belongs to the Jacobson radical. Descend punctured
trivializations by the affine isomorphism scheme and the equalizer for
`A_R[1/p]` from §2.3. Establish the comparisons under pullback and change of group.

*Needs:* §§2.3, 2.4, 3.2; GeometricSatakeAndFusion §§0.16, 0.22; VectorBundlesAndIsocrystals Layer 0; ReductiveGroupsPartII RG2.3.1; SchemeAndStackFoundations §§0.14, 1.1, 1.15–1.16; Tau Ceti `TauCeti.ProjectiveLattice`.

Now assume G connected reductive. Extend the finite-residue-field geometric
results of GeometricSatakeAndFusion to perfect k. Identify the quotient under
Weil restriction to `W(k)`. Use the quasi-affine embedding and the positive-loop
condition on the quotient to obtain locally closed subfunctors of projective
lattice bounds. Prove that `Gr_𝒢` is an increasing union of perfections of
quasiprojective k-schemes along closed immersions. For a connected parahoric
model prove the bounds projective by ind-properness. Over the completed
maximal unramified extension, establish the parahoric and Iwahori–Weyl
decomposition used here, the projective simple-reflection towers covering
Schubert closures, and the identification of the extended affine Weyl group
modulo the affine Weyl group with `π₁(G)_I`, I inertia. For a connected parahoric
model deduce `π₀(LG_{k̄}) ≃ π₀(Gr_{𝒢,k̄}) ≃ π₁(G)_I` via Kottwitz, retaining the
`Gal(k̄/k)`-action. Use geometric components in [BS17], Corollary 9.6 and
Proposition 9.7, p. 37, as in [Zhu17], §§1.3–1.4.

*Needs:* GeometricSatakeAndFusion §§0.19, 0.27, 0.31; ReductiveGroupsPartII RG2.0a.1, RG2.0a.2, RG2.3.3, RG2.4.1, RG2.4.2.

**Checks.**

- `Gr_{GL₁}(k) ≃ ℤ` by normalized valuation, with the standard lattice at zero.
- For the unramified quadratic norm-one torus over `ℚ_p` geometric components
  are ℤ with Frobenius acting by negation. Taking full Galois coinvariants
  would collapse them to `ℤ/2`.

## Layer 4: comparisons across the paper

### 4.1 The two determinant lines agree

On the unramified `GLₙ` bound `X = Gr_{≤λ}` for a dominant nonnegative λ,
give the geometric line `L_λ` grade `|λ| = ∑ᵢ n_λ(i)`. Present the universal
quotient Q by `[Λ → W(O_X)ⁿ]` in degrees −1 and 0. Prove this supported
perfect complex computes the ordinary quotient after every perfect base
change by the lattice pole bounds. Construct the canonical graded isomorphism

`Detᵂ(Q) ≃ (L_λ, |λ|)`.

On the Demazure resolution use ordered additivity for
`Qᵢ₊₁ → Qᵢ → Qᵢ/Qᵢ₊₁`, applying the Koszul symmetry to display factors in
increasing i. Descend the comparison by full faithfulness. Use common flag
refinements to prove compatibility with restriction to lower bounds and
composition. Transport ampleness to the underlying line on a finite Frobenius
model of X. ([BS17], Theorems 5.7, 8.3 and 8.8, pp. 20, 32–36.)

*Needs:* GeometricSatakeAndFusion §§0.16–0.17, 0.20–0.27; KTheoryLowDegrees §14.5.

**Checks.**

- For `λ=(1,0,…,0)` the line is `O(1)` in grade one on perfected projective
  space. Exchanging two rank-one factors multiplies the comparison by `−1`.

### 4.2 The central extension and sections of the determinant line

For `n ≥ 2`, identify `Gr_{SLₙ}` with lattices M whose determinant lattice
equals `A_R` inside `A_R[1/p]`. Extend GeometricSatakeAndFusion §0.35 to
the coefficient rings of §3.1 by restriction of scalars. For `Λ₀ = A_Rⁿ`
and `D = p^aΛ₀` containing M and Λ₀, use the degree-zero relative determinant

`L_M = Detᵂ(D/M) ⊗ Detᵂ(D/Λ₀)⁻¹`.

Prove independence of D by additive cancellation, transitivity for triples
of lattices, compatibility with base change and block sum, and ampleness on
projective bounds via the closed bounded restriction-of-scalars embedding
and §4.1. Prove `Γ(Gr_{SLₙ,R}, O) = R` using a cofinal system of geometrically
connected perfected projective bounds. Construct the central extension of
Zariski sheaves by `𝔾_m` with pairs `(g,α:g*L ≃ L)`, product
`(gh,β ∘ h*α)` and kernel inclusion `c ↦ (1,c)`. Prove local surjectivity
using the relative determinant of `gΛ₀` and the splitting on positive loops
from the standard lattice. ([BS17], 10.1–10.3, pp. 37–38.)

On k-points pull the stable Steinberg extension of `E(K) = SL_∞(K)` back
to `SLₙ(K)`. Prove that pushing out along
`det_k ∘ B₂ᴿ ∘ c_K♮ = (T_v^St)⁻¹ : K₂^St(K) → k^×` gives the extension
above. Here `B₂ᴿ` is the right localization boundary and `c_K♮` the
product-normalized comparison of K2SymbolsBrauer §11.8. Stabilize the
determinant extensions by adjoining a standard summand. Use stable
universality and compute the kernel map on
`{x,y} = [h₁₂(x),h₁₃(y)]` with `[a,b] = aba⁻¹b⁻¹`. Reduce by bilinearity
and the Steinberg identity to unit pairs and `{u,π}`. Restrict back in
every rank, including two. ([BS17], Proposition 10.4, pp. 38–39.)

*Needs:* §§3.1, 3.3, 4.1; GeometricSatakeAndFusion §0.35; AlgebraicKTheory §§5.1–5.2; K2SymbolsBrauer §§6.4, 7.2, 9.5, 11.8; KTheoryLowDegrees §14.5.

For every `m ≥ 1` construct the induced action on `H⁰(Gr_{SLₙ}, L^⊗m)`.
Prove surjectivity of restriction to every closed perfected projective
subscheme and infinite dimension there in positive dimension. Apply Serre
vanishing at finite Frobenius stages and lift successively along a countable
cofinal exhaustion. Exhibit a positive-dimensional bound to deduce infinite
dimension globally. ([BS17], Proposition 10.5, p. 39.)

*Needs:* GeometricSatakeAndFusion §§0.26, 0.36; SchemeAndStackFoundations §2.6.

**Checks.**

- At `diag(π,1,π⁻¹)Λ₀`, `diag(u,u⁻¹,1)` acts on the relative determinant by
  `ū`. The pullback isomorphism gives commutator `ū⁻¹`. For `K=ℚ₅` and
  `u=2` this is 3, whereas `T_v^St{2,5}=2`.
- Restriction to Λ₀ is onto k for every positive m.

### 4.3 Abstract blowup squares of derived categories of perfections

Let `f : X → Y` be a proper surjective finitely presented morphism in `C_p`,
an isomorphism over a quasi-compact open U of Y. Choose a finitely
presented closed complement Z and put `E = X ×_Y Z`. Prove the equivalence

`D_qc(Y_perf) ≃ D_qc(X_perf) ×_{D_qc(E_perf)} D_qc(Z_perf)`

of symmetric monoidal ∞-categories, natural under base change and independent
of the chosen closed structure. Apply the abstract blowup pushout of
h-sheafified representables to the mapping spaces into the category-valued
h-sheaf of complexes on perfections. Pass to dualizable objects for perfect
complexes. ([BS17], Corollary 11.28, p. 47.)

*Needs:* §0.1; EnhancedDerivedSheaves §E2.8; ArcTopologyAndDescent §§1.3–1.4; SchemeAndStackFoundations §0.24.

### 4.4 Descendable maps of Noetherian rings and h-covers

For a finitely presented map of Noetherian rings `A → B`, prove that
`Spec B → Spec A` is an h-cover exactly when the map is descendable.
Use `descendable_hCover_noetherian` for the forward implication.

For the converse prove the discrete valuation criterion over a Noetherian
target ([Ryd10], Proposition 2.7 and Theorem 2.8). Let `Spec B → Spec A` be
of finite type with A Noetherian, and suppose `Spec(B ⊗_A V) → Spec V` is
submersive for every discrete valuation ring V over A. Then the map is
universally subtrusive, hence an h-cover when it is finitely presented.
Over such V the closed fibre is not open, so a point of the generic fibre
specializes into it. Testing on `κ[[t]]` for each residue field κ of A gives
surjectivity. For a valuation ring W over A let `A_λ` run over the finitely
generated A-subalgebras of W. Dominate the local ring of `A_λ` at the centre
of W by a discrete valuation ring of its fraction field, or use that field
when the centre is zero. This gives primes `P ⊆ Q` of `B ⊗_A A_λ` over zero
and the centre. Such pairs form a nonempty closed subset for the
constructible topology, compatibly in λ. A point of the inverse limit is a
pair of primes of `B ⊗_A W` over the generic and the closed point. A
valuation ring of the residue field of P dominating the local ring of
`(B ⊗_A W)/P` at Q extends W.

Now let `A → B` be descendable and V a discrete valuation ring over A with
uniformizer π, fraction field F and residue field k. Put `R = B ⊗ᴸ_A V`, a
commutative algebra in `D(V)` with `H⁰(R) = B ⊗_A V`. It is descendable over
V by base change. For a quasi-compact open `U = ⋃ D(fᵢ)` of `Spec H⁰(R)` let
`O_U` be the finite limit of the localizations of R at the products of the
`fᵢ` over the nonempty sets of indices. Prove that `O_U` is a commutative
R-algebra with `O_U ⊗_R O_U ≃ O_U` by multiplication, that it depends only
on U and commutes with base change in R, and that `O_U ⊗_R κ(x)` is nonzero
exactly for x in U. Mapping spaces out of such idempotent algebras are empty
or contractible. If U is saturated for `Spec H⁰(R) → Spec V`, its two
inverse images in `Spec H⁰(R ⊗ᴸ_V R)` coincide. The two pullbacks of `O_U`
are then equivalent, and this equivalence is a descent datum. By symmetric
monoidal module descent `O_U` descends to a commutative algebra C in `D(V)`,
idempotent by conservativity.

Prove that an idempotent commutative algebra C in `D(V)` is 0, F or V. Over
a field such an algebra is zero or the field. Apply this to `C[1/π]` over F
and to `C ⊗ᴸ_V k` over k. A complex for which both vanish is zero. Applied
to C and to the cofibres of `C → C[1/π]` and `V → C`, this settles every
case except `C[1/π] = 0` with `C ⊗ᴸ_V k = k`. In that case the fibre of
`V → C` would be F. Every map `F → V` in `D(V)` is zero, since V is
π-adically separated, and this forces `C[1/π] ≠ 0`. Hence U is empty, the
generic fibre or the whole spectrum, so it is the inverse image of an open
subset of `Spec V`. The spectrum of `H⁰(R)` is Noetherian, so every open
subset is quasi-compact. Surjectivity follows from conservativity on residue
fields. Therefore `Spec(B ⊗_A V) → Spec V` is submersive. The proof in
[BS17] applies [BHL17], Theorem 1.10 over A. The classification over V
replaces it. ([BS17], Theorem 11.26 and footnote 23, pp. 45–46.)

*Needs:* EnhancedDerivedSheaves §§E2.8, E5:abstract.2, E5:abstract.3, E5:abstract.4; EnhancedDerivedSheaves Layer E5:descent; ArcTopologyAndDescent §§1.3, 1.7; IntegralClosureOfIdealsAndReductionsPartII §7.1; Mathlib `LocalSubring.exists_le_valuationSubring` and `IsDiscreteValuationRing`.

**Checks.**

- A nilpotent quotient is descendable and induces a universal homeomorphism.
  The localization `ℤ → ℤ[1/2]` kills `𝔽₂`, so fails both tests.

### 4.5 Comparing descent for complexes and for bundles

On perfect qcqs schemes compare the v-stack of §2.6 with the degree-zero, Tor-amplitude
`[0,0]` part of the v-hypercomplete presheaves of perfect complexes on X, `W_m(X)` and
the formal Witt system. Show that the cores on that stratum give the same descent groupoids,
with the same comparison maps, by identifying locally free objects on affines and checking
amplitude on geometric fibres. Check that their mapping spaces are discrete. For the
formal system compare the reduction and descent equivalences levelwise. Give the corresponding
comparison of Hom sheaves with §2.4. Explain the passage from a fixed amplitude to all
perfect complexes by the uniform bound on the degree-zero member of a hypercover datum.
Keep this separate from h-Čech descent for unbounded `D_qc`. [BS17, Theorem 11.2.]

*Needs:* §§2.4, 2.6, 4.3; ArcTopologyAndDescent §3.4; SchemeKTheoryOperations §§1.7, 4.10, 4.11; EnhancedDerivedSheaves §§E1.6, E1.8, E2.8.

**Check.** The shift of a nonzero vector bundle is still perfect. A nonzero shift of that
bundle leaves the degree-zero stratum.

### 4.6 Comparing Witt cohomology on perfect test schemes

Let S be a Noetherian `𝔽_p`-scheme of finite Krull dimension. By
CrystallineCohomologyPartII §§1.5 and 1.6 the functors `RΓ(X,W𝒪_X)[1/F]` and
`RΓ(X,W𝒪_X)[1/p]` are h-sheaves on finitely presented S-schemes, and §0.3 there identifies
the second with the localization of the first at p. Show that this identification intertwines
the two descent maps for each h-cover. Here p-inversion commutes with the totalization of
the Čech terms by EnhancedDerivedSheaves §E5:animation.3. On any perfect affine `Spec A`
compare the unlocalized Witt sections in §2.2 with Zariski Witt cohomology via reduction
and the derived inverse limit. Frobenius is already invertible there. Use this comparison
on perfect affine tests without requiring an arbitrary perfection to be finitely presented
over S. [BS17, Theorem 11.40 and Proposition 11.41.]

*Needs:* §2.2; CrystallineCohomologyPartII §§0.3, 1.5, 1.6; EnhancedDerivedSheaves §§E5:animation.2, E5:animation.3.

**Check.** On `Spec 𝔽_p` the comparison is the inclusion `ℤ_p → ℚ_p`. Inverting Frobenius
alone leaves p a nonunit.

### 4.7 Compatibility of the Picard and supported determinants

Identify the determinant on the first Postnikov truncation of connective K-theory with
the graded Picard groupoid after Zariski sheafification, using the supplied equivalence
between Picard groupoids and connective spectra truncated above degree one. Verify that
the comparison in §4.1 restricts along the supported pushforward to this determinant and
respects the symmetry. On a filtered constant finite-length Witt module, compare the
geometric calculation with the fixed line furnished by the supported determinant. The
comparison must preserve refinement and base change. A trivializable line over the
coefficient field comes with no preferred basis. [BS17, Lemma 6.11, §12, Proposition 12.18.]

*Needs:* §4.1; GeometricSatakeAndFusion §0.24; StableHomotopyKTheory §§4.1, 4.24, 4.25–4.26, 5.18–5.19; KTheoryLowDegrees §§14.1–14.6; SchemeKTheoryOperations §§3.5, 3.8, 4.11.

**Check.** For two rank-one factors the degree is two. The transposition acts by the
Koszul sign, visible in characteristic different from two.

## Worked examples

For `λ = (1,…,1,0,…,0)` with r ones, a lattice in the bound is the inverse image in
`W(R)ⁿ` of the kernel of a rank-r locally free quotient of `Rⁿ`. Show that this identifies
the bound with the perfection of the Grassmannian of rank-r quotients, functorially in R.
The filtration has a single nonzero graded piece. The line is the Plücker line of grade r.
For r zero or n the bound is a point.

For `λ = (2,0)` the length-two cyclic quotient has two rank-one graded pieces. At the
lower type `(1,1)` the quotient is killed by p and the filtration remembers a choice of
line. The fibre is a perfected projective line. The tensor of the two graded determinants
is constant on it even though the individual factors have degrees of opposite signs on
the ordinary model. This is the fibre-triviality test for the descent of the determinant.

## Scope and ownership

Section numbers below refer to [BS17] in the first column. GS abbreviates
GeometricSatakeAndFusion. The entries distinguish the general theorems from their
applications. The cited suppliers own the underlying constructions. This roadmap owns
the comparisons and changes of generality stated in its numbered targets.

| BS17 | Result | Owner |
| --- | --- | --- |
| §§2.1–2.6 | Valuation tests, refinement, inductive level | PrismaticCohomology §2.0a, ArcTopologyAndDescent §1.7, EnhancedDerivedSheaves §E2.8a |
| §§2.7–2.15 | h-site, blowup criteria, approximation and change of topology | ArcTopologyAndDescent §§1.1, 1.3, 1.4, 1.4a, 1.6, 3.4, 3.4a, with the gluing data of §1.2 and the continuity of §1.9 here |
| §§3.1–3.15 | Perfection and models, including line bundles | SchemeAndStackFoundations §§0.23–0.26 and GS §0.26. Lemma 3.8 and Proposition 3.12 are §§0.1–0.2 here |
| §§3.16–3.18 | Tor-independence and base change | EnhancedDerivedSheaves §§E1.6, E1.8 |
| Theorem 4.1(i), Corollary 4.4 | Acyclicity and descent of maps | §§2.2–2.4 here |
| Theorem 4.1(ii) | Effective descent | §§2.1, 2.5 here at length one, with LocalFieldsRamificationPartII §1.5a in the refinement of §1.8. GS §0.22 for affine Witt bundles, §2.6 here for all perfect schemes |
| Remark 4.2, Proposition 4.5 | Subcanonicity and transfer | ArcTopologyAndDescent §§1.4, 1.5, with perfection of covers in §1.4 here |
| Lemma 4.6 | Cohomological excision and bundle gluing | §§1.1, 1.2, 2.1a here |
| §§5.1–5.7 | Graded lines, supported K-theory and determinant | KTheoryLowDegrees §§14.1–14.5, SchemeKTheoryOperations §§3.5, 3.8, 4.11 |
| §§6.1–6.14 | Connected-fibre descent and valuation reductions | GS §§0.20a, 0.23, EnhancedDerivedSheaves §E1.7. Lemma 6.11 has geometric and supported forms in GS §0.24 and KTheoryLowDegrees §14.6 |
| §7 | Torsion types, filtrations and geometric fibres | GS §§0.17, 0.20–0.21 including §0.20a |
| §8 | Bounded lattices, resolution, determinant and projectivity | GS §§0.16–0.27. The geometric proof in GS §0.27 is independent of Zhu representability in GS §0.19. Comparison is §4.1 here |
| §9 | Loops, quotient, ind-representability and geometric components | Layer 3 here with GS §§0.16, 0.19, 0.27, 0.31 |
| §§10.1–10.5 | Normalized determinant, extension and sections | GS §§0.35–0.36 in their coefficient range, §4.2 here for general K, stabilization and positive powers |
| §§11.1–11.4 | Derived descent | EnhancedDerivedSheaves §§E1.6, E1.8, E2.8 and Layer E5, SchemeKTheoryOperations §§1.7, 4.10–4.11. Corollary 11.28, Theorem 11.26 and bundle comparison are §§4.3–4.5 here. The discrete valuation rings in §4.4 come from IntegralClosureOfIdealsAndReductionsPartII §7.1 |
| §11.5 | Witt cohomology after inverting F or p | CrystallineCohomologyPartII §§0.3 and 1.1–1.6, and §4.6 here |
| §12 | Picard groupoids and determinants | StableHomotopyKTheory §§4.1, 4.24, 4.25–4.26, 5.18–5.19, KTheoryLowDegrees §§14.1–14.3 and §4.7 here |

Question 10.6 is an open question in the paper. The statement on sections ends with
Proposition 10.5. The ownership table includes intermediate lemmas in their proof targets.

## Exact supplier contracts

### From SchemeAndStackFoundations

Use §§0.1–0.2 for relative Spec, §0.9 for approximation, §0.14 for local lifting,
§§0.23–0.26 and 0.29 for universal homeomorphisms, perfection, pfp models, Witt schemes
and Frobenius. Use §1.1 for faithfully flat descent, §§1.15–1.16 for torsors and contracted products,
§§2.2, 2.6 and 2.9 for Čech comparison, quasi-coherent cohomology, Serre vanishing and
big-site sheaves.

### From PrismaticCohomology

Section 2.0a defines the scheme v-cover predicate and finite-presentation refinement.

### From ArcTopologyAndDescent

Sections 1.3–1.7 give the h-site, abstract blowup criterion, transfer to perfect schemes,
affine approximation with fixed and varying base, and universal subtrusiveness. Sections
3.4 and 3.4a supply truncated-space and classical change-of-topology results respectively.

### From EnhancedDerivedSheaves

Use §§E1.6–E1.8 for perfect ring and valuation calculations, §§E2.8, E2.8a for h-descent
and geometric generators, and the descent and animation sections of Layer E5 for enhanced
module descent and Witt localization. Sections E5:abstract.2–E5:abstract.4 supply commutative
algebras, their modules and localizations, and the symmetric monoidal derived category of a ring.

### From SchemeKTheoryOperations

Use §1.7 for amplitude, §§3.5, 3.8 for supported K-theory and §§4.10, 4.10a, 4.11 for
the perfect v-site, hyperdescent of perfect complexes and the supported comparison.

### From GeometricSatakeAndFusion

Sections 0.16–0.21 construct lattices, types, finite jets, bounds, resolutions and the
fibre calculation. Section 0.22 supplies effective descent on Witt affines. Sections
0.23–0.27 supply the geometric determinant, positivity and projectivity. Sections 0.31
and 0.35–0.36 supply the flag and determinant results in the local-field case.

### From KTheoryLowDegrees

Sections 14.1–14.6 supply graded determinants, descent of graded lines, the supported
determinant and its ordered additivity on filtrations, including constant finite-length modules.

### From AlgebraicKTheory

Sections 5.1–5.2 supply the stable Steinberg group and the extension of the elementary group.

### From K2SymbolsBrauer

Sections 6.4, 7.2 and 9.5 fix symbols, Matsumoto's comparison and the tame symbol.
Section 11.8 fixes the right localization boundary and the inversion in the comparison.

### From ReductiveGroupsPartII

Use §§RG2.0a.1–RG2.0a.2 for Weil restriction, §RG2.3.1 for quotients over a discrete
valuation ring and the faithful representation with quasi-affine quotient, §§RG2.3.3, RG2.3.7
for parahoric group schemes and finite-level jets, and §§RG2.4.1–RG2.4.2 for the affine Weyl
group comparison.

### From LocalFieldsRamificationPartII

Section 1.5a supplies finite presentation of torsion-free finite type algebras over a
valuation ring.

### From IntegralClosureOfIdealsAndReductionsPartII

Section 7.1 supplies discrete valuation rings dominating Noetherian local domains.

### From VectorBundlesAndIsocrystals

Layer 0 supplies the strict ramified Witt lift for a finite residue field.

### From CrystallineCohomologyPartII

Section 0.3 gives the Frobenius localization of Witt cohomology and its localization at p.
Sections 1.1–1.4 give fppf descent and excision, and §§1.5–1.6 give h-descent with Frobenius
or p inverted.

### From StableHomotopyKTheory

Sections 4.1, 4.24 and 4.25–4.26 supply the symmetric monoidal core, Segal's summing-functor
construction, the Segal `E∞`-monoid of a symmetric monoidal groupoid and the Picard criterion.
Sections 5.18–5.19 identify connective spectra with sequences of deloopings and Picard
groupoids with 1-truncated connective spectra.

### From Mathlib and Tau Ceti

Use the existing Witt vectors, perfect ring, module and descent APIs. For the affine
comparison use `RingHom.IsVCover`, `TauCeti.Amitsur.complex` and `TauCeti.ProjectiveLattice`.
Use `Scheme.perfection` and `Scheme.IsPerfect` on schemes. The Stacks Project proof of
vector bundle descent and its Lean development in [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks)
give a comparison via the big h-site and almost blowup squares. The targets above use
the specified qcqs v-site.

## References

- [BS17] B. Bhatt and P. Scholze, [Projectivity of the Witt vector affine Grassmannian](https://arxiv.org/abs/1507.06490v3),
  Invent. Math. 209 (2017), 329–423. Numbering follows arXiv v3.
- [BHL17] B. Bhatt and D. Halpern-Leistner, [Tannaka duality revisited](https://arxiv.org/abs/1507.01925), Theorem 1.10.
- [Gre61] M. J. Greenberg, *Schemata over local rings*, Ann. of Math. 73 (1961), 624–648.
- [Kre14] M. Kreidl, *On p-adic lattices and Grassmannians*, Math. Z. 276 (2014), 859–888.
- [PR08] G. Pappas and M. Rapoport, [Twisted loop groups and their affine flag varieties](https://arxiv.org/abs/math/0607130), §1.b.
- [Ryd10] D. Rydh, [Submersions and effective descent of étale morphisms](https://arxiv.org/abs/0710.2488), §2.
- [Stacks] The Stacks Project, [Tag 053E](https://stacks.math.columbia.edu/tag/053E)
  and [descent of vector bundles in positive characteristic](https://stacks.math.columbia.edu/tag/0EXB), Tags 0EX9–0EXH.
- [Zhu17] X. Zhu, [Affine Grassmannians and the geometric Satake in mixed characteristic](https://arxiv.org/abs/1407.8519v3), §§1.3–1.4.
  Numbering follows arXiv v3. In v1 and v2 these are §§1.4–1.5, the numbering cited in [BS17].
