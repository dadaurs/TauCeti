# Referee report: cluster M1-M3, S1-S3, C1-C3, P1

Scope. The prestack half of section 2.1, the square lemma, locality of the essential image, the
v-topology on C_p, restriction of descent along Perf. No Lean was run and no project file was
edited. Statements were read in roadmap/PerfectSchemeVDescent/README.md (ledger section), in
units.md, and, where a draft exists in the tree, in the draft (VCoverEqualizer.lean, Square.lean,
LocalEssImage.lean, CompFunctor.lean, VSurjective.lean, ColimitFlat.lean). Library signatures
quoted below were read in Mathlib (CategoryTheory/Sites/Descent/*) and in
TauCeti/CategoryTheory/Sites/Descent/{IsPrestack,IsStack,Precoverage}.lean,
TauCeti/RingTheory/RingHom/VCover.lean, TauCeti/AlgebraicGeometry/Frobenius/*.lean,
TauCeti/AlgebraicGeometry/Sites/StackQuasiCompact.lean.

Verdicts at a glance.

| Unit | Verdict | What changes |
| --- | --- | --- |
| M1 | correct | nothing; sketch steps (b)-(d) can be replaced by a shorter route |
| M2 | correct | P flat suffices; keep "B reduced" |
| M3 | correct | only P = P_N is needed; the translation must be objectwise (qcoh is NOT a v-prestack) |
| S1 | correct | state universally closed for jointly surjective FAMILIES; sketch for closed immersions uses refinement the wrong way |
| S2 | correct, underspecified | list of facts S3, T6, G5 consume; fibre products need the base quasi-separated |
| S3 | fixable | prestack half cannot use the tools listed (circular); empty family; base isomorphism |
| C1 | correct | nothing |
| C2 | correct | nothing |
| C3 | WRONG as stated (stack half) | counterexample; needs triple overlaps, e.g. D has pullbacks and q preserves them |
| P1 | correct | sketch's `.of_comp` cancels the wrong factor; scheme statement for v-covers needs an argument |

Conventions. "DD(f)" is Mathlib's `Pseudofunctor.DescentData f` (compatibility morphisms over
EVERY object Y with maps to two members of the family, not only over fibre products). For a
family f over S, "f is effective for F" means `F.IsStackFor (Presieve.ofArrows _ f)`, i.e.
`F.toDescentData f` is an equivalence; "F has descent of morphisms for f" means
`F.IsPrestackFor`, i.e. `F.toDescentData f` is fully faithful.

---

## M1 — correct

True as stated, for all commutative rings, no characteristic hypothesis, including A = 0 (then
B = 0 because a v-cover is surjective on spectra), A -> B not injective (A = k[eps], B = k), and
E replaced by any A-subalgebra of the equalizer. The three clauses are exactly the three clauses
of `IsUniversalHomeomorphism.SpecMap_iff` (integral; injective on K-points for fields K : Type u;
surjective on spectra), so M2 can consume them without reshaping. Universe check: `IsVCover`
tests valuation domains in the universe u of A and B; every test ring used below is a valuation
subring of a residue field of B, hence in Type u.

The sketch in units.md, steps (b)-(d) (residue field of a minimal prime of E equals that of A via
faithfully flat descent along a field extension), is correct but longer than needed. The proof
below does not use Amitsur exactness at all; it uses one extra fact that the sketch lacks and that
is worth stating separately: Spec B -> Spec E is surjective.

CORRECTED: (none)

PROOF: Notation. E0 = {b in B : b ⊗ 1 = 1 ⊗ b in B ⊗_A B}, E an A-subalgebra of B contained in
E0.

(L0) If g1, g2 : B -> T are ring maps to a commutative ring that agree on A, then g1 e = g2 e for
e in E0. Apply `Algebra.TensorProduct.liftRingHom g1 g2` to the identity e ⊗ 1 = 1 ⊗ e.

(L1) Valuative lift. Let g : B -> K be a ring map to a field (K : Type u) and O a valuation
subring of K containing g(A). Then there are a valuation domain W, an injective local
eps : O -> W and psi : B -> W such that for every e in E0: g e lies in O, and psi e = eps (g e).
Proof. Apply `IsVCover` to V = O and phi = (g restricted to A) : A -> O; this gives W, eps, psi
with psi o (A -> B) = eps o phi. Let L = Frac W. Since eps is injective it extends to
j : K = Frac O -> L. The maps j o g and (W -> L) o psi from B to L agree on A, so by (L0)
j (g e) = psi e in L. Suppose g e is not in O. Then g e ≠ 0 and (g e)^{-1} lies in O and is a
non-unit of O. In L, psi e * eps((g e)^{-1}) = j(g e) * j((g e)^{-1}) = 1, and both factors lie
in W, so eps((g e)^{-1}) is a unit of W; as eps is local, (g e)^{-1} is a unit of O, so g e is in
O after all. Hence g e in O and psi e = eps (g e) by injectivity of W -> L.

(L2) Valuative criterion for integrality of an element. Let b in B be such that for every prime Q
of B and every valuation subring O of kappa(Q) containing the image of A, the image of b lies in
O. Then b is integral over A. Proof. M = {f(b) : f in A[x] monic} is a submonoid of B. If 0 is
not in M, choose a prime Q disjoint from M (`Ideal.exists_le_prime_disjoint`). The image of b in
kappa(Q) is not integral over A: a monic f with f(b) = 0 in kappa(Q) gives f(b) in Q ∩ M. The
integral closure of A in kappa(Q) is integrally closed in kappa(Q), hence is the intersection of
the valuation subrings containing it (`Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn`),
so some valuation subring containing the image of A misses the image of b. Contradiction. So 0 is
in M, i.e. f(b) = 0 for a monic f. (No passage through nilpotents is needed.)

(i) A -> E is integral: (L2) applied to e in E0, with hypothesis supplied by (L1) for
g = (B -> kappa(Q)).

(ii) Spec E -> Spec A is surjective: A -> E -> B is a v-cover, so A -> E is one
(`IsVCover.of_comp`), and v-covers are surjective on spectra (`IsVCover.comap_surjective`).

(ii') Spec B -> Spec E is surjective. Let q be a prime of E. Choose a minimal prime q0 ⊆ q of E.
Since E -> B is injective, q0 is the contraction of a prime Q0 of B
(`Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective`). Put K = kappa(Q0), g : B -> K. Every
s in E \ q has g s ≠ 0 (else s in Q0 ∩ E = q0 ⊆ q), so g extends to f : E_q -> K. Choose a
valuation subring O of K dominating the image of the local ring E_q
(`IsLocalRing.exists_factor_valuationRing`: f lands in O and E_q -> O is local). O contains g(A).
Take W, eps, psi from (L1). For e in E: psi e is a unit of W iff eps(g e) is a unit of W iff g e
is a unit of O (eps local) iff the image of e in E_q is a unit (E_q -> O local) iff e is not in
q. Hence psi^{-1}(m_W) ∩ E = q, and psi^{-1}(m_W) is a prime of B.

(iii) For a field K (any universe), g1, g2 : E -> K with g1 = g2 on A are equal. Step 1: each
g : E -> K extends to B after enlarging K: by (ii') pick a prime Q of B over ker g; then g and
E -> B -> kappa(Q) have the same kernel, and two ring maps R -> K1, R -> K2 to fields with the
same kernel p become equal in a common field extension (a residue field of the nonzero ring
K1 ⊗_{kappa(p)} K2; in the draft `RingHom.exists_field_comp_eq_comp_of_ker_eq`). So there are
Omega, j : K -> Omega, k : B -> Omega with k restricted to E equal to j o g. Step 2: do this for
g1 and g2, obtaining (Omega_1, j1, k1), (Omega_2, j2, k2); embed Omega_1, Omega_2 over K into a
common field Omega (same lemma applied to j1, j2, both injective). Then i1 o k1 and i2 o k2 :
B -> Omega agree on A (both equal i1 j1 g1 = i2 j2 g2 there), hence on E by (L0), i.e.
i1 j1 g1 = i2 j2 g2 = i1 j1 g2 on E, and i1 j1 is injective.

Consequence. Spec E -> Spec A is a universal homeomorphism (`SpecMap_iff` with (i), (iii) for
K : Type u, (ii)).

Status of the draft: TauCeti/RingTheory/RingHom/VCoverEqualizer.lean states exactly (L0), (L1),
(L2), (i), (ii), (ii'), (iii), for every E ≤ equalizer. The statements are the right ones.

---

## M2 — correct

True. Three remarks.

1. "Finite projective" can be weakened to "flat" at no cost, and M3 only needs the case below.
2. The hypothesis "B reduced" is used only through "E is reduced". It must not be dropped: the
   input from 0.1 (`IsUniversalHomeomorphism.bijective_of_perfectRing`) requires a reduced target,
   and the dual numbers example in PerfectUniversalHomeomorphism.lean shows it fails without. In
   the application B is perfect, hence reduced.
3. No reducedness or perfectness of B ⊗_A B is needed. In particular M2 does not need
   `Algebra.TensorProduct.perfectRing`.

Degenerate cases: A = 0 (then B = 0, E = 0); A a perfect field (B is faithfully flat and the claim
is classical).

CORRECTED: Let p be prime, A a perfect ring with p = 0, B a reduced A-algebra with
`(algebraMap A B).IsVCover`. Then (a) `algebraMap A B` is injective and its range is
E0 = {b : b ⊗ 1 = 1 ⊗ b}; (b) for every FLAT A-module P the sequence
0 -> P -> P ⊗_A B -> P ⊗_A B ⊗_A B, with maps x ↦ x ⊗ 1 and x ⊗ b ↦ x ⊗ b ⊗ 1 - x ⊗ 1 ⊗ b, is
exact; (c) hence for every A-module Q and flat P, composition with P -> P ⊗ B identifies
Hom_A(Q, P) with {h : Q -> P ⊗ B | the two composites Q -> P ⊗ B ⊗ B agree}.

PROOF: (a) E0 is a subring of the reduced ring B, so it is reduced. By M1 and `SpecMap_iff`,
Spec E0 -> Spec A is a universal homeomorphism. `bijective_of_perfectRing` (A perfect, p = 0 in A,
target reduced) gives that A -> E0 is bijective. Composing with the inclusion E0 ⊆ B gives
injectivity of A -> B and range = E0. Universe: A, B, E0 all in Type u, as the lemma requires.
(b) Let i : A -> B be the structure map and d : B -> B ⊗_A B, d(b) = b ⊗ 1 - 1 ⊗ b, both
A-linear. By (a), i is injective and ker d = E0 = range i, i.e. 0 -> A -> B -> B ⊗ B is exact.
Tensoring with a flat module preserves injectivity and exactness (`Module.Flat.lTensor_preserves_
injective_linearMap`, `Module.Flat.lTensor_exact`); identify P ⊗ A with P.
(c) Hom_A(Q, -) is left exact; apply it to (b).

---

## M3 — correct

The plan works and there is no circularity: M3 uses only the prestack half of S3, which uses only
the Zariski topology (see S3). Four points for the formalizer, the second of which is a trap.

1. Only M2(c) is needed, with P = the module of N. The README's "M2 with P = Hom(M, N)" needs the
   extra identification Hom_B(M_B, N_B) = Hom_A(M, N) ⊗ B (finite projectivity of M). It is
   avoidable: Hom_B(M ⊗ B, N ⊗ B) = Hom_A(M, N ⊗ B) by adjunction, for any M.
2. The translation must be OBJECTWISE. `qcohPseudofunctor` is not a v-prestack, even on perfect
   rings. Example: A = (k[x,y]/(xy))_perf, I = (x^{1/p^n} : n), J = (y^{1/p^n} : n),
   B = A/I × A/J (integral and surjective on spectra, so a v-cover of perfect rings),
   N = A/(x+y). The class of y in N is nonzero (A has the k-basis 1, x^a, y^b, and (x+y)c = y
   has no solution), but y lies in I + (x+y) and in J + (x+y), so it dies in N ⊗ B: the unit
   N -> N ⊗ B is not injective. So one cannot prove
   `qcohPseudofunctor.IsPrestackFor {Spec B -> Spec A}` and
   restrict it to Vect via `IsPrestackFor.of_fullyFaithful` (StrongTrans.lean). What is true and
   needed is: `(F.toDescentData f).map` is bijective on Hom(M, N) for M, N finite locally free.
   Mathlib's `bijective_toDescentData_map_iff` is the objectwise entry point.
3. P1 is used only through its v-cover half on rings (`ColimitPerfection.map_isVCover`). Flatness
   is not used in M3.
4. Missing from the "Needs" list: the identification Perf(Spec A) ≅ Spec(ColimitPerfection A) as
   an isomorphism of arrows (`isPullback_perfectionCover` with U = ⊤, `isPullback_perfection_app`
   for a morphism of affine schemes), and invariance of `IsPrestackFor` under an isomorphism of
   the base (see S3, step 0, for how to get it from existing lemmas).

CORRECTED: (statement unchanged) F_p = Perf.op.toPseudofunctor.comp Vect is a prestack for the
v-topology on C_p. Key lemma to isolate: for a v-cover phi : A -> B of PERFECT rings with p = 0
(B need only be reduced), `Vect.IsPrestackFor (Presieve.singleton (Spec.map phi))` on Scheme.

PROOF: Step 1 (Zariski). F_p is a stack for the Zariski topology of C_p (generated by jointly
surjective families of open immersions between objects of C_p, empty family on the empty scheme
included). Proof: for such a family (U_i -> Y), the family (Perf U_i -> Perf Y) consists of open
immersions (instance `IsOpenImmersion (f.perfection ..)`) and is jointly surjective
(`surjective_perfection_iff`, or because `fromPerfection` is a homeomorphism), so its sieve is in
`Scheme.zariskiTopology` and `Vect.IsStackFor` holds by V0. Perf preserves pullbacks
(`Scheme.isPullback_perfection`), so C3 (corrected form) gives `F_p.IsStackFor (U_i -> Y)`. Conclude
with Mathlib's `IsStack.of_precoverage` (the open-cover precoverage of C_p has isomorphisms and is
stable under base change and composition).

Step 2 (reduction). By the prestack half of S3 it suffices to prove
`F_p.IsPrestackFor {Spec.map phi}` for every v-cover phi : A -> B of rings with p = 0.

Step 3 (to Scheme). By C3, `F_p.IsPrestackFor {f}` iff `Vect.IsPrestackFor {Perf f}`. For
f = Spec.map phi, Perf f is isomorphic, as an arrow of Scheme, to Spec.map(phi_perf), where
phi_perf = `ColimitPerfection.map` : A_perf -> B_perf. Transport `IsPrestackFor` along this
isomorphism of arrows. By P1, phi_perf is a v-cover; A_perf and B_perf are perfect, so B_perf is
reduced.

Step 4 (key lemma). Let phi : A -> B be a v-cover, A perfect, B reduced, f = Spec.map phi,
g : Spec(B ⊗_A B) -> Spec A. For M, N finite locally free on Spec A we must show that
Hom(M, N) -> Hom_{DD(f)}(f^*M, f^*N) is bijective. Because the fibre product Spec B ×_A Spec B
exists, a morphism of descent data f^*M -> f^*N is a morphism h : f^*M -> f^*N with
p1^*h = p2^*h modulo the canonical isomorphisms (this is what `subtypeCompatibleHomEquiv` and the
sheaf condition for the singleton presieve say). Two routes; both end in M2.

Route R1 (comonad, reuses AG/Descent/QuasicoherentSheaf/Affine.lean). That file has, with no
flatness hypothesis, a fully faithful functor
`qcohDescentDataToCoalgebraSpecMap phi : DD(Spec.map phi) ⥤ Coalgebra(L R)` and an isomorphism
`toDescentData ⋙ qcohDescentDataToCoalgebraSpecMap ≅ Comonad.comparison` (L = f^*, R = f_*). So
`toDescentData.map` is bijective on Hom(M, N) iff `Comonad.comparison.map` is. General fact for
an adjunction L ⊣ R with unit eta: coalgebra morphisms LM -> LN (cofree coactions L eta) correspond
under adjunction to morphisms t : M -> RLN with t ≫ RL(eta_N) = t ≫ eta_{RLN}, and the comparison
sends u : M -> N to u ≫ eta_N. [Check: for a coalgebra morphism h, t = eta_M ≫ R h; the transpose
of h ≫ L eta_N is t ≫ RL eta_N, and the transpose of L eta_M ≫ LR h is
eta_M ≫ RL(eta_M ≫ R h) ... = t ≫ eta_{RLN} by naturality of eta.] Hence the comparison is
bijective on Hom(M, N) iff Hom(M, -) turns the fork N -> RLN ⇉ RLRLN into an equalizer. Under
QCoh(Spec A) ≃ Mod_A, with P the module of N: RLN is P ⊗_A B, RLRLN is P ⊗ B ⊗ B, eta_N is
x ↦ x ⊗ 1, the two maps are x ⊗ b ↦ x ⊗ b ⊗ 1 and x ⊗ b ↦ x ⊗ 1 ⊗ b. P is flat. M2(c) with Q the
module of M finishes. The work is the identification of f_* f^* on Spec A with - ⊗_A B on
modules, naturally; pullback compatibility of `finiteProjectiveEquiv`
(`moduleSpecΓPullbackFiniteLocallyFreeIso`) is upstream only.

Route R2 (trivialize, uses M2 only for P = A). The condition "presheafHom M N satisfies the sheaf
condition for the sieve generated by f" is Zariski-local on Spec A for fixed M, N, because
presheafHom M N is a Zariski sheaf (Vect is a Zariski stack) and
`OneHypercover.isSheafFor_sieve_of_pullback` (the lemma behind `IsPrestackFor.of_pullback'`) is a
statement about one sheaf of types. Note that `IsPrestackFor.of_pullback'` itself cannot be used:
the cover must depend on M and N. Choose g_1..g_r generating the unit ideal with M, N free on
D(g_i). Over D(g_i) the presheaf is isomorphic (`overMapCompPresheafHomIso`, functoriality of
presheafHom in isomorphisms) to presheafHom(O^m, O^n) = (T ↦ Γ(T, O_T))^{n×m}. A product of
presheaves satisfying a sheaf condition satisfies it, and for T ↦ Γ(T, O_T) and the singleton
{Spec B_g -> Spec A_g} the condition is the equalizer A_g -> B_g ⇉ B_g ⊗ B_g, which is M2(a) for
the v-cover A_g -> B_g (base change of a v-cover; a localization of a perfect ring is perfect and
of a reduced ring is reduced). The separatedness needed on overlaps D(g_i g_j) is the same
statement there.

Step 5. Steps 2-4 give `F_p.IsPrestackFor` for all affine v-covers in C_p; with Step 1, S3 gives
`F_p.IsPrestack vTopology`.

---

## S1 — correct

The definition (lift along an injective local map V -> W of valuation domains, test rings in the
universe of the schemes, fields allowed as V) is the right one and agrees with `RingHom.IsVCover`
on affines. All listed properties are true. Three points.

1. The list should say "jointly surjective families of universally closed morphisms", not only
   "universally closed surjections" and "finite jointly surjective families of closed
   immersions". The consumers D, G5, T6 and C1 need the MIXED family {Bl_I(S) -> S, V(I) -> S}
   (proper, closed immersion), where neither member is surjective (I nilpotent gives an empty
   blowup). The general statement is true, with no finiteness, and has a two-line proof (below).
   With the README list one can still get the pair by composing the single map X ⊔ Z -> Y with
   the flat family {X -> X ⊔ Z, Z -> X ⊔ Z}, but that detour needs coproducts in C_p.
2. units.md, closed immersions: "the coproduct is universally closed and surjective" proves that
   {⊔ X_i -> Y} is v-surjective; `of_refinement` then goes the WRONG way (it passes from a
   refining family to the refined one, and X_i -> ⊔ X_i -> Y refines, it is not refined). To get
   back to the family one needs either `comp` with the flat family of coprojections, or
   connectedness of Spec W. Use the direct proof instead.
3. Finiteness plays no role in S1. It enters only in S2. Mixed flat/closed families are not
   v-surjective in general (A^1 = punctured line ∪ origin), which the draft docstring states
   correctly.

Degenerate cases: the empty family is v-surjective iff Y is empty (a point y gives
Spec kappa(y) -> Y, and kappa(y) is a valuation domain in Type u). `isVSurjective_specMap_iff`
needs a nonempty index type (the draft has `[Nonempty ι]`).

CORRECTED: add `IsVSurjective.of_universallyClosed` for families:
(∀ i, UniversallyClosed (f i)) and joint surjectivity imply IsVSurjective f. (Already the form in
the draft VSurjective.lean.)

PROOF: Notation: V a valuation domain, eta and s the generic and closed points of Spec V.

(a) Refinement, composition, base change: by composing or pulling back the lifts. For
composition, lift Spec V -> Y to h : Spec W -> X_i, then lift h to Spec W' -> Z_ij; V -> W -> W'
is injective and local. For base change along p : Y' -> Y, lift g ≫ p and use the universal
property of X_i ×_Y Y'.

(b) Specialization criterion. For g : Spec V -> Y and an index i, a lift (W, e, h) to X_i exists
iff there are points t ⤳ t' of T = X_i ×_Y Spec V lying over eta and s. Forward: the images of
the generic and closed points of Spec W under Spec W -> T; they lie over eta (e injective) and s
(e local). Backward: let O = O_{T,t'}, P the prime of O corresponding to t, and W a valuation
subring of kappa(t) = Frac(O/P) dominating the local domain O/P
(`LocalSubring.exists_le_valuationSubring`). V -> O -> O/P -> W is local because t' lies over s,
and injective because its kernel is the prime of V under the generic point of W, which maps to t,
which lies over eta. W is in Type u.

(c) Affine case. For phi : A -> B, {Spec.map phi} is v-surjective iff `phi.hom.IsVCover`: both
quantify over the same data once morphisms Spec V -> Spec A and Spec W -> Spec B are written as
ring maps (`Spec.preimage`, `Spec.map_injective`).

(d) Flat. Let f_i be flat and jointly surjective. Given g, the point g(s) is f_i(x) for some i,
so there is t' in T = X_i ×_Y Spec V over s (`Scheme.Pullback.exists_preimage_pullback`).
T -> Spec V is flat, flat maps lift generizations (`Flat.generalizingMap`), and eta ⤳ s, so there
is t ⤳ t' over eta. Apply (b).

(e) Universally closed. Let f_i be universally closed and jointly surjective. Given g, g(eta) is
f_i(x) for some i, so there is t in T over eta. T -> Spec V is a closed map, closed maps lift
specializations, so there is t' with t ⤳ t' over s. Apply (b). The SAME index i serves both
points; this is why arbitrary jointly surjective families work.

(f) Closed immersions are universally closed; apply (e).

---

## S2 — correct, underspecified

Nothing in the README sentence is false, but it does not say what has to be exported. Below is
the list that S3, M3, E1, E2, G5, T6, L3 actually consume, with the points where a hypothesis is
used. Every item is true.

CORRECTED: S2 should provide the following.

(S2.1) C_p: the full subcategory of Scheme.{u} on the X that are quasi-compact, quasi-separated
and have (p : Γ(X, ⊤)) = 0. Closed under: fibre products X ×_S Y with X, Y, S in C_p; finite
coproducts (the empty one included); quasi-compact open subschemes; closed subschemes; Spec of
any ring with p = 0. So C_p has pullbacks and the inclusion into Scheme preserves them.
(S2.2) Perf : C_p ⥤ Scheme, X ↦ X.perfection p, preserves ALL pullbacks of C_p
(`PreservesLimitsOfShape WalkingCospan`). C3 needs all of them, not only those of a family.
(S2.3) vPrecoverage on C_p: presieves `Presieve.ofArrows X f` with finite index type (possibly
empty) and `IsVSurjective` of the underlying family of scheme morphisms. It has isomorphisms and
is stable under base change and composition. vTopology = its Grothendieck topology.
(S2.4) zariskiPrecoverage on C_p: jointly surjective families (any index type) of open
immersions between objects of C_p. Same three stabilities. zariskiTopology ≤ vTopology.
(S2.5) Membership lemmas: a sieve containing a finite v-surjective family is v-covering. In
particular: {Spec.map phi} for a v-cover phi; finite jointly surjective flat families; finite
jointly surjective families of universally closed maps (so {Bl, V(I)} and closed pairs).
(S2.6) For Y in C_p: a finite affine open cover (Y_a) and finite affine open covers of the
Y_a ∩ Y_b, as a Zariski 1-hypercover in C_p; for a finite family of affine X_k in C_p, the
coprojections X_k -> ⊔ X_k form a Zariski covering in C_p and ⊔ X_k is affine.

PROOF: (S2.1) Let X, Y, S be in C_p and P = X ×_S Y in Scheme. X -> S is quasi-compact because X
is quasi-compact and S is QUASI-SEPARATED (this is the one place where quasi-separatedness of the
base is essential; it fails over a non-quasi-separated base), and quasi-separated because X is.
Both properties are stable under base change, so P -> Y is quasi-compact and quasi-separated, and
Y is, so P is. p = 0 on P because P maps to X (`natCast_eq_zero_of_hom`). Since P lies in the full
subcategory, it is the pullback there, and the inclusion preserves it. A quasi-compact open of a
quasi-separated scheme is quasi-separated. An arbitrary open of X in C_p need NOT be in C_p (X not
Noetherian), which is why (S2.4) restricts to opens in C_p.
(S2.2) A pullback square in C_p is a pullback square in Scheme by (S2.1);
`Scheme.isPullback_perfection` says its perfection is a pullback square in Scheme.
(S2.3) Isomorphisms: a single isomorphism is v-surjective (lift with W = V). Base change:
S1(a) and (S2.1). Composition: S1(a); a finite dependent sum of finite types is finite.
(S2.4) Open immersions are flat, so a jointly surjective family of them is v-surjective by
S1(d). Y is quasi-compact, so finitely many members already cover; the sieve generated by the
whole family contains the sieve of that finite subfamily, which is a v-covering.
(S2.5) `Precoverage.generate_mem_toGrothendieck` and upward closure; S1(c), (d), (e).
(S2.6) Y quasi-compact gives a finite affine cover; Y quasi-separated makes Y_a ∩ Y_b
quasi-compact. Finite coproducts of affine schemes are affine (Mathlib instance
`IsAffine (∐ g)` for finite index), and coprojections are open immersions.

Empty family. The empty presieve on the empty scheme is in both precoverages (vacuous joint
surjectivity, resp. vacuous lifting, since Spec V is nonempty). It generates the EMPTY sieve,
which is therefore covering on the empty scheme in both topologies. Any stack F for either
topology has F(∅) equivalent to the terminal category. For F_p this is supplied by V0 (Vect is a
Zariski stack on Scheme and Perf(∅) = ∅), not by a separate argument.

Universes. C_p is a large category (objects in Type (u+1), morphisms in Type u), F_p takes values
in Cat.{u, u+1}. Test valuation domains live in Type u; all the ones constructed in S1 and M1 are
subrings of residue fields of schemes or rings in universe u. If
`IsStack.of_precoverage_of_small` is used, vPrecoverage is `Small.{0}` (index types are finite,
hence equivalent to `Fin n`); Mathlib's `IsStack.of_precoverage` needs no smallness and applies
because of (S2.3).

---

## S3 — fixable (statement true; the listed proof tools do not suffice for the prestack half)

The statement is true. The proof as planned ("uses `IsStackFor.comp`, `IsStackFor.of_pullback`,
`IsStackFor.of_le'` and `IsStack.of_precoverage_of_small`") has three gaps.

1. Circularity in the prestack half. The first three tools conclude `IsStackFor`, not
   `IsPrestackFor`, and they (and their `IsPrestackFor` analogues) carry the hypothesis
   `[F.IsPrestack J]` with J a topology in which the auxiliary covers are covering. While proving
   that F is a v-prestack, J = vTopology is not available. The prestack half must be run with
   J = zariskiTopology of C_p throughout, using `IsPrestackFor.comp`, `IsPrestackFor.of_le'` and
   `IsPrestackFor.of_pullback'` (TauCeti/CategoryTheory/Sites/Descent/IsPrestack.lean), whose
   auxiliary covers are Zariski covers only. This works (proof below). Only afterwards may the
   stack half use J = vTopology.
2. Empty family. The empty family is a v-covering of the empty scheme and generates the empty
   sieve, which contains no sieve of an affine v-cover, so `of_le'` cannot reach it. It must come
   from the Zariski stack hypothesis. With the argument below this is automatic, PROVIDED the
   Zariski topology of C_p contains the empty covering of the empty scheme (S2.4) and the proof
   does not assume the index type or the affine cover nonempty.
3. Isomorphism of the base. The hypothesis is about `Spec.map phi`; the proof meets a morphism
   W -> Y_a between abstract affine schemes. `IsPrestackFor`/`IsStackFor` must be transported
   along `isoSpec` on the BASE. This follows from existing lemmas (step 0 below). The template
   TauCeti/AlgebraicGeometry/Sites/StackQuasiCompact.lean
   (`isPrestack_propQCTopology_iff`, `isStack_propQCTopology_iff`) does the same reduction on
   Scheme for covers defined by a morphism property; S3 is that proof with "P-covering" replaced
   by "finite v-surjective family" and Scheme by C_p. It cannot be instantiated directly, because
   v-surjectivity is a property of families, not a morphism property local at the source.

CORRECTED: Let F be a pseudofunctor on C_p. (a) If F is a prestack for zariskiTopology and
`F.IsPrestackFor (singleton (Spec.map phi))` for every v-cover phi : A -> B of rings with p = 0,
then F is a prestack for vTopology. (b) If F is a stack for zariskiTopology and
`F.IsStackFor (singleton (Spec.map phi))` for every such phi, then F is a stack for vTopology.
(In (a) only the Zariski PRESTACK property is used.)

PROOF: Fix Y in C_p and a finite v-surjective family (f_i : X_i -> Y), R its sieve. Fix a finite
affine open cover (Y_a) of Y. For each a and i, X_i ×_Y Y_a is quasi-compact (S2.1); fix a finite
affine open cover (X_iab)_b of it. Let W_a = ⊔_{i,b} X_iab, affine, with w_a : W_a -> Y_a.

Step 0 (transport). For an isomorphism e : S' -> S and a sieve R on S:
`F.IsPrestackFor R` iff `F.IsPrestackFor (R.pullback e)`, and the same for IsStackFor once F is a
prestack for a topology in which R is covering. Proof: apply `IsPrestackFor.of_pullback'` with
J = ⊥ (every F is a prestack for ⊥: `isStack_bot`) and the 1-hypercover with the single member e
(its sieve is ⊤); the separatedness hypothesis follows from `IsPrestackFor.hom_ext`. (Or directly
from `isPrestackFor_iff_isSheafFor'` and invariance of `Presieve.IsSheafFor` under the
equivalence Over S' ≌ Over S.) For stacks:
`IsStackFor.of_pullback'` with v = {e}, whose sieve is ⊤ (`isStackFor_top`,
`isStackFor_iff_of_sieve_eq`). Precomposition with an isomorphism of the SOURCE does not change
the generated sieve. Consequently the hypothesis holds for every v-surjective morphism between
affine objects of C_p.

Step 1 (w_a is an affine v-cover). The family (X_iab -> Y_a)_{i,b} is v-surjective: base change
of (f_i) to Y_a, composed with the open covers (X_iab -> X_i ×_Y Y_a) (S1(a), (d)). Each member
factors through w_a, so {w_a} is v-surjective by `of_refinement` (this is the correct direction).
By S1(c) and Step 0, the hypothesis applies to w_a.

Step 2 (the refined family over Y_a). Let R_a be the sieve on Y_a generated by
(X_iab -> Y_a)_{i,b}. This family is the composite of {w_a} with the Zariski covering
(X_iab -> W_a). `IsPrestackFor.comp` (J = Zariski) gives `F.IsPrestackFor R_a`. If the index set
is empty then Y_a = ∅ (or there is no a), W_a = ∅ and the coprojection family is the empty Zariski
covering of ∅: no separate case.

Step 3 (from R_a to R.pullback(Y_a -> Y)). R_a ≤ R.pullback(Y_a -> Y), because X_iab -> Y_a -> Y
factors through f_i. `IsPrestackFor.of_le'` needs: for every g : T -> Y_a in the larger sieve, two
morphisms over T that agree on R_a.pullback g are equal. g factors through some X_i ×_Y Y_a; the
preimages T_b of the X_iab are quasi-compact opens of T (X_iab -> X_i ×_Y Y_a is a quasi-compact
open immersion, the target being quasi-separated), they cover T, and each T_b -> T lies in
R_a.pullback g. F is a Zariski prestack, so the two morphisms agree
(`IsPrestackFor.hom_ext` for the Zariski covering). Hence
`F.IsPrestackFor (R.pullback (Y_a -> Y))`.

Step 4 (from the Y_a to Y). Apply `IsPrestackFor.of_pullback'` with J = Zariski and the
1-hypercover of (S2.6). Hypothesis h₁ is Step 3. Hypothesis h₂ asks, for each affine piece
Y_abk of an overlap, that morphisms over Y_abk agreeing on R.pullback(Y_abk -> Y) be equal: run
Steps 1-2 with Y_abk in place of Y_a to get a subsieve satisfying `IsPrestackFor`, and use
`IsPrestackFor.hom_ext`. This gives `F.IsPrestackFor R`.

Step 5 (prestack). By `IsPrestack.of_precoverage` (or `of_precoverage_of_small`), F is a prestack
for vTopology. This proves (a).

Step 6 (stack). Now `[F.IsPrestack vTopology]` is available. Repeat with J = vTopology:
`IsStackFor.comp` (hp := hypothesis for w_a via Step 0; u := coprojections, v-covering by S2.4,
effective by the Zariski stack hypothesis) gives `F.IsStackFor R_a`; `IsStackFor.of_le'`
(R_a is v-covering by Step 1) gives `F.IsStackFor (R.pullback (Y_a -> Y))`, which is the sieve of
the base-changed family; `IsStackFor.of_pullback` with v = (Y_a -> Y) (v-covering by S2.4,
effective by the Zariski stack hypothesis) gives `F.IsStackFor R`. Then `IsStack.of_precoverage`.
Empty family: Y = ∅, the affine cover may be taken empty, and `of_pullback` reduces to
`F.IsStackFor` of the empty Zariski covering of ∅, part of the hypothesis.

Finiteness is used twice: W_a is affine only for finitely many (i, b); and the v-covering sieves
of (S2.4) need a finite subcover. Quasi-separatedness of Y is used for the finiteness of b.

---

## C1 — correct

True as stated. Checked: the construction of the X-X transition, all cocycle cases, the
comparison of morphisms, and the degenerate cases Z initial (then the hypothesis says the diagonal
of f alone covers, e.g. f mono) and f = j. Remarks.

1. "j mono" is used twice: the Z-Z transition is forced to be the identity (two maps T -> Z over
   Y coincide), and E ×_Z E = (X ×_Y X) ×_Y Z, so that the second covering hypothesis can be
   phrased without E ×_Z E: "the sieve on X ×_Y X of arrows g with g ≫ p1 = g ≫ p2 or with
   g ≫ (p1 ≫ f) factoring through j is J-covering". This is the form in the draft
   (`Sieve.eqOrFactorsThru`); it is implied by the README hypothesis and is the better statement.
2. The hypothesis "{f, j} is J-covering" is not needed for the correspondence between descent
   data and triples. It is needed only for full faithfulness of `toDescentData` in the final
   "iff".
3. In the application (G5) the hypotheses hold in C_p for the v-topology: {f, j} and
   {X -> X ×_S X, E ×_Z E -> X ×_S X} are finite jointly surjective families of universally closed
   maps (S1(e)); all objects are in C_p because Bl_I(Spec R) is Noetherian. C1 is applied over
   non-affine opens U of Spec R as well; nothing in C1 is affine.

CORRECTED: (none) Precise form of the conclusion, for the formalizer: with H : IsPullback a b f j,
hP : IsPullback p1 p2 f f and the covering hypothesis,
(1) for M in F(X), N in F(Z), phi : a^*M ≅ b^*N there is a descent datum `ofSquare M N phi` for
`pairArrows f j` with objects M, N and X-Z transition over E equal to phi;
(2) for descent data D, D' and morphisms s_X : D.obj left -> D'.obj left,
s_Z : D.obj right -> D'.obj right, compatibility with the X-Z transition over E alone implies
that (s_X, s_Z) is a morphism of descent data;
(3) hence every D is isomorphic to `ofSquare` of its triple, and if {f, j} is J-covering then
`F.IsStackFor {f, j}` iff for every triple there are P in F(Y), alpha : f^*P ≅ M, beta : j^*P ≅ N
with a^*alpha ≫ phi = (canonical a^*f^*P ≅ b^*j^*P) ≫ b^*beta.

PROOF: Write x, x_i for maps T -> X and z for maps T -> Z over Y; a pair (x, z) over Y is a map
(x, z) : T -> E. "Agree" always means after the canonical isomorphisms of the pseudofunctor;
equalities of local morphisms are checked with `IsPrestack.pullHom_ext` on a covering sieve.

Construction of the datum of a triple.
- Z-Z: for z, z' over Y, z = z' (j mono); transition = identity.
- X-Z: for (x, z): the pullback of phi along (x, z) : T -> E. Z-X: the pullback of phi^{-1}.
- X-X: for (x1, x2) : T -> X ×_Y X. Let S(x1, x2) be the pullback along (x1, x2) of the covering
  sieve: arrows r : T' -> T with x1 r = x2 r, or with a z : T' -> Z over Y. On such r define
  m(r) = identity in the first case, and m(r) = (x1 r, z)^*phi ≫ (x2 r, z)^*phi^{-1} in the
  second. Well defined: z is unique (j mono); if both cases hold, the second expression is
  u^*(phi ≫ phi^{-1}) = identity with u = (x1 r, z). The family m is compatible with further
  pullback. F is a J-prestack and S(x1, x2) is J-covering, so m glues to a unique
  phi_XX(x1, x2) : x1^*M -> x2^*M (`IsPrestack.glue` / `IsPrestackFor.existsUnique_map_eq`).
  By uniqueness phi_XX is compatible with pullback in T.

Axioms.
- `pullHom_hom`: by construction and uniqueness of gluing.
- `hom_self` on X: S(x, x) is the maximal sieve and m = identity. On Z: trivial.
- `hom_comp`, by cases on the three indices. With two or three Z's: all transitions involved are
  identities, phi or phi^{-1} pulled back along the same map to E; the identities reduce to
  phi ≫ phi^{-1} = id and phi^{-1} ≫ phi = id.
  X,X,Z with (x1, x2, z): both (x1, z) and (x2, z) are maps to E, so the identity of T lies in
  S(x1, x2) (second case) and phi_XX(x1, x2) = (x1, z)^*phi ≫ (x2, z)^*phi^{-1}; composing with
  the X-Z transition (x2, z)^*phi gives (x1, z)^*phi. The cases X,Z,X and Z,X,X are the same
  computation.
  X,X,X with (x1, x2, x3): check phi_XX(x1,x2) ≫ phi_XX(x2,x3) = phi_XX(x1,x3) on the sieve
  S(x1, x2) ∩ S(x2, x3), which is J-covering (pullback stability and intersection). On an arrow r
  of it there are four cases. x1 r = x2 r = x3 r: all three are identities. x1 r = x2 r and
  z exists: the first factor is the identity, and the other two are both
  (x2 r, z)^*phi ≫ (x3 r, z)^*phi^{-1}. Symmetric case likewise. z exists for both pairs: it is
  the same z (j mono), and (x1,z)^*phi ≫ (x2,z)^*phi^{-1} ≫ (x2,z)^*phi ≫ (x3,z)^*phi^{-1} equals
  (x1,z)^*phi ≫ (x3,z)^*phi^{-1}.

Morphisms. Let D, D' be descent data and (s_X, s_Z) compatible with the X-Z transitions over E.
Then compatible with X-Z over every T (pull back along T -> E), with Z-X (invert), with Z-Z
(identities), and with X-X: for (x1, x2), check on S(x1, x2). On r with x1 r = x2 r both
transitions are identities (`hom_self`). On r with z: by `hom_comp` each X-X transition is the
composite of an X-Z and a Z-X transition, for which compatibility is known. So the forgetful
functor from DD(pairArrows f j) to triples is fully faithful, and it is essentially surjective by
the construction; (3) follows, using `isStackFor_ofArrows_iff` and, for full faithfulness of
`toDescentData`, that {f, j} is J-covering and F is a J-prestack.

Status of the draft Square.lean: its statements `ofSquare`, `ofSquare_hom_left_right`,
`comm_of_isPullback_of_square` are the right ones for (1) and (2). Statement (3) (the "iff" with
`IsStackFor`) is not yet in the file and G5 needs it.

---

## C2 — correct

True, including the degenerate case of an empty v (then the empty sieve covers S, all Hom sets
of F over objects over S are singletons, and every descent datum is effective). It is the
single-datum version of `IsStackFor.of_pullback'`, and G5 needs exactly this version: the open
neighbourhood U of V(I) produced by G4 depends on the triple, so "all descent data over U are
effective" is not available.

The draft generalizes usefully: instead of the base change of f to V_a it allows any J-covering
family g_a of V_a with maps p_a to the X_i over v_a, and then needs no hypothesis on f at all
(not even that f is covering). That statement is also true; the README statement is its special
case g_a = base change of f, where "f is J-covering" is used only to make g_a covering.

CORRECTED: (none)

PROOF: Data: F a J-prestack; v_a : V_a -> S J-covering and effective for F; for each a a
J-covering family g_{aj} : W_{aj} -> V_a with p_{aj} : W_{aj} -> X_{alpha(a,j)} such that
p_{aj} ≫ f = g_{aj} ≫ v_a; D in DD(f); for each a an object P_a in F(V_a) and an isomorphism
e_a : toDescentData(g_a)(P_a) ≅ D|_a, where D|_a = `pullFunctor` of D in DD(g_a).

Step 1 (transitions). Let Y have maps y1 : Y -> V_{a1}, y2 : Y -> V_{a2} over S. The arrows
r : T -> Y such that y1 r lifts to some c1 : T -> W_{a1 j1} and y2 r to some c2 : T -> W_{a2 j2}
form a J-covering sieve (intersection of two pulled-back covering sieves). On such r define
loc(r) : (y1 r)^*P_{a1} -> (y2 r)^*P_{a2} as c1^*(e_{a1})_{j1}, then the transition of D between
p c1 and p c2 over T, then c2^*(e_{a2})_{j2}^{-1}. It does not depend on c1 (and likewise c2):
for two lifts c1, c1', the fact that e_{a1} is a morphism of descent data for g_{a1}, applied to
(c1, c1') over T, says c1^*e ≫ D(p c1, p c1') = (canonical) ≫ c1'^*e, and `hom_comp` of D
absorbs D(p c1, p c1'). It is compatible with pullback. Glue (F is a J-prestack) to
psi(y1, y2) : y1^*P_{a1} -> y2^*P_{a2}.
Step 2 (descent datum for v). psi satisfies `pullHom_hom` by uniqueness of gluing; `hom_self`
because for y1 = y2 one may take c1 = c2 and D(pc, pc) = id; `hom_comp` by checking on the
intersection of three covering sieves, where it is `hom_comp` of D. So (P_a, psi) is in DD(v).
Step 3. v is effective: there are N in F(S) and beta : toDescentData(v)(N) ≅ (P_a, psi).
Step 4 (comparison with D). The family h = (g_{aj} ≫ v_a)_{(a,j)} is J-covering (composition of
coverings, `GrothendieckTopology.bindOfArrows`), and h maps to f by the p_{aj}. Restriction of
descent data from f to h is fully faithful for a J-prestack when h is covering (Mathlib
`DescentData.fullyFaithfulPullFunctor`). So it suffices to give an isomorphism in DD(h) between
the restrictions of toDescentData(f)(N) and of D. Its (a, j) component is
(g_{aj} ≫ v_a)^*N ≅ g_{aj}^* v_a^* N ≅ g_{aj}^* P_a ≅ p_{aj}^* D_{alpha(a,j)}, using beta_a and
(e_a)_j. Compatibility with the transitions over T with lifts c1, c2 is the defining property of
psi from Step 1 together with the fact that beta is a morphism of descent data for v.
In the pullback form (README), g_a = (X_i ×_S V_a -> V_a)_i, covering by pullback stability.

Status of the draft LocalEssImage.lean: `essImage_toDescentData_of_pullFunctor` and
`essImage_toDescentData_of_pullback` are the right statements.

---

## C3 — WRONG as stated for IsStackFor; correct for IsPrestackFor; fixable

README: "Let q : D ⥤ C preserve the pullbacks of a family f in D. If F has IsPrestackFor,
respectively IsStackFor, for q ∘ f, then q.op.toPseudofunctor.comp F has it for f."
units.md adds the claim of an equivalence of categories of descent data under the same
hypothesis. With only the pullbacks X_i ×_S X_j preserved, the IsPrestackFor half is true, the
IsStackFor half and the equivalence are false.

Reason. Mathlib's `DescentData` imposes the cocycle condition over every object with three maps
to the family. For the restricted pseudofunctor G = q^*F these objects are objects of D. If D has
no object playing the role of the triple overlap, a G-descent datum satisfies no genuine cocycle
condition, while an F-descent datum for q ∘ f does.

Counterexample. C = finite sets, F(T) = T-indexed families of finite dimensional Q-vector
spaces. X = {1, 2, 3}, S = a point, P = X × X. D = the (non-full) subcategory of C with objects
S, X, P and morphisms: identities, X -> S, P -> S, the projections p1, p2 : P -> X, the diagonal
Δ : X -> P, and the four endomorphisms (p_a, p_b) of P (identity, swap, Δp1, Δp2). This set is
closed under composition. q = the inclusion. P is the pullback of X -> S <- X in D (Hom(X, P) =
{Δ} matches {(id, id)}; Hom(P, P) has four elements matching the four pairs; Hom(S, -) is empty
on X and P), and q preserves it. F is effective for {X -> S} in C (classical). A G-descent datum
for {X -> S} is: spaces M_1, M_2, M_3 and isomorphisms psi_xy : M_x -> M_y with psi_xx = id and
psi_yx = psi_xy^{-1} (the only objects of D over X are X and P, and the only triples of maps
P -> X involve two indices), with NO relation psi_xy psi_yz = psi_xz for distinct x, y, z. Take
M_x = Q, psi_12 = psi_23 = 1, psi_13 = 2. It is not isomorphic to the datum of any object of
G(S) = F(S), because those satisfy the cocycle relation and the relation is invariant under
isomorphism. So G.IsStackFor {X -> S} fails although F.IsStackFor (q ∘ {X -> S}) holds.

CORRECTED: Let q : D ⥤ C, F a pseudofunctor on C, f a family in D over S.
(a) There is always a functor Res : DD_F(q ∘ f) ⥤ DD_G(f) (keep the objects; keep the
transitions over objects q(Y)), faithful, with toDescentData_F ⋙ Res ≅ toDescentData_G.
(b) If the pullbacks X_i ×_S X_j exist in D and q preserves them, Res is fully faithful; hence
F.IsPrestackFor (q ∘ f) implies G.IsPrestackFor f, and conversely.
(c) If moreover for all i, j, k there is an object of D through whose image every triple of maps
Z -> q(X_i), q(X_j), q(X_k) over q(S) factors (for instance D has pullbacks and q preserves
them: take (X_i ×_S X_j) ×_{X_j} (X_j ×_S X_k)), then Res is an equivalence; hence
G.IsStackFor f iff F.IsStackFor (q ∘ f).
The draft CompFunctor.lean assumes `[HasPullbacks D] [PreservesLimitsOfShape WalkingCospan q]`,
states (c) as an iff for families and for presieves, and explains the triple overlap in its
implementation notes. That is the right statement. It is what the application has: C_p has
pullbacks and Perf preserves all of them (S2.1, S2.2).

PROOF: (a) A datum E for F and q ∘ f gives transitions E.hom (q r) (q f1) (q f2) for Y in D;
the axioms are instances of those of E, using `pullHom_toPseudofunctor_comp` (pullHom for G along
g is pullHom for F along q g). Morphisms have the same components, so Res is faithful.
(b) Let E1, E2 be data for F and s a morphism Res E1 -> Res E2. For Z in C with
g1 : Z -> q X_i, g2 : Z -> q X_j over q S, factor (g1, g2) through u : Z -> q(X_i ×_S X_j)
(preserved pullback). The transitions of E1, E2 over Z are the pullbacks along u of those over
q(X_i ×_S X_j) (`pullHom_hom`), where s is compatible; pull the commutative square back along u.
(c) Given a datum E for G, define the transition over Z as the pullback along u of E's
transition over X_i ×_S X_j. It equals the pullback, along any v : Z -> q W with W in D over
X_i and X_j, of E's transition over W (`pullHom_hom` of E for W -> X_i ×_S X_j). `pullHom_hom`:
functoriality of pullHom. `hom_self`: take W = X_i with identity maps. `hom_comp`: factor the
three maps through q of the triple overlap W and pull back `hom_comp` of E over W. This inverse
to Res is strictly inverse on objects up to identity-component isomorphisms.

---

## P1 — correct

Both ring statements are true, and for v-covers the converse holds too (`map g` is a v-cover iff
g is). Two errors in the sketch of units.md, both already avoided in the draft ColimitFlat.lean.

1. v-covers: "Then `.comp` and `.of_comp`" does not work. From the square
   map(g) ∘ of_A = of_B ∘ g one gets that map(g) ∘ of_A is a v-cover; `IsVCover.of_comp` cancels
   the SECOND factor and yields only that of_A is a v-cover. What is needed is cancellation of
   the first factor, which is false in general and true here because of_A is p-radical: ring maps
   from a p-radical extension of A to a domain with p = 0 are determined by their restriction to
   A (p^n-th powers are injective in a reduced ring of characteristic p).
2. Flatness: the base change/colimit description in the sketch is correct but heavy. The
   equational criterion gives a direct proof.

Scheme statements ("Deduce the statements for f.perfection"): flatness follows by locality. For
v-surjective families the deduction is NOT formal from the ring statement (v-surjectivity of a
family is not obviously local on source and target); a proof is given below. It is not needed on
the critical path: M3 uses only the ring statement, E1 only flatness and surjectivity.

CORRECTED: (statement unchanged) Add the two lemmas the proof needs:
`IsPRadical.comp_injective_of_isDomain` and `IsVCover.of_comp_isPRadical`
(i : A -> A' p-radical, p = 0 in A', (g ∘ i).IsVCover implies g.IsVCover).

PROOF: Notation: [x]_n is the class of x in the n-th copy of A in A_perf = colim(A -> A -> ..),
so [x]_n = [x^{p^k}]_{n+k}, of_A = [-]_0, and [x]_n = [y]_n iff x^{p^k} = y^{p^k} for some k.

Flat. Let g : A -> B be flat. By the equational criterion
(`Module.Flat.of_forall_isTrivialRelation`) take a relation sum_i f_i x_i = 0 in B_perf with
f_i in A_perf, x_i in B_perf, finitely many. Choose n with f_i = [u_i]_n, x_i = [v_i]_n. Then
[sum g(u_i) v_i]_n = 0, so (sum g(u_i) v_i)^{p^k} = sum g(u_i^{p^k}) v_i^{p^k} = 0 in B for some
k (Frobenius is additive). This is a relation in B over A; B is flat, so there are y_j in B and
a_ij in A with v_i^{p^k} = sum_j g(a_ij) y_j and sum_i u_i^{p^k} a_ij = 0 for all j. Read in the
(n+k)-th copies: x_i = [v_i^{p^k}]_{n+k} = sum_j map(g)([a_ij]_{n+k}) [y_j]_{n+k}, and
sum_i f_i [a_ij]_{n+k} = [sum_i u_i^{p^k} a_ij]_{n+k} = 0. So the relation is trivial.

v-cover. of_A is integral and a homeomorphism on spectra (`IsPRadical.isIntegral`,
`IsPRadical.isHomeomorph_comap`), hence a v-cover (`of_isIntegral_of_comap_surjective`); same
for of_B. If g is a v-cover then of_B ∘ g = map(g) ∘ of_A is a v-cover. Let phi : A_perf -> V be
a test map. Lift phi ∘ of_A along map(g) ∘ of_A: W, e, psi : B_perf -> W with
psi ∘ map(g) ∘ of_A = e ∘ phi ∘ of_A. Both psi ∘ map(g) and e ∘ phi are ring maps from A_perf to
the domain W, in which p = 0 (p = 0 in A_perf and e ∘ phi is a ring map), and they agree on A.
For z in A_perf, z^{p^n} is in the image of A, so their values at z have equal p^n-th powers and
are equal. Hence psi ∘ map(g) = e ∘ phi. Conversely, if map(g) is a v-cover then
map(g) ∘ of_A = of_B ∘ g is, and `of_comp` gives that g is.

Schemes, flat. Flatness is local on source and target. For affine opens W ⊆ X, U ⊆ Y with
f(W) ⊆ U, the perfection of W -> U is Spec of `ColimitPerfection.map`
(`isPullback_perfection_app` applied to the morphism W -> U of affine schemes, whose preimage of
the top open is affine), and the perfections of W -> X, U -> Y are open immersions onto the
preimages of W, U. Apply the ring statement.

Schemes, v-surjective families (optional). Let (f_i : X_i -> Y) be v-surjective in
characteristic p. Given g : Spec V -> Y_perf, by S1(b) there are i and t ⤳ t' in
X_i ×_Y Spec V over the generic and closed point. The canonical map
X_{i,perf} ×_{Y_perf} Spec V -> X_i ×_Y Spec V is a base change of
X_{i,perf} -> X_i ×_Y Y_perf, a universal homeomorphism
(`isUniversalHomeomorphism_perfectionToPullback`), hence a homeomorphism over Spec V. Lift t ⤳ t'
through it and apply S1(b) again. (Alternative: replace W by its perfection, which is again a
valuation domain; this needs an extra lemma.)

---

## Assembly of the cluster — correct after the corrections above

Dependency check (shapes of statements, not only names).

- M1 -> M2: M1 delivers `Algebra.IsIntegral A E`, surjectivity of `comap (algebraMap A E)` and
  injectivity of g ↦ g ∘ algebraMap A E on ring maps to fields in Type u: the three clauses of
  `IsUniversalHomeomorphism.SpecMap_iff`. 0.1 (`bijective_of_perfectRing`) then needs A perfect
  with p = 0 and E reduced. Fits.
- M2, P1 (v-cover half, rings), C3(b), S2, S3(a), V0 -> M3. No use of S3(b), of any stack
  statement beyond Zariski, or of blowups: no circularity with stages 2-4.
- M3 delivers the instance `F_p.IsPrestack vTopology`, which is the standing hypothesis of C1,
  C2, `IsStackFor.comp`, `IsStackFor.of_pullback`, `IsStackFor.of_le'` (T6), S3(b), and L2b(i).
- S1 -> S2 -> S3. S2.5 delivers every covering used later: affine v-covers (T6, L3), finite flat
  families (E1, T6 case 2), closed pairs (E2, T6 case 1), {Bl_I, V(I)} and the cover of
  X ×_S X (G5, C1). The last two need the family form of "universally closed" (S1, point 1).
- C1 + C2 -> G5: C1 turns effectivity for {Bl_I(S) -> S, V(I) -> S} into "every triple comes from
  S"; C2 localizes one triple over the Zariski cover {U, S \ V(I)} of S = Spec R, both in C_p as
  R is Noetherian; over S \ V(I) the family has a section, so its sieve is maximal
  (`isStackFor_top`). C1 is needed again over U, which is not affine; C1 has no affineness
  hypothesis.
- S3(b) + L3 -> the final theorem: Zariski stack (M3, step 1) and effectivity for all affine
  v-covers in C_p (L3) give `F_p.IsStack vTopology`.
- E1 needs from this cluster: P1 (flat, schemes), C3(c), S2.2. Delivered. E1 does not need
  "locally finitely presented": flat, finite and jointly surjective already give an fpqc covering
  after Perf.

The remark of the previous referee (referee.md, assembly item 4) that S3 must also obtain "F of a
finite disjoint union is the product" is subsumed: `IsPrestackFor.comp` / `IsStackFor.comp` with
the Zariski covering of ⊔ X_k by its summands does this without any explicit product
decomposition, and the same argument covers the empty family.

Corrections to carry out, in order of severity.

1. C3 (README and units.md): the hypothesis "q preserves the pullbacks of the family" does not
   imply the IsStackFor transfer nor the equivalence of descent data; see the counterexample.
   Require triple overlaps (D has pullbacks, q preserves pullbacks). The draft already does.
2. S3: run the prestack half with the Zariski topology of C_p and the `IsPrestackFor.*` lemmas;
   do not treat the empty family separately but make sure it is not excluded; transport along
   `isoSpec` on the base by `of_pullback'` (step 0).
3. S2: define the Zariski topology of C_p with opens that lie in C_p; export S2.1-S2.6. Perf must
   be shown to preserve all pullbacks of C_p, not only those of a given family (C3).
4. S1: state the universally closed case for jointly surjective families; do not derive closed
   immersion families from the coproduct by `of_refinement`.
5. P1: replace `.of_comp` in the v-cover half by cancellation of a p-radical first factor. The
   scheme statement for v-surjective families needs the homeomorphism argument (or drop it; the
   critical path does not use it).
6. M3: prove the affine key lemma objectwise for finite locally free M, N; `qcohPseudofunctor`
   is not a v-prestack, so there is nothing to restrict from. Use M2(c) with P = module of N.
7. M2: state for flat P; keep "B reduced".
8. C1: add the final "iff" with `IsStackFor` (statement (3)) to the file; G5 consumes it.

Not checked here: V0, E1, E2, D, G1-G5 (see referee-blowups.md if present), T1-T6 and L1-L3
(referee.md). Draft files named above were read for their statements only; the commit message of
ce8d22aaf says Square, LocalEssImage, CompFunctor, VSurjective and ColimitFlat do not build yet,
and this report says nothing about their Lean proofs.
