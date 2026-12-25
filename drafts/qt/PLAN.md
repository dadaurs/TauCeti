# Infinity-categorical background for Bhatt-Scholze (1507.06490): survey and plan

Session of 24 December 2026. Sources: `../roadmap/paper/bs17.txt`; quantum-topology at 4934c65
(`repo/`, called QT below); Tau Ceti `refs/upstream/main` f55e3bd6b47 (called main); branch
bs17/vdescent-sync (it merged that main during the session; before that it was 9691 files behind). Nothing in
/home/user/TauCeti was changed. Revised on 24 December after a referee report; section 7 answers it point by point.
"Main" was checked again for this revision: f55e3bd6b47 is still its head. Roadmap texts are those of
TauCetiRoadmap main, fetched on 24 December (`eds_main.md`, `rm_*.md`).

## 0. Conclusions

1. **The library helps less than the decision to rely on it suggests.** Nothing in QT proves a theorem of the paper, and it
   has no descendability and no h- or v-descent. The core of section 11 (D1-D8 and C1-C7, about 7k-11k lines) must be
   written new with or without it. What is worth taking is *relative localization* (unit I2, 3.0k-3.8k lines), the
   fibration property of the relative nerve (part of I1) and, if wanted, the localization theorem for
   the dg nerve (I3b). Existence of coCartesian transport, first on the old port list, needs no port: it was
   proved for this revision from main's lemmas in 127 lines (`qt/i0/Exist.lean`, no `sorry`, standard axioms).
2. **QT's derived geometry is not usable.** The larger part (flat descent of modules, `QCoh`, schemes as derived stacks,
   étale lifting, base change: 26 of 28 statement files) assumes `[Field k] [CharZero k]` and commutative dg algebras. A second
   part works over any commutative ring k with simplicial commutative algebras: the symmetric monoidal family of
   modules (`isCoCartesianFamily_simplicialModuleFamilyProj`), `Prestack.QC` as a limit over affines, and the integral
   transforms of Ben-Zvi, Francis and Nadler; I found no flat or h-descent there. General and good are the pure
   infinity-category theory (`Canon/InfinityCat`, `Canon/InfinityFoundations`) and the symmetric monoidal family of
   derived categories of quasi-coherent complexes on schemes over any base (`exists_isDerivedQCohFamily`).
3. **Section 11 over an affine base has a faithful form without infinity-categories**, because descendability of index
   <= m is a statement about one morphism in the tensor triangulated category D(A), and because Čech nerves of
   perfect rings are discrete (Tor vanishing, in main). For an h-cover of an affine scheme one may refine the source
   to an affine scheme, and then 11.25 and 11.27 are statements about ring maps A -> B; no multiplication on RGamma(X, O),
   no monoidal D(O_X) and no derived scheme is needed (units D6-D8). This part needs no port and comes first.
4. **Compiling QT on our toolchain is cheap; adapting it to Tau Ceti is the cost.** A pilot of 20 files / 3762 lines
   needed 3 repairs. A second one, the full closure of a real theorem (302 files, 58.6k lines), compiles, with standard
   axioms, after 8 mechanical rewriting rules and about a dozen hand repairs in relevant files.
5. **File closures overstate by a factor of about 7**: the theorem of the second pilot uses 8065 of 58862 lines (exact
   count in the Lean environment), of which about 3500 are, judged by topic, already covered by main.
6. **Main is building the same thing.** The weighted (= relative) nerve of a diagram with its base change and fibres landed on
   23 December, `nerveToWeightedNerve` on 24 December, `localizationDiagram` on 23 December. The next natural steps there are those of
   I1 and I2. Search main again on the day each of these units starts.
7. **Relative localization is a special case of the roadmap target** *derivedFamily*, not the target: it is over nerves of
   ordinary categories and needs transition functors that preserve the weak equivalences. For A |-> D(A) this
   holds after restriction to K-flat complexes.
8. **Do not port for sections 5 and 12**: QT has definitions of K-theory but no K-theory theorem (no dévissage, localization,
   additivity, K_0/K_1), and group completion only as a universal property without existence. The only proved item is
   Segal's theorem for Gamma-spaces. The 1-truncated form (Picard groupoids, determinant functors) is what the paper uses.
9. **Two results have no roadmap target on TauCetiRoadmap main**: 11.26 ("if") and 11.28. They are in the
   draft PerfectSchemeVDescent (§§4.3, 4.4), which is not on main (HTTP 404 on 24 December). Pull requests cannot
   cite it before it is merged.

Abbreviations: EDS = roadmap EnhancedDerivedSheaves, PSVD = draft roadmap PerfectSchemeVDescent (not merged), ATD =
ArcTopologyAndDescent, CC2 = CrystallineCohomologyPartII, KTLD =
KTheoryLowDegrees, SKO = SchemeKTheoryOperations, SHK = StableHomotopyKTheory, BFG =
BordismFormalGroups. Forms: **H** = in the homotopy category D(-); **C** = classical derived
categories of complexes or of modules over a cosimplicial ring; **1T** = groupoids, 1-truncated;
**inf** = needs infinity-categories to be stated as in the paper.

## 1. What the paper needs, result by result

### Section 2

| Result | Background in the paper | Form taken here |
|---|---|---|
| 2.8 (h-sheaves of sets) | none | on the branch in the form of generating covers (`Sites/VTopology/BlowupSquare`, `GluingEquivalence`) |
| 2.9 (h-sheaf criterion) | presheaves of spaces; the paper says that prestacks suffice for most of the sequel | three uses, three forms. (a) Prestacks: done on the branch for v-covers of finite type of Noetherian rings, `QCQSCharPScheme.isStackFor_singleton_specMap_of_isNoetherianRing_of_finiteType` (`Descent/NoetherianInduction`), with `isStackFor_ofArrows_of_conePullback` for limits; this is what 4.1 uses. (b) D_qc in 11.12, 11.2 and 11.28: not needed, descendability of a v-cover gives module descent directly (D7, D8, C2), and 11.28 needs one triangle (C6). (c) RGamma(-, WO)[1/F] in 11.41: a form for functors with values in bounded below complexes, unit S4a |
| 2.10 (universal F-descent) | limits in an infinity-category | for pseudofunctors: `Pseudofunctor.IsStackFor.of_pullback'` and its users; for complexes: in S4a; for D_qc on affines not needed, because composition and cancellation hold already for descendability (D1, D3) |
| 2.12 (v = limit of h) | none | main `Limits/Affine/VCover`, branch `Limits/Affine/VCover/Presentation`, `RingHom/VCover/Stage` |

### Section 11

| Result | Background in the paper | Form without it | Same statement? |
|---|---|---|---|
| 11.2 (1), D_qc is an h-sheaf | limit of D(X^n) in Cat_inf | A -> B a perfectly finitely presented v-cover of perfect rings: D(A) -> D_cart(B^{(x).+1}) is an equivalence, D_cart = complexes of modules over the cosimplicial ring with Cartesian cohomology (C) | the homotopy category of the paper's statement for affine X and Y. Non-affine X or Y: optional unit C8. The "sheaf of spaces" itself: inf |
| 11.2 (2), Perf | the same, truncated mapping spaces, hypercompleteness | C for v-covers of perfect rings, with a new argument that avoids colimits of categories (C4a) ; a = b = 0 is Theorem 4.1, done on the branch as a stack | affine v-covers: yes as in (1). Hypercovers: full faithfulness yes, effectivity open (C4d) |
| 11.2 (2), Perf(W_n(X)) | the paper: "easy to deduce" | C, the same argument with W_n(A) -> W_n(B), which is descendable because p is nilpotent (C4b) | as above |
| 11.2 (2), Perf(W(X)), Perf(W(X) on X) | limit over n | H/C: a perfect complex over W(A) is a compatible system of perfect complexes over W_n(A); support is detected on the cover (C4c). The second one is the source of the determinant in 5.7 | as above |
| 11.2 (3), D^b_qc | as (1) and 11.29, 11.30 | 11.29 is in main (`isZero_Tor_perfectClosure_mvPolynomial_quotient`), 11.30 is H | yes for 11.29, 11.30 |
| 11.2 (4), hyperdescent | infinity-topos, sheaves of E_inf-modules, 11.38 | C for affine hypercovers, following Remark 11.39 instead of 11.38 | as (1) |
| 11.6, 11.8 | simplicial commutative rings | elementary: for i >= 1 and x in N_i(A) with all faces 0, s_0(x)s_1(x) has only face d_1 = x^2, so x^2 is null | yes |
| 11.9 | derived schemes | affine form: A_perf -> pi_0(A)_perf is a weak equivalence | affine part only |
| 11.10 | homotopy colimits of simplicial rings | Tor vanishing, in main (`isZero_Tor_succ_of_perfectRing`), plus perfection commutes with pushouts | yes, as Tor statement |
| 11.12 | *derived* Čech nerve of a non-flat map | only full faithfulness (H). The terms D(X^n) are derived categories of dg or simplicial rings | no: inf, or a model with simplicial rings |
| 11.14, 11.18 | CAlg(C), Mod_A(C), Tot_n | A in the thick tensor ideal of D(A) generated by B; index: F^{(x)m} -> A is 0 in D(A). Only the morphism A -> B in D(A) enters | 11.18: yes. 11.14 (pro-constant tower): equivalent by 11.20 |
| 11.15 | Barr-Beck-Lurie, limits of categories | H for A = Rlim B^. and conservativity; C for the equivalence if B^{(x)n} is discrete | partly |
| 11.17 (2), 11.19, 11.20 (first part), 11.21 | as 11.14 | H, in any tensor triangulated category | yes |
| 11.17 (1), composition | Mod_B(C) as a second category | A -> B -> C with B -> C descendable in D(B): needs restriction D(B) -> D(A) and "B in ideal_{D(B)}(C) implies B in ideal_{D(A)}(C)" (D3). In one category only the form "1 in ideal(B), B in ideal(C) imply 1 in ideal(C)" makes sense (D1) | yes for ring maps |
| 11.20, lax monoidal functors | bar construction of relative tensor | H for base change (strong monoidal, D3). For Rf_* a general lax statement is not needed over an affine base | for base change, yes |
| 11.22 | colimits in Mod_A(C), lim^1 | H for I = N, with the telescope triangle and vanishing of lim^1 lim^1 over N x N | yes for I = N, the only case proved in the paper |
| 11.23 (1)-(3) | D_qc(X) as symmetric monoidal category | H over an affine base: (1), (2) from flat countably presented => pd <= 1, so index <= 2; (3) by I^m = 0 | affine base |
| 11.23 (4) | lax monoidal Rf_* | only over a general base Y | optional unit D10 |
| 11.25, 11.27 | algebras Rf_*O_X in D_qc(Y) | H for affine Y. If A -> C factors through an object E under A, then index(E) <= index(C). So one may refine X to an affine scheme, and A -> RGamma(X, O) has index <= that of A -> B. Then a statement about ring maps | yes for affine Y; general Y: D10 |
| 11.26 | BHL Theorem 1.10 (localizations of E_inf-rings) | "only if" is 11.25. "If": short argument in D(V), V a discrete valuation ring, plus the valuative criterion (D9) | yes |
| 11.28 | pullback of infinity-categories | full faithfulness: the triangle A -> RGamma(X_perf, O) + A_Z -> RGamma(E_perf, O) in D(A), tensored with K (C6, H). Essential surjectivity needs D_qc of the non-affine X_perf (C8) | part only; the homotopy category of a pullback is not the pullback |
| 11.29 | none | in main (`isZero_Tor_perfectClosure_mvPolynomial_quotient`) | yes |
| 11.30 | dévissage as in 2.9 | H, shorter than in the paper: K is a retract of a finite extension of the K (x) F^{(x)j} (x) B, j < m, and F has finite Tor-dimension by 11.29 (C5) | yes, for affine X; a bounded pullback to X is bounded on an affine cover |
| 11.31, 11.32 | none | in main (`RingTheory/Perfect/Projective/Dimension`) | yes |
| 11.33, 11.34 | almost mathematics, derived tensor | H, not needed later | - |
| 11.35 Kunz | none | in main (`RingTheory/RegularLocalRing/Kunz`) | yes |
| 11.36, 11.37 | Rlim of cosimplicial complexes | C (C7) | yes |
| 11.38 | infinity-topos, hypercompleteness | avoidable (11.39) | inf |
| 11.40, 11.41, 11.43, 11.45 | sheaves of spectra; Witt vectors of simplicial rings | C: RGamma(X, WO)[1/F] is a complex of abelian groups; the claims are Čech descent RGamma(Y) = Tot RGamma(X^n). W applied termwise to simplicial rings is needed for 11.45, n >= 2 | yes, as statement about complexes |

### Sections 5 and 12

| Result | Background | Form without it | Same? |
|---|---|---|---|
| 5.1, 5.2 | Picard groupoid as connective spectrum | 1T: symmetric monoidal groupoid, stack for the v-topology. Follows from `VStack/Units`, `VStack/Invertible` on the branch | yes (the paper proves it for groupoids) |
| 5.3 | K(X) of Perf(X) | 1T: determinant functor (Knudsen-Mumford) on perfect complexes with values in Pic^Z: an iso for every triangle, compatible with isos of triangles and the octahedron | universal property of tau_{<=1}K, by Deligne; without K itself |
| 5.4 | - | the sign -1 of a swap in odd rank | yes |
| 5.5, 5.6 | K-theory with supports, localization, dévissage, Beauville-Laszlo gluing for perfect complexes | only pi_0, pi_1 are used in 5.7: "every determinant functor on Perf(Z) extends uniquely to Perf(Y on Z)". The classical part (Perf(A_inf on p) = Perf(W(R) on p)) is H/C | the full equivalence of spectra: no |
| 5.7 | sheafified tau_{<=1}K, alterations | 1T: unique (up to unique iso) functorial extension of the determinant functor to Perf(W(X) on X) | yes for the 1-truncated statement; "contractible space of choices" becomes "unique up to unique isomorphism" |
| 12.1-12.3, 12.14 | none | 1T; main has `PicardGroupoid`, `pi0`, `pi1`, `projectiveDeterminant` with its exact sequence isomorphism, `KZero/Determinant` | yes |
| 12.4-12.10, 12.12, 12.13, 12.16 | E_inf-monoids, Sp_{>=0}, Omega, B, group completion | none; model form: special Gamma-spaces and Omega-spectra | inf or a model |
| 12.15 | E_inf-monoid N(C) | pi_0 is a group iff every object is invertible (`picardGroupoid_core_iff`) | yes, once N(C) is a Gamma-category |
| 12.17, 12.18 | K(R) | 1T: K_0 -> Pic x H^0(Z) and K_1 -> units are isos for local rings; or: the Picard groupoid Pic^Z is the stackification of the universal one | yes on pi_0, pi_1 |

Section 5 is needed in the paper only for Theorem 5.7; section 6 gives the same line bundle without
K-theory, and KTLD 14.1-14.5, SKO 3.8/4.11 and SHK 4.25-4.26, 5.19 already own the K-theoretic form.

### Section 10

10.1 (line bundle), 10.2, 10.3, 10.5: 1T and coherent cohomology; no K-theory if the line bundle of
section 6 is used. 10.4 (Steinberg extension and tame symbol) uses maps of E_1-groups SL_n(K) ->
BK_2(K); such maps are central extensions, so the statement is one about groups, and PSVD 4.2 gives a
computation by hand: no spectra needed.

## 2. What QT has (all "proved" ones: `foo_proved`, checked here only by reading and, where said, by compiling)

"file" = import closure of the proof; "used" = my estimate of declarations really used (name matching;
the exact count for one theorem was 0.67 of the estimate).

| Notion | Declarations (`InfinityCat` or `InfinityFoundations`) | file: files/lines | used: lines | Main |
|---|---|---|---|---|
| Stable, triangulated ho(C), Ind, spectra | `SSet.IsStableCategory`, `stableCategories_and_spectra`, `spectra`, `omegaInfinity` | 1771 / 347k | 99k | `SSet.IsStable`, suspension, cofibre squares, composite cofibre; no triangulated structure, no spectra as quasicategory |
| Presentable, adjoint functor theorem, Pr^L, Pr^R, tensor | `IsPresentable`, `presentableCategories_and_localisation`, `adjointFunctorTheorem`, `exists_prL_op_equivalence_prR`, `presentableCategories_tensorProduct` | 1609/315k, 1021/205k, 1329/260k, 1739/339k | -, 42k, 72k, 100k | nothing |
| Kan extension, cofinality, Yoneda | `kanExtensions_and_cofinality`, `yoneda_and_presheaves` | 827/170k, 1405/281k | 40k, - | `Final`, `RightKanExtension`, `RightFibration/Yoneda` |
| (Un)straightening | `exists_coCartesianStraightening`, `exists_straightening_leftFibrations` | 516/109k, 365/71k | 27k, 16k | nothing |
| Limits and colimits in Cat_inf, Spaces | `catInfty_limits_and_colimits` | 1283/261k | 58k | `catInfty`, `spaces` as quasicategories; `coCartesianSections` as definition |
| Symmetric monoidal, operads, algebras | `IsSymmetricMonoidal`, `operadAlgebras`, `IsLeftTensored` | definitions, 14-160 files | - | `SymmetricMonoidal`, `InfinityOperad`, `commAlgebras`, `LeftTensored`, `leftModules` (definitions, as good) |
| Commutative algebras and modules, base change | `commutativeModules_isCoCartesianFamily`, `algebras_and_modules_are_presentable` | 1219/255k, 1632/330k | 66k, 87k | nothing |
| Barr-Beck-Lurie, monadic and comonadic | `barrBeckLurie` | 1148/236k | 55k | nothing |
| Descent by adjointability (HA 4.7.5.2-3), both variances | `beckChevalleyDescent` (`Proofs/Right` is the one for descent) | 812/166k | 39k (right half 31k) | nothing |
| Derived infinity-category, localization, t-structure | `derivedInfinityCategory_localization_and_tStructure` (any Grothendieck abelian category) | 1404/284k; the localization clause alone (`exists_isLocalization_derivedInfinityCategory`): 356/73k | 74k; clause alone 12.6k, of which 3.1k about dg nerves and rectification | `dgNerve` of K-injectives stable (`DGNerve/ConeSquare/KInjective`); no localization theorem |
| Localization of a family (Hinich) | `RelativeLocalization.exists_localization_over_large_baseChange` | 302/58.9k | 12k, **exactly 8065** | `localization`, `localizationDiagram`, `Functor.weightedNerve`, `nerveToWeightedNerve`; not the family |
| D(X)^(x) for schemes over S, any characteristic | `Scheme.exists_isDerivedQCohFamily`, `exists_isDerivedQCohFamily_symMon`, `IsDerivedQCohFamily.exists_isLocalization_quasicoherentComplexes` | 636/132k | 26k | D(O_X), derived tensor, internal Hom, DQCoh, affine comparison, all in homotopy categories |
| Stable presentable = Sp-modules | `stablePresentableCategories_spectrumModules` | 1933/379k | 113k | nothing |
| Modules over simplicial commutative k-algebras, any commutative ring k | `simplicialModuleFamily`, `isCoCartesianFamily_simplicialModuleFamilyProj`, `Prestack.QC`, `isStableCategory_qc`, `exists_descendedModuleFamily` (descends to animated algebras) | 870/179k | 38k | nothing |
| Derived geometry by dg algebras | `modules_satisfy_flatDescent`, `qcoh_is_limit_over_points`, `classical_schemes_embed`, `schemes_and_quotient_stacks_are_perfect` | 2082/416k to 4507/858k | 105k and more | - ; **characteristic 0 only, unusable here** |
| Segal's theorem | `CobordismProgram.Segal.isWeakEquivalence_adjointStructureMap` (grouplike special Gamma-space => Omega-spectrum), `isWeakEquivalence_assembly` (connective Omega-spectrum => assembly is a level equivalence) | 485/110k, 581/131k | 16k, 29k | symmetric spectra, `OmegaSpectrum`, `EilenbergMacLane`; no Gamma-spaces |
| Group completion | `SSet.IsGroupCompletion`, structure `SSet.GroupCompletion` | 70/14k | - | nothing; **no existence theorem in QT either** |
| K-theory | `Ring.kTheory` (symmetric spectrum, `R : Type`), `WaldhausenQCat`, `theories` | 98/21k, 215/38k | - | K_0 of rings; **no theorem in QT** |
| Descendability, h- or v-descent, thick tensor ideals, perfect simplicial rings, Witt cohomology | none found in the ~9000 files read into the clone, nor by file name | - | - | thick tensor ideals (triangulated) |

Critical reading of the definitions relied on:

- `IsCoCartesianEdge` is the horn-filling form, main's `Edge.IsCoCartesian` the slice form. Main has both directions:
  `Edge.IsCoCartesian.exists_lift_horn_zero` and `Edge.isCoCartesian_of_hornFilling_zero`
  (`Quasicategory/Cartesian/HornCriterion`). Nothing has to be ported for this comparison.
- `Export.relativeNerve` indexes the family of a simplex by all maps [k] -> [n]; main's `Functor.weightedNerve` by the
  front faces 0..j. The two are isomorphic (the value at theta is the front face at its last vertex, restricted), but QT's text cannot be
  copied. QT's own lifting argument works with the last values only (`Monadicity.Family`), which are main's `fib j`.
- `IsStableVertical p W` has a field `transport`: transition functors preserve W. This is stronger than the
  hypothesis of *derivedFamily*.
- `fibre p s` and main's `fiber p s` are both subcomplexes of the total space. `IsEquivalence` is "inverse up to
  invertible homotopy", main's `IsCategoricalEquivalence` is by functor categories; equivalent.
- `Adjunction` = unit, counit, two triangles as 2-simplices of functors: correct (Riehl-Verity), and it
  corresponds to main's `Bicategory.Adjunction` for quasicategories.
- `IsPresentable` (small colimits, locally small, kappa-compact generators under kappa-filtered colimits)
  is correct. `IsColimitCocone` uses fat cones, main joins; a comparison is needed.
- `IsLeftTensored`/algebras are over N(Delta)^op, main over `Assoc` and `LM`; the pointed-set categories
  also differ (`FinPtd`, `FinBasedSet`, `SegalGamma` in QT, `FinPointed` in main).
- `IsDerivedQCohFamily` localizes K-flat complexes with quasi-coherent *terms*, so its fibre is
  D(QCoh(X)). For X qcqs but not semi-separated and not Noetherian this can differ from the paper's
  D_qc(X). On affine and on separated quasi-compact schemes there is no difference.
- `Canon/AlgebraicTopology/Quasicategory/**` (738 files, "HT catalogue") is almost only definitions,
  tested in homotopy categories of all X^K; it drags spectra, operads and manifolds into every closure.
  Do not port from it.
- Segal's theorem is for `SSet.{0}` only, K-theory for `R : Type` only.

## 3. Closure and realism

Why the file closures are useless as a measure: definition files of the catalogue import spectra, operads,
TQFT and smooth manifolds (for example `AlgebraicTopology/Quasicategory/Stable/Ind` ->
`Stable/Spectrum`, `SimplicialSet/Smooth` -> `Geometry/Manifold/StructuredManifold/Site`), and every
infinity-categorical file imports some of them. Three measures were used: import closure (`clos.py`), name-based
reachability of declarations (`decl.py`, an estimate), and the exact set of constants used by a theorem in
the compiled environment (`exact.py`).

Combined targets (name-based estimate, before the factor of about 2/3):

| Goal | file closure | used |
|---|---|---|
| Family of derived categories (relative localization) | 302 files, 58.9k | 12.0k (exact 8.1k; about 4.0k not in main by topic: 3498 in `RelativeLocalization/`, 530 on lifting for the relative nerve) |
| + descent by right adjointable squares (`BeckChevalleyDescent/Proofs/Right`) | 830 files, 171k | 35k |
| + monoidal D(X) for schemes, both halves of descent | 949 files, 193k | 50k |
| Modules over simplicial rings + descent by right adjointable squares | 1099 files, 225k | 52k |
| + limits in Cat_inf as coCartesian sections | 1565 files, 317k | 85k |
| + Barr-Beck-Lurie, commutative modules, derived category with t-structure | 2289 files, 465k | 171k |

Judgement. (a) The whole baseline CAlg(C), Mod_A(C), Pr^L, spectra (171k lines and more) is not a realistic port for
this paper: it is about five times main's `Quasicategory` directory (129 files, 34k lines at the first
measurement, 142 files at f55e3bd6b47), every declaration would have to be restated in main's definitions, and Tau Ceti reviews one
topic per PR. (b) The first line is realistic. (c) The second is possible later: 20k-25k lines after the
factor and after removing what main has, in about 40-60 PRs; main is itself moving there (17 new
quasicategory files in 5 days, among them `Localization/Functorial`, `InfinityOperad/LeftModules`,
`Limit/PullbackEquivalence`), so it should be re-measured before starting.

Port rules: QT text is Apache 2.0, "Copyright 2026 Anthropic PBC"; follow the grh-lean practice (`git grep
-l grh-lean`): header, plus a sentence naming the source declaration. Names, namespaces (`SSet`, not
`InfinityCat`) and docstrings must be redone: the `Catalogue:`, `Convention:`, `See more:` lines are not
wanted, module system and `public section` are missing, some files set
`backward.isDefEq.respectTransparency`, and proofs are often longer than Tau Ceti's style allows. Everything needs a
roadmap target: I1 and I2 are the special case of *derivedFamily* (EDS E5:abstract.3) named in section 0, *barrBeckLurie* is
E5:abstract.5, *moduleDescent* E5:descent, E3.2 for adjoints.

## 4. Pilots

The toolchain changed during the session (coordinator's note, checked in the tree): both pilots were first
built with Lean v4.37.0 and Mathlib b19a33db, then rebuilt from scratch with the current Lean v4.38.0-rc2
and Mathlib 3b556f81. QT is on Lean and Mathlib v4.33.1.

**Pilot 1** (`qt/pilot`, order in `pilot/order.txt`, repairs in `pilot/repairs.diff`): the closure of
`Lemmas/InfinityCat/Monadicity/TopDelta`, 20 files, 3762 lines. It contains
`IsCoCartesianFibration.exists_isAssociatedFunctor` (every edge of the base of a coCartesian fibration
has an associated functor of fibres). Main has the structure `SSet.CoCartesianTransport` and its uniqueness
but no existence theorem; that gap is now closed by pilot 3 without this text.
Result: errors in 2 files only (the others compiled or waited for these); 3 repairs, one line each
(a missing import for `MonoidalClosed`, `Pi.lift_π` renamed, one `Subtype.ext` after a changed `ext`).
All 20 files compile, no `sorry`, standard axioms, about 30 s of Lean in all. v4.37 to v4.38-rc2: nothing more to repair.

**Pilot 2** (`qt/big`): the whole closure of `Lemmas/InfinityCat/RelativeLocalization/LargeFibres`, 302 files,
58570 lines. Theorem `InfinityCat.RelativeLocalization.exists_localization_over_large_baseChange`: for an opfibration
p : D -> I of ordinary categories and a class W of vertical maps stable under transport there are a
coCartesian fibration q : E -> N(I) and a localization N(D) -> E at W over N(I); strongly
cocartesian maps go to coCartesian edges, each fibre of q is the localization of the fibre of p, and
this is compatible with base change in I.
Result: compiles on both toolchains; `#print axioms` gives propext, Classical.choice, Quot.sound.
261 changed or added lines (4.5 per 1000) in 91 files; most come from 8 mechanical rules (`fixes.py`).
In the files about topological spectra, G-spaces and manifolds, which the theorem does not use,
20 files had declarations replaced by `sorry` for the measurement (list: `big/sorried_RL.txt`).

**Pilot 3** (`qt/i0/Exist.lean`, 127 lines, new, on the branch at Lean v4.38.0-rc2): `SSet.CoCartesianFibration.nonempty_coCartesianTransport`,
existence of `CoCartesianTransport p e` for every edge e of the base of a coCartesian fibration. Proof:
`exists_lift_of_forall_boundary_succ` applied to restriction Fun_S(Δ[1], X) -> Fun_S(Λ[1,0], X) and the predicate
"coCartesian"; the boundary case is `prodStdSimplex.exists_lift_unionProd_horn_zero` with m = 0, the vertices are
`exists_isCoCartesian_lift`. No `sorry`; axioms propext, Classical.choice, Quot.sound. It needs polishing before a PR; main's
`horn_one_ι_eq_const` (Λ[1, i] is the vertex i) should replace the auxiliary lemma `horn_one_zero_hom_ext`.

**Larger trial** (not completed): the closure of `BeckChevalleyDescent/Proofs/Right`, 810 files, 166k lines. With the
same rules, a few repairs by hand and `sorry` for failing declarations, 613 files / 118k lines compile on
v4.38.0-rc2; 3 files block the other 194 files. One of them, `Lemmas/InfinityCat/NerveElements` (882 lines), is the
only infinity-categorical file seen that needs real rewriting (item 5 below); the other two are about topological
simplices. So there is no exact count for the descent theorem, only the estimate of section 2.

What breaks between v4.33.1 and now:

1. `ext` on maps into a subcomplex now uses `Subcomplex.hom_ext`; a following `Subtype.ext` fails
   (most frequent). Repair: `refine NatTrans.ext (funext fun n => ?_)` first.
2. `SSet.HomotopyCategory` now exists beside `Truncated.HomotopyCategory`, so names under
   `open Truncated` change meaning; `hoFunctor.obj.equiv X` lost its explicit argument.
3. `(hoFunctor.map f).toFunctor` simplifies to `mapHomotopyCategory f`, so old `simp` proofs of
   functoriality fail; use `congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)`.
4. The closed structure of `SSet` needs `import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes`.
5. `Functor.Elements` is a structure now (all of `NerveElements` breaks); `prodOpEquiv` has one more
   explicit argument; `Codiscrete.equivFun` is gone; `Pi.lift_π`, `ULift.ext`, `if_pos` renamed or changed.
6. `stdSimplex ℝ` became `Convexity.StdSimplex` in the topological simplex (topological files only).

Repair effort: about 1 repair by hand per 1000 to 1500 lines in infinity-categorical files after the rules, each of
1 to 3 lines. So compilation is not the obstacle. The obstacle is rewriting to Tau Ceti's definitions,
naming, module system, docstrings and proof style, which touches nearly every line.

Tools left in `qt/`: `get.py` (fetches blobs in one batch: thousands of files in seconds; `git checkout` fetches
one by one), `clos.py`, `decl.py`, `exact.py`, `build.py`, `loop.sh`, `autosorry.py` (measurement only), `fixes.py`,
`verify.py`. `repo/` holds about 9000 files, 212 MB.

## 5. Units

Sizes are lines of Lean in Tau Ceti style, my estimates unless marked. "New" units use only main and the branch. All
new infinity-categorical work should be done on refs/upstream/main, one topic per PR. "Target" names the roadmap file
on TauCetiRoadmap main and the target; "pre" means that the unit is a proximate prerequisite or the shadow
in the homotopy category, not the target itself, and the PR must say so. The proofs marked (m) are mine and unrefereed.

Names: E5:descent reserves *IsDescendable* and *descendabilityIndex_le* for CAlg(C). Use other names here, for example
`TauCeti.TensorTriangulated.unitFiberPow` for F^{(x)m} -> 1 and statements about it, without a predicate `IsDescendable`.

### Track D: descendability in the derived category (new, no port)

Setting: C a braided tensor triangulated category (`Pretriangulated`, `IsTriangulated`, tensorLeft and tensorRight
triangulated). eta : 1 -> B a morphism with fibre phi : F -> 1; phi_m : F^{(x)m} -> 1. "Index <= m" means phi_m = 0. ideal(B) is
`({B}).thickTensorIdealClosure`.

| Id | Content | Needs | Target | Lines |
|---|---|---|---|---|
| D1 | cone(phi_m) is in ideal(B). Index <= m implies 1 in ideal(B); the converse if B has a multiplication with a unit law. If 1 -> C factors through 1 -> E, then index(E) <= index(C) (no multiplication: phi_E factors through phi_C); this contains 11.17 (2). If 1 in ideal(B) and B in ideal(C), then 1 in ideal(C). B in ideal(1) detects zero objects. If index <= m, every X is a retract of an object with a filtration with pieces X (x) F^{(x)j} (x) B, j < m, naturally in X | main `ThickTensor/Ideal`, `ThickPower` | EDS E5:descent *IsDescendable*, *descendabilityIndex_le* (pre) | 400-550 |
| D2 | Symmetric monoidal structure on `DerivedCategory C` for every abelian braided C whose K-flat localizer morphism is a left derivability structure (modules, sheaves of modules on a site, X.Modules): Mathlib's `LocalizedMonoidal` for the K-flat complexes. Tensor bifunctor isomorphic to `TauCeti.derivedTensor C`, unitors compatible. `(curriedTensor _).CommShift₂Int`, and tensorLeft X, tensorRight X triangulated (main has the shift isomorphisms `derivedTensorShift₁Iso`, `derivedTensorShift₂Iso` but no triangulated instance) | main `Monoidal/KFlat/**` | EDS Section 0.3 *ClassicalDerived.tensorHom* (associativity, symmetry, sign on shifts), E1.4 *derivedTensor_ordinary* | 600-900 |
| D3 | For f : A -> B of commutative rings. (a) Prove that main's `derivedExtendScalars f` is triangulated and strong monoidal, compatibly with the unit (main has neither); so index <= m is preserved. (b) ideal(B) in D(A) is the thick closure of the image of restriction D(B) -> D(A): X (x) B is the restriction of the extension of X, and each restricted N is a retract of the restriction of its extension by a triangle identity of `derivedExtendScalarsAdj`. (c) Hence for A -> B -> C: N in ideal_{D(B)}(C) implies N in ideal_{D(A)}(C), and 11.17 (1). In particular ideal_{D(A)}(C) is contained in ideal_{D(A)}(B). No lax structure on restriction is needed | D1, D2; main `ModuleCat/KFlat/BaseChange` | EDS E5:descent *moduleDescent* (permanence; pre), E2.8 *descendable_pushforward* (pre) | 400-600 |
| D4 | 11.22 for N in D(A). Tower 1 -> B_n with index <= m, B = hocolim: index of 1 -> B is <= 2m. Proof (m) without lim^1 of double towers: put T = hocolim F_n^{(x)m}, g : T -> 1 zero on each stage, so g = c after delta : T -> sum of the F_n^{(x)m}[1]. The map of the telescope triangle of the T_n (x) T_n to the telescope triangle of T tensored with T gives theta : hocolim(T_n (x) T_n) -> T (x) T, an isomorphism because it is one on cohomology, and (g (x) g) after theta factors through the maps T_n (x) T_n -> T_n (x) 1 given by id (x) g, which are 0. The maps F_n -> F_{n+1} may be chosen by TR3 | D1, D2; main `Compact/Telescope`, `ModuleCat/DerivedCategory/Telescope` | EDS E5:descent *isDescendable_colimit_of_uniformIndex* (pre) | 250-400 |
| D5 | Index <= m if I^m = 0 for A -> A/I. Faithfully flat maps A -> B with B countably presented as an A-module: index <= 2 because pd(B/A) <= 1. Hence fppf ring maps. Finite Zariski covers. Examples 11.19, 11.21. For pd <= 1: main's `ModCat.Flat.hasProjectiveDimensionLE_one` is about `ModCat C` over a preadditive category; transfer along the one-object equivalence, and prove that a finitely presented algebra is countably presented as a module | D1-D3 | EDS E2.8 *descendableCover_fppf*, *descendableCover_nilpotent*, *descendableCover_zariski* (pre) | 400-600 |
| D6 | X' proper over a Noetherian affine Spec A, finite affine cover U_i: the Čech complex as an object of D(A), in the thick closure of the A-modules O(U_I). If X' -> Spec A is an isomorphism outside V(I), the fibre of A -> Čech has finitely many nonzero cohomology modules, finitely generated and killed by I^n | main `Cohomology/Cech/Linear` (`homologyCechComplexLinearEquiv`), `Cech/Ordered`, `Cech/BaseChange`, `Cohomology/Proper/Basic` | EDS E2.8 *descendable_hCover_noetherian* (pre) | 300-450 |
| D7 | 11.25 as a statement on rings: A Noetherian, A -> B a v-cover of finite type; then A in ideal_{D(A)}(B). Proof below (m). Corollary for an h-cover X -> Spec A, X qcqs: index of A -> E is finite for every E in D(A) with A -> E -> O(affine cover of X); the comparison of E with `derivedGlobalSections` of O_X is a separate small unit (D7b, 200-350) | D3, D5, D6; branch `Blowup/VCoverRefinement`, `IsNoetherianRing.induction_on_quotient` | EDS E2.8 *descendable_hCover_noetherian* (pre) | 350-500 |
| D8 | 11.27 for rings: A -> B a perfectly finitely presented v-cover of perfect rings is of finite index. Descend to a v-cover A_0 -> B_0 of finite type of finitely generated F_p-algebras, index <= m by D7. R_n = A (x)^L_{A_0} B_0 along the n-th root of A_0 -> A has index <= m by D3; the transition maps are given by Frobenius of B_0; H^{-i}(hocolim R_n) = Tor_i^{(A_0)_perf}(A, (B_0)_perf), which is B for i = 0 and 0 for i > 0. The Tor vanishing is needed only because A may be larger than (A_0)_perf | D3, D4, D7; main `isZero_Tor_succ_of_perfectRing`; branch `RingHom/VCover/Stage`, `VCover/IsPRadical`; Tor and filtered colimits of rings | EDS E2.8 *perfectHCover_descendable* (pre) | 400-600 |
| D9a | A map of finite type to a Noetherian affine scheme is a v-cover if its base change to every discrete valuation ring is submersive | main `ArcCover`, `LocalSubring.exists_le_valuationSubring` | none on main; draft PSVD §4.4 | 500-800 |
| D9b | 11.26 "if". A -> B descendable, V a discrete valuation ring over A with uniformizer pi, R = V (x)^L_A B. Residue fields: kappa (x) R is not 0, so Spec(B (x) V) -> Spec V is surjective. If the special fibre were open, an idempotent of V (x) B would split R = R_1 + R_2 with pi^k = 0 on R_1 and pi invertible on R_2. The class of X for which the fibre of X -> X[1/pi] is killed by a power of pi is a thick tensor ideal that contains R_1 and R_2 but not V, because the fibre for V is (V[1/pi]/V)[-1]. Contradiction (m); no idempotent algebras and no module descent | D1-D3, D7, D9a; main `DerivedCategory/IdempotentComplete` | none on main; draft PSVD §4.4 | 250-400 |
| D10 | optional: 11.23, 11.25, 11.27 over a non-affine qcqs Y: restriction D(O_Y) -> D(O_V) monoidal, base change of Rf_*O_X to opens, and "phi_m = 0 on n opens covering Y implies phi_{mn} = 0" | D2 for X.Modules, D7b, D8; main `Modules/Derived/{Restrict,BaseChange,ExtensionByZero/MayerVietoris}` | EDS E2.8, the three descendability targets | 700-1100 |

Proof of D7 (Noetherian induction as in `Descent/NoetherianInduction`: assume the statement for all A/J, J not 0). Write
J(M) for ideal_{D(A)}(M). Two facts from D3: a B-module complex lies in J(B); if N in ideal_{D(A')}(B') for A -> A' and B' is
a B-algebra, then N, restricted to A, lies in J(B).

1. A = 0: nothing to do.
2. ab = 0 with a, b not 0. A/a and A/b are in J(B) by induction (with B/aB, B/bB). aA is an A/b-module, so it is in the
   image of D(A/b) -> D(A), hence in J(A/b), hence in J(B). Now 0 -> aA -> A -> A/a -> 0.
3. A a domain. `exists_blowup_flat_refinement_of_isVCover` gives I not 0, X' = Bl_I(Spec A) and *affine* schemes
   W_k -> X', flat, of finite presentation, jointly surjective, with maps to Spec B over Spec A. Let C be the product of the
   O(W_k), a B-algebra. For an affine cover U_i of X' (X' is separated, so the U_I are affine) let C_I = product of the O(W_k x_{X'} U_I).
   Then O(U_I) -> C_I is fppf, so O(U_I) in ideal_{D(O(U_I))}(C_I) by D5, and C_I is a C-algebra; so O(U_I) in J(B). By D6
   the Čech complex is in J(B). The fibre F of A -> Čech is a finite extension of shifts of its cohomology modules, which are
   A/I^n-modules, hence in J(A/I^n). I^n is not 0, so A/I^n in J(B) by induction. Hence F and A are in J(B).

This is the composition through the non-affine blowup that was missing before. It needs neither a multiplication on
RGamma(X', O) nor D(O_X'), because only O(U_I), C_I, C and B, which are rings, act on anything.

### Track C: module descent through cosimplicial modules (new)

Scope: C1-C7 are for affine schemes, that is for ring maps A -> B, or for affine hypercovers. Non-affine X or Y only in C8.

| Id | Content | Needs | Target | Lines |
|---|---|---|---|---|
| C1 | Modules over a cosimplicial ring R^. (Mathlib `PresheafOfModules` over `AsSmall SimplexCategory`; Grothendieck abelian, checked), D(R^.), Cartesian objects D_cart, augmentation D(A) -> D(R^.) with right adjoint Rlim. For cosimplicial complexes bounded below uniformly: Tot commutes with filtered colimits and with - (x) M for M of finite Tor-dimension | main `Tower/DerivedLimit`, `ProZero` as models | EDS E5:animation.3 *tot_filteredColimit_of_bounded* (pre), E2.8 *perfect_hDescent* (pre). For D_cart itself the nearest target is EDS E2.6 *cartesianDerivedSystem*; it is about hypercovers in a topos, not the same object | 800-1200 |
| C2 | 11.15: if A -> B has finite index and the powers of B over A are Tor-independent, then D(A) -> D_cart(B^{(x).+1}) is an equivalence. Route: for M^. Cartesian let T_n be its partial totalizations (brutal truncations of the total complex) and call N good if the cones of Rlim_k(N (x) T_k) -> N (x) T_n form a pro-zero tower. Good objects form a thick ideal; N' (x) B is good because B (x) M^. is split; so A is good, hence N (x) Rlim M^. = Rlim(N (x) M^.) for all N, and N = B gives B (x) Rlim M^. = M^0 | D1, C1 | EDS E5:descent *moduleDescent* (pre) | 700-1100 |
| C3 | 11.2 (1) for A -> B a perfectly finitely presented v-cover of perfect rings | C2, D8, Tor vanishing | EDS E2.8 *perfect_hDescent* (pre) | 150-250 |
| C4a | 11.2 (2) for Perf and every v-cover A -> B of perfect rings: Perf(A) -> D_cart(B^.) with K^0 perfect is an equivalence (m). Proof below | C1, C3; branch `Amitsur.exactAt_amitsur_succ_of_isVCover`; main `VCover`, `Perfect/Compact`; "compact implies perfect" in D(A) (main has only the other direction) | SKO §4.10 (perfect v-hyperdescent; pre), §1.7 | 700-1000 |
| C4b | The same for W_n(A) -> W_n(B). W_n(A) is flat over Z/p^n with W_n(A)/p = A, so the powers are W_n(B^{(x)k}) and Tor-independent. For the finite index: W_n(A) in ideal(A) since p^n = 0, A in ideal(B) by D8 and D3, and B is a W_n(B)-module | D3, D8, C4a; branch `Perfect/Projective/TruncatedWittVector` | SKO §4.11 (finite Witt stages; pre) | 250-400 |
| C4c | Perf(W(A)) as compatible systems over W_n(A) (derived limit, uniform amplitude, lifting of bounded projective complexes), hence descent for Perf(W(X)); Perf(W(X) on X): if K^0[1/p] = 0, some p^k is 0 on K^0, so a power of p kills the identity of the descended complex | C4b | SKO §4.11 (Witt effectivity, supported subcategory; pre) | 500-800 |
| C4d | Hypercovers for C4a-c. Full faithfulness: Čech-to-hypercover comparison for bounded below complexes, 200-300 lines. Effectivity: *open*; the argument of C4a uses that B (x) M^. is split. Route: truncate to a finite coskeletal level and induct through bisimplicial Čech nerves, or work with bounded below complexes of v-sheaves | C4a | SKO §4.10 (pre) | 600-1000, uncertain |
| C5 | 11.30 (K (x) B bounded implies K bounded) by the retract in D1 and 11.29, and 11.2 (3) for affine covers | D1, D8, C3 | EDS E2.8 *perfect_hBoundedness* | 150-250 |
| C6 | 11.28 over affine Y, full faithfulness: the triangle A -> RGamma(X_perf, O) + A_Z -> RGamma(E_perf, O) in D(A) and its tensor product with K. The triangle is Lemma 4.6 (i) in D(A); I have not found it on the branch. Two routes: finiteness from D6 with the theorem on formal functions, or v-cohomology (branch `Cohomology/VTopology/Affine`, `Sites/VTopology/BlowupSquare`) | D6 or the branch files named | none on main for 11.28 (draft PSVD §4.3); ATD §1.4 for the triangle | 200-350 |
| C7 | 11.36, 11.37, 11.39: 11.2 (4) for affine hypercovers | C1, C3; main `Perfect/Projective/Dimension` (11.31) | EDS E2.8 *tensor_tot_of_bounded*, *perfect_hHyperdescent* (the second pre) | 800-1200 |
| C8 | optional: D_qc of a separated qcqs scheme as D_cart of the Čech nerve of an affine cover, compared with main's DQCoh; bisimplicial Zariski descent; then 11.2 (1)-(3) for non-affine X, Y and the essential surjectivity in 11.28 | C1-C5, D10; main `Modules/Derived/DQCoh/**` | EDS E1.8, E2.8 *perfect_hDescent* (pre) | 1500-2500 |

Proof of C4a (m). Let K^. be Cartesian over B^. = B^{(x).+1} with K^0 perfect of amplitude [a, b], and N = Rlim K^..

1. For every perfect A-algebra A': N (x) A' = Rlim(K^n (x)_A A'), and this is in degrees >= a. The terms are K^n (x)_{B^n} (B^n (x)_A A'), and B^n (x)^L_A A' is
   discrete and perfect, so they are in degrees >= a. For A' perfectly finitely presented, A' has finite Tor-dimension (11.29) and C1
   applies; the general A' is a filtered colimit of such, and C1 applies again.
2. A' = B gives a split cosimplicial object, so N (x) B = K^0, and N (x) B^n = K^n because K^. is Cartesian.
3. Write B as the filtered colimit of perfectly finitely presented v-covers B_k of A (perfections of the ones in main `VCover`) and K^0 = L (x)_{B_j} B with L perfect. Since L is
   compact, L (x) B_k -> N (x) B_k exists for large k and induces the isomorphism over B. For a complex P over some B_j that is
   perfect, or P = N (x) B_j, one has RHom_A(N, P) = Rlim RHom_{B^n}(K^n, P (x)_A B^n), bounded below uniformly, so RHom_A(N, -) commutes with the
   colimit over k. This gives the inverse N (x) B_k -> L (x) B_k and both identities for large k. So N (x) B_k is perfect.
4. A -> B_k is descendable by D8. Every X is naturally a retract of a finite extension of the X (x) F^{(x)j} (x) B_k (D1), and Hom_A(N, -) commutes with
   direct sums of B_k-modules; so N is compact, hence perfect.
5. Full faithfulness: Y = Rlim(Y (x) B^.) for Y perfect, from A = Rlim B^. (branch, exactness of the Amitsur complex).

### Track S: simplicial rings and Witt cohomology (new)

| Id | Content | Needs | Target | Lines |
|---|---|---|---|---|
| S1 | 11.6, 11.8, affine 11.9, 11.10 | - | EDS E5:animation.2 *frobenius_zero_on_positive_homotopy*, *perfection_isDiscrete* (for simplicial rings) | 250-400 |
| S2 | RGamma(X, W_n O), RGamma(X, WO), exact sequences, inverting F and p, fppf descent | main Čech files | CC2 §§0.3, 1.1 | 600-900 |
| S3 | 11.43 on affines: W(A)[1/F] -> W(pi_0 A)[1/F] is a weak equivalence | S1 | CC2 §1.2; EDS E5:animation.2 *wittFrobeniusLocalization* | 200-300 |
| S4a | 2.9 and 2.10 for functors from schemes to bounded below complexes: universal Čech descent, composition, cancellation, and the criterion "fppf descent + excision for the self-products of a blowup" for affine Noetherian bases. The square must be known for all self-products, not only for the blowup square (see step 2 of CC2 §1.5) | main Čech files; branch `Blowup/VCoverRefinement`, `Descent/NoetherianInduction` as a pattern | ATD §§1.1, 1.4 (pre: complexes instead of presheaves of spaces) | 400-700 |
| S4b | 11.45, 11.41, 11.40; derived fibre products as simplicial rings | S2, S3, S4a | CC2 §§1.3-1.6 | 900-1400 |

### Track P: determinants (new, 1-truncated)

| Id | Content | Needs | Target | Lines |
|---|---|---|---|---|
| P1 | Graded lines, 5.1, 5.2 | branch `VStack/Invertible`, `VStack/Units` | KTLD §14.1, last part of §14.4 | 600-900 |
| P2 | 12.1-12.3, 12.15, 12.18 on pi_0 and pi_1 | P1; main `ProjectiveDeterminant`, `KZero/Determinant` | KTLD §14.2 | 500-800 |
| P3 | 5.3 as determinant functor on perfect complexes | P2 | KTLD §14.4 (pre: triangles instead of K-theory) | 1500-2500 |
| P4 | 5.6 on determinant functors, 5.7 | P3, C4c, alterations with regular source | KTLD §14.5 (pre), SKO §4.11 | 2500-4000, not recommended now |
| P5 | Section 10 with the line bundle of section 6 and the hand computation for 10.4 | draft PSVD Layers 3-4 | none on main for §§10.1-10.5 as a whole; GeometricSatakeAndFusion §§0.35-0.36 in its coefficient range | as in that draft |

### Track I: infinity-categorical statements (port and new)

| Id | Kind | Content | Needs | Target | Lines |
|---|---|---|---|---|---|
| I0 | new, proof done (`qt/i0/Exist.lean`) | Existence of `SSet.CoCartesianTransport` | main `CoCartesian/HornFilling`, `FullSubcategory` | EDS E5:abstract.3 *derivedFamily* (its transition functors; pre) | 127 measured; 130-160 polished |
| I1 | new, QT as a guide | For main's `Functor.weightedNerve`: maps to it over a map to N(B) are families of last values; lifting against inclusions into Δ[n] that miss only simplices through the last vertex; `weightedNerve.map` of a componentwise inner fibration is one; the projection is an inner (coCartesian) fibration if the values are quasicategories, with its coCartesian edges. (QT: `RelativeNerveLift` 443 used lines, `RelativeNerveFibration` 87, `RelativeNerveCoCartesian`; main has the definition, base change, fibres, vertices and edges, so nothing else of the old I1 remains) | main `Nerve/Weighted`, `Cartesian/HornCriterion` | EDS E5:abstract.3 *derivedFamily* (pre) | 350-550 |
| I2 | port, restated | Relative localization of an opfibration of ordinary categories at a class of vertical maps preserved by transport (files of `RelativeLocalization/`), over `weightedNerve` and `nerveToWeightedNerve` instead of `relativeNerve`, `overNerves` and `commaNerveIso`. 8 of its files work with the relative nerve (`Total`, `LastStep`, `BaseChange`, `OpfibrationFibres`, `Opfibration`, `CommaNerve`, `Chain`, `Cells`), and their arguments must be redone; the rest is formal | I0, I1, main `Localization/**` | EDS E5:abstract.3 *derivedFamily*: the special case of an ordinary base and weak equivalences preserved by the transitions | 3000-3800 (3498 used in QT, exact) |
| I3a | new | Family A -> D_inf(A) over N(CommRing): I2 for the category of pairs (A, K-flat complex over A), where base change preserves quasi-isomorphisms (`quasiIso_complexBaseChange_map_of_isKFlat`). Fibres: the localization of K-flat complexes; this is the localization of *all* complexes over A by main's `Localization/Resolution` (`isCategoricalEquivalence_of_resolution`) and the functorial `CochainComplex.kFlatResolutionFunctor`. On homotopy categories: D(A), with `derivedExtendScalars` as transition. Limit over the Čech nerve as `coCartesianSections`. No comparison with `dgNerve` | I2 | EDS E1.4 *enhancedPullback*, E2.8 *perfect_hDescent* (pre) | 500-800 |
| I3b | port | Universal property of main's `KInjectiveDGCategory.fromNerve` : N(Ch(A)) -> dgNerve(K-injectives) as a localization at quasi-isomorphisms (HA 1.3.5.15), which main states as not proved. QT: `exists_isLocalization_derivedInfinityCategory`; import closure 356 files / 73k lines, 12.6k used by the name-based estimate, of which 3.1k about dg nerves and 2.1k in the proof proper (`DerivedRectification/`); needs also that a simplicial set is the localization of its category of simplices. QT uses chain complexes and its own dg nerve; signs and indexing must be redone | main `DGNerve/**`, `DG/CochainComplex/Localization` | EDS E1.2 *replacementDGComparison*, E1.3 *enhancedDerived* | 2000-3000. Needed only to identify the fibres of I3a with the dg nerve |
| I4 | port | Descent by right adjointable squares, HA 4.7.5.3 (`BeckChevalleyDescent/Proofs/Right`) | I0; adjunctions | EDS E5:abstract.5 *barrBeckLurie* | 15000-20000 |
| I5 | new | 11.15 and 11.2 (1), (2) as statements about quasicategories, for affine covers. Route: ho(coCartesianSections of I3a) = D_cart(B^.) of C1; then C2 gives full faithfulness and essential surjectivity on homotopy categories, and shifts give the mapping spaces. I found no such comparison in QT | I3a, C2, C3, C4a | EDS E2.8 *perfect_hDescent* | 2500-4000 |
| I6 | port | CAlg, Mod, Barr-Beck-Lurie, presentability; 11.14 as in the paper | - | EDS E5:abstract, E5:presentability, E5:descent | 100000 and more: no |
| I7 | port | Modules over simplicial commutative rings (`Lemmas/DerivedGeometry/SimplicialModules/StableVertical`), for derived Čech nerves | I2 | EDS E5:animation.4 | 15000-20000 |

## 6. Recommendation

1. **Start now: D2, D1, S1, I0.** Each is a single-topic PR on main, independent of the BS17 branch. D2 in the
   general form; it is the only one that is literally a roadmap target. D1 and I0 are prerequisites and must be claimed as such.
   D1 is also the first PR of the separate descendability track.
2. Then D3-D8. This gives 11.17-11.23 and 11.25, 11.27 for affine Y. D7 and D8 use branch files that are not on main
   (`Blowup/VCoverRefinement`, `RingHom/VCover/Stage`), so these must land first or the units stay on the branch.
3. Then C1-C3, C5, C4a-C4b, C7, C6. Before C4a is written in Lean, have its proof refereed.
4. S2-S4 for 11.40, 11.41. P1, P2 for 5.1, 5.2, 12.1-12.3, 12.15, 12.18.
5. I1 and I2 when the infinity-categorical form of 11.2 is wanted; search main on the day of the start, since main is moving
   in this direction. Do not start I4, I6 or I7 for this paper; 11.12 is the only result that needs them, and
   nothing depends on it.
6. D9, C6 (as 11.28) and P5 have no roadmap target on main until the draft PerfectSchemeVDescent is merged.

Cost and reach. "Affine" means affine X and Y (for D also: qcqs X over affine Y).

| Theorem | Units | Lines | Port? |
|---|---|---|---|
| 11.6, 11.10 | S1 | 0.3k-0.4k | no |
| 11.17-11.23, affine | D1-D5 | 2.0k-3.1k | no |
| 11.25, affine Y | + D6, D7, D7b | + 0.9k-1.3k | no |
| 11.27, affine Y | + D8 | + 0.4k-0.6k | no |
| 11.26 | + D9a, D9b | + 0.8k-1.2k | no |
| 11.23, 11.25, 11.27, general Y | + D10 | + 0.7k-1.1k | no |
| 11.2 (1), affine, on homotopy categories | D1-D8, C1-C3 | + 1.7k-2.6k | no |
| 11.2 (3), affine | + C5 | + 0.2k-0.3k | no |
| 11.2 (2), affine v-covers: Perf, W_n, W, W on X | + C4a-C4c | + 1.5k-2.2k | no |
| 11.2 (2), hypercovers | + C4d | + 0.6k-1.0k, effectivity open | no |
| 11.2 (4), affine | + C7 | + 0.8k-1.2k | no |
| 11.28, full faithfulness over affine Y | D6, C6 | + 0.2k-0.4k | no |
| 11.2 (1)-(3) for non-affine schemes, 11.28 in full (homotopy categories) | + C8, D10 | + 2.2k-3.6k | no |
| 11.40, 11.41 | S1-S3, S4a, S4b | 2.4k-3.7k | no |
| 5.1, 5.2, 12.1-12.3, 12.15, 12.18 | P1, P2 | 1.1k-1.7k | no |
| 5.3 (determinant functor) | + P3 | + 1.5k-2.5k | no |
| 5.7 (1-truncated) | + P4, C4c | + 2.5k-4.0k and alterations | no |
| 5.5, 5.6, 12.9, 12.13, 12.17 as spectra | roadmaps SKO, SHK, GeneralAlgebraicKTheory | not estimated | QT has only Segal's theorem (about 10k-20k used lines) |
| 10.1-10.3, 10.5; 10.4 | draft PSVD Layers 3-4; 4.2 | see there | no |
| 11.2 (1), (2) as statements about infinity-categories, affine | + I0-I3a, I5 | + 6.5k-9.3k | about 3k-4k of it (I2, guide for I1) |
| the same with the dg nerve as model | + I3b | + 2k-3k | yes |
| 11.12 (derived Čech nerve) | + I4, I7 | + 30k-40k | yes, nearly all |

Open points and risks. (a) C4d, effectivity for hypercovers. (b) C1: Mathlib's `PresheafOfModules` is Grothendieck
abelian only over a category that is small in the universe of the rings; checked: the instance is found over `AsSmall.{u} SimplexCategory`
and not over `SimplexCategory` for general u. So cosimplicial rings must be indexed by `AsSmall`, or the instance generalized. (c) The proofs of D4, D7, D9b, C2 and C4a are mine; the referee has checked C2 and the older form of D4, not
D7 in the present form, D9b or C4a. (d) D8 needs that Tor commutes with filtered colimits of rings in all three
places; main has it for each module variable (`CategoryTheory/Monoidal/Tor/Basic`, `BalancedTor/Colimits`), I did not find it for the ring.

## 7. Answers to the referee

Accepted, with the change made:

- *I1 duplicates main.* Yes. `Nerve/Weighted` (#66590) landed on 23 December and was missed. I1 is now only the lifting and fibration part, for
  `weightedNerve`, 350-550 lines instead of 700-900. I2 is over `weightedNerve` and `nerveToWeightedNerve`.
- *Slice and horn form.* Yes. `Edge.isCoCartesian_of_hornFilling_zero` and `Edge.isCartesian_of_hornFilling_last` are in main. Sections 2 and 5 corrected.
- *I0.* Yes, and tested: 127 lines, compiles.
- *I2 is not derivedFamily.* Yes; claimed as a special case. I3a says how all complexes are recovered.
- *I3 lacks the localization theorem.* Yes. Split into I3a (homotopy categories only) and I3b; the QT lemma was measured alone.
- *11.17 (1).* Yes. D1 has the form inside one category, D3 the form for rings.
- *Non-affine middle scheme.* Yes, this was a gap. It is closed in step 3 of the proof of D7. `exists_blowup_flat_refinement_of_isVCover` already
  gives affine W_k.
- *D7 without Koszul complexes, with the induction written out.* Yes, done.
- *D2 in general, with CommShift₂Int and triangulated tensorLeft.* Yes.
- *C3, C4, C6 for non-affine schemes.* Restricted to affine; C8 and D10 are optional units, and the cost table no longer claims 11.2 and 11.28 in full.
- *W_n, W, W on X.* Yes: C4b, C4c.
- *2.9 and 2.10.* A table for section 2 states the three forms; S4a is a new unit.
- *Targets.* Every unit has one or says that there is none. The name `IsDescendable` is not used.
- *Small corrections.* (a) in D5; (b) D9a; (c) in D8.

Not accepted, or changed:

- *Lax monoidal restriction D(B) -> D(A).* The lemma is right, but no lax structure is needed: D3 (b) identifies ideal(B) with the thick
  closure of the image of restriction, by the triangle identity of the adjunction that main already has
  (`derivedExtendScalarsAdj`), and D3 (c) follows from exactness of restriction.
- *RGamma as a lax monoidal functor, module structures over RGamma(X, O), D(O_X).* Not needed over an affine base: refine X to an affine
  scheme first, and use "index(E) <= index(C) if A -> C factors through E". The multiplication on RGamma(X, O_X) has left the plan;
  the monoidal D(O_X) comes from D2 and is used only in D10.
- *Anchor "PSVD 4.5" for D1-D9, and "PSVD 4.4" for the valuation criterion.* These are the numbers of an old copy
  (/home/user/taucetiproject/taucetiroadmap). In the current draft (/home/user/TauCeti/roadmap) both are in §4.4, and §4.5 compares
  descent for complexes and bundles. More important, the draft is not on TauCetiRoadmap main, so it cannot be cited in a PR now. The
  anchors are EDS E5:descent and E2.8.
- *D9 needs only the valuation criterion as a new unit.* It needs one more argument, that a descendable map to a discrete valuation ring is
  submersive. D9b has a short proof that replaces the idempotent algebras of the draft §4.4.
- *C4 "by filtered colimits".* The old sketch was worse than the referee says: a colimit of homotopy categories D_cart(B_i^.) is not
  D_cart(B^.) without a coherence argument. C4a avoids it; C4d (hypercovers) stays open.
