# Bhatt–Scholze on the Witt vector affine Grassmannian

Start with the [mathematical roadmap](PerfectSchemeVDescent/README.md). Its
[ownership table](PerfectSchemeVDescent/README.md#scope-and-ownership) locates the results of
[BS17](https://arxiv.org/abs/1507.06490v3) across the contributing roadmaps.
[Suggested.lean](PerfectSchemeVDescent/Suggested.lean) gives three example signatures for
§2.3. Its three `sorry`s stand for statements that Tau Ceti now [proves][amitsur] under the
same names in the namespace `TauCeti.Amitsur`. Its loop group section has no `sorry`. It
proves the pointwise lattice statement of §3.3 from Tau Ceti's
`ProjectiveLattice.exists_GL_smul_standard_eq`.

Two main results are proved in Tau Ceti. One is §2.1 of the roadmap, which is Theorem 4.1(ii)
of BS17 at Witt length one. The other is Theorem 8.3 of BS17, for the functors on perfect
rings, with Theorem 1.1 for `GL_n` over `𝔽_p` as a consequence. What is still open is listed
under [Not proved](#not-proved).

This directory travels with `bs17/vdescent-sync` so the proof and its plan can be read
together. The roadmap package is destined for
[TauCetiRoadmap](https://github.com/TauCetiProject/TauCetiRoadmap). Keep it separate from
Lean implementation pull requests.

## Proof order

1. **Effective descent at length one (§2.1).** Proved. Descent of maps comes first. For
   objects, flat covers, closed pairs and blowups with their centres feed Noetherian
   induction. Affine v-covers are then approximated, first at fixed base and then with
   varying base. General abstract blowup gluing follows in §2.1a.
2. **Cohomology and Witt bundles (§§2.2–2.6).** Proved in part. The roadmap uses
   cohomological excision in §1.1 to pass from fppf to v-cohomology, independently of
   step 1, and deduces §2.3. The Lean proof does not use excision. It shows directly that
   the Amitsur complex is exact at length one, by extracting `p`-power roots. The higher
   Witt lengths of §2.3 follow by induction on the length, and the vanishing in §2.2 at
   length one by a Čech argument. Use GeometricSatakeAndFusion §0.22 for bundles of higher
   Witt length on affines and §2.6 for Zariski gluing and the formal system.
3. **Projectivity.** Theorem 8.3 is proved on perfect rings. As in GeometricSatakeAndFusion
   §0.27 the proof uses the geometric determinant and is independent of the finite-jet
   representability argument in §0.19. It replaces the Stein factorization of BS17 by a map
   to a projective space. Its order in Lean is as follows.
   - Lattices descend along v-covers. This needs §§2.1 and 2.3 at length one only.
   - The Demazure resolution is the perfection of a smooth projective scheme.
   - The tensor product of the graded determinants descends from the resolutions to one
     line on all lattices inside `W(A)ⁿ`.
   - Induction on finite sets of types, adding one maximal type at a time. Sections of
     powers of the line extend from the smaller union by a form of Keel's theorem, and
     finitely many of them map the larger union injectively to a projective space. The
     union is the perfection of the closed image.
4. **Comparison.** Open. Layer 3 identifies the loop quotient. Layer 4 compares the graded
   determinants, fixes the central extension convention and treats the descent and
   K-theory appendices.

## Where to look in Tau Ceti

These are entry points at [the implementation snapshot][snapshot]. Each link identifies
an input, a reduction or the theorem itself.

| Target | Lean entry points |
| --- | --- |
| §0.1 | [Universal homeomorphisms become isomorphisms][uhiso] |
| §0.2 | [Characterization by limits][pfpchar], [global models][pfpmodel], [descent to a stage of a limit][pfpdesc], [perfectly proper maps][pproper] |
| §1.1 | [Affine Čech form for functions][affexc], [long exact sequence of an excisive square][les] |
| §§1.2–1.3 | [Descent data for a square][square], [bundles on perfections][bundles] |
| §1.4 | [v-prestack on perfections][prestack], [affine equalizer][equalizer] |
| §1.5 | [Universal homeomorphisms][uh], [flat covers][flat], [closed pairs][pair] |
| §§1.6–1.7 | [Extending a frame after Frobenius pullback][frame], [local effectivity for a blowup square][local], [blowup pairs][blow] |
| §§1.8–1.9 | [Valuation refinement][refine], [conditional induction theorem][induction] |
| §2.1 | [v-stack theorem][vstack], [groupoids and single covers][core], [invertible modules][inv], [passing a v-cover to a finite stage][stage], [abstract continuity][cofiltered], [continuity for bundles on perfections][limit], [dual numbers][dual] |
| §2.1a | [Gluing along abstract blowups][abs], [tensor products and duals][absmon], [h-descent on finitely presented schemes][fp] |
| §2.2 | [Vanishing at Witt length one on affines][vcoh], [derived sections][vderived], [all qcqs test schemes][vperf] |
| §2.3 | [Witt length one][amitsur], [`W_m` and `W`][wamitsur], [localization at finite length][wloc] |
| §§2.4–2.5 | [Perfect schemes and Hom sheaves][perfect], [fixed rank][fixedrank], [tensor products and duals][monoidal], [refinements][refinement], [units][units], [perfected node][node] |

The next table follows the proof of Theorem 8.3. The numbers in its first column are those
of BS17. An entry can prove a variant of the cited result, or only the part that the proof
needs. The corresponding targets are GeometricSatakeAndFusion §§0.16, 0.17, 0.20, 0.21 and
0.23–0.27. They ask for more than these files prove.

| BS17 | Lean entry points |
| --- | --- |
| Definition 8.1 | [Lattice functor][lattices], [on perfect rings][perfrings], [the bound `Gr_{≤μ}`][bound], [unions `Gr_S` of bounds][unions] |
| §8.1, descent | [Lattices along v-covers][latdesc], [bundles along v-locally surjective maps of functors][pointdesc] |
| 8.4–8.6 | [Demazure resolution and its map to `Gr_{≤μ}`][res], [filtrations and chains of lattices][resiso], [iterated Grassmannian bundle][trunc], [projectivity][resproj], [lifting points v-locally][reslocal] |
| 6.11, 8.8 | [Comparing the lines of two filtrations][canon], [the determinant line][detline] |
| 7.13, 7.14 | [Functions on `Dem_μ(Q)` are constant][demconn], [functions are constant on the fibres of the resolution][fibre] |
| 8.9, 8.11 | [Ample weighted product][resproj], [Plücker sections][plucker], [a power of the line as ample times effective][model] |
| Keel's theorem | [Semiampleness and the augmented base locus][keel], [on perfections][keelperf] |
| Proof of 8.3 | [Gluing sections][glue], [extending them][extend], [separating points][separate], [finitely many sections][finite], [representability criterion][criterion], [induction step][step] |
| Theorem 8.3 | [`Gr_{≤μ}` and finite unions, with the determinant line][proj] |
| Theorems 8.3 and 8.8 | [The same, with the line described on the resolution][schubert], [the lines for different `μ`][compat], [uniqueness of the line][uniq] |
| 6.1 for the resolution | [Pullback of bundles is fully faithful][ff] |
| Theorem 1.1 for `GL_n` | [Increasing union of perfections of projective schemes][bounded], [windows and bounds with negative entries][intbound] |

At the snapshot §2.1 and Theorem 8.3 are proved with no `sorry` and no axioms beyond
`propext`, `Classical.choice` and `Quot.sound`. For every `μ : Fin n → ℕ` the functor
`Gr_{≤μ}` on perfect rings with p = 0 is represented by the perfection of a projective
`𝔽_p`-scheme, and there is an ample line L on this perfection. The pullback of L to the
Demazure resolution is the tensor product of the determinants of the graded pieces. The main
theorems are
`exists_isProjectiveOver_perfection_iso_schubert`, `hasAmpleModel_of_finite` and
`exists_isProjectiveOver_schubertWittLatticeSubfunctor`, in the namespace
`TauCeti.AffineGrassmannian`. The Grassmannian of `GL_n` on perfect rings is an increasing
union of perfections of projective schemes along closed immersions
(`exists_isProjectiveOver_isClosedImmersion_iSup_window_eq_top`).

The induction theorem of §1.9 takes three cover cases as hypotheses, and [the Noetherian
case][noeth] discharges them. Section 2.1a is proved, including the groupoid form, tensor
products, duals and h-descent. Section 2.3 is proved. Section 2.5 is proved, including
compatibility with rank, duals, tensor products and refinements, the Hom sheaves and the
unit check. This also gives §2.4 at Witt length one.

### Not proved

From BS17, around Theorem 8.3:

- **Definition 8.1 and Theorem 8.3 on schemes.** BS17 defines `Gr_{≤μ}` on all perfect qcqs
  schemes. In Lean it is a functor on perfect rings, that is on affine test schemes. The
  extension to other test schemes by Zariski gluing is not stated.
- **Theorem 1.1 and Corollary 9.6** beyond `GL_n` over `𝔽_p`. Other groups and ramified
  coefficients are not covered, and test schemes are affine as in the previous item.
- **Proposition 6.1, Theorem 6.8, Lemmas 7.13 and 7.14, and Remark 8.5.** Full faithfulness of
  pullback is proved for the [Demazure resolution][ff] only, not for general maps. The
  fibral criterion, `RΓ(𝒪) = k` on the fibres and `Rψ_*𝒪 = 𝒪` are missing. In their place the
  proof uses the canonical isomorphisms between determinant lines and the constancy of
  functions on the fibres, both listed above.
- **Lemma 8.10.** Strict nefness of L is not stated. The proof bounds the augmented base locus
  instead.
- **Theorem 5.7.** The K-theoretic determinant and its comparison with L (§4.1) are missing.

From the numbered sections of the roadmap:

- **§1.1.** The perfected square of an abstract blowup is not yet shown to be excisive for
  vector bundles.
- **§2.2** beyond Witt length one, **§2.4** beyond Witt length one, and **§2.6**. For
  m ≥ 2, effective descent of bundles over `W_m(A)` is proved only for [fpqc covers][wfpqc] of
  perfect affines.
- **§0.2.** The descent of objects and morphisms to a stage is proved. That separated maps,
  perfectly proper maps and closed immersions descend with these properties is not.
- **Layers 3 and 4** are not covered by the tables above.

### Notes

The affine equalizer and the Amitsur complex put the coefficient module on opposite
sides of the tensor product. Use tensor symmetry when comparing the augmentations.
To check the proposed signatures, run `lake env lean roadmap/PerfectSchemeVDescent/Suggested.lean`
in a built Tau Ceti checkout. The four `TauCeti` modules that the file imports must be built.
Inspect `#check @exact_augmentation_of_isVCover` in the file's namespace. The type must retain
p, primality, characteristic p and perfectness of both rings.

For the Prisms étale comparison, §2.3 gives the localized length-one complex with ordinary
tensor products. The hypothesis `HasRemainingTiltDescent` on `work/etale-comparison`
involves tilts of tensor products. A separate comparison with the completed Čech nerve
in `tiltedSlice` and `liftedAdditive` is still needed.

The [earlier implementation ledger][ledger] records the original scouting notes.
The proof obligations live in the numbered sections of the mathematical roadmap.

## Transferring the package

Apply all eleven [patches](patches/) together. PrismaticCohomology, SchemeKTheoryOperations
and EnhancedDerivedSheaves separate out the classical site definitions. ArcTopologyAndDescent
adds the classical comparison and the varying-base argument, and cites §§1.2, 1.4 and 1.9
of the new roadmap. GeometricSatakeAndFusion separates the fibre criterion and makes the
internal dependencies readable by the generator. KTheoryLowDegrees uses §2.5 for line
bundles. LocalFieldsRamificationPartII gains §1.5a on finite presentation over valuation
rings. In CrystallineCohomologyPartII, DiamondsAndVStacksPartII,
EtaleDualityAndPerverseSheavesPartII and ShortGRH/CohomologyOfFunctorsOnTestRings the
citations follow the separated sections.

The patch base is the official `main` at [`5006ff2`][base], whose scripts support the
[fingerprint record][fingerprint]. That record distinguishes changed proof obligations from edits
to references and section boundaries. Recheck it against the intended base if the
suppliers have changed.

In a clean TauCetiRoadmap checkout with those scripts, set `pkg` to the absolute path
of this directory. The umbrella [source](umbrellas/WittGrassmannian.toml) contains only
handwritten fields. Generate the area list and the targets in the destination checkout.

```sh
base=$(git rev-parse HEAD)
git apply --check "$pkg"/patches/*.patch
git apply "$pkg"/patches/*.patch
cp -R "$pkg"/PerfectSchemeVDescent TauCetiRoadmap/
cp "$pkg"/umbrellas/WittGrassmannian.toml umbrellas/
mkdir -p goals/fingerprint-changes
cp "$pkg"/goals/fingerprint-changes/WittGrassmannian.toml goals/fingerprint-changes/
python3 .github/scripts/check_roadmap_topics.py
python3 .github/scripts/check_sections.py --base "$base" --strict
python3 .github/scripts/check_fingerprint_changes.py --base "$base"
python3 .github/scripts/gen_umbrella.py --fix
python3 .github/scripts/gen_goals.py --fix
python3 .github/scripts/gen_umbrella.py
python3 .github/scripts/gen_goals.py
python3 "$pkg"/check_coverage.py umbrellas/WittGrassmannian-targets.md
```

A pull request that adds a file under `umbrellas/` is checked against both generators
at its head commit. The supplier patches add EnhancedDerivedSheaves §E2.8a to the GRH
goal and change the fingerprint of CohomologyOfFunctorsOnTestRings §3.3 there. Commit the
two WittGrassmannian files together with the regenerated `umbrellas/GRH.toml`,
`umbrellas/GRH-targets.md` and `goals/GRH-items.md`, and regenerate all five after each
rebase.

[The coverage check](check_coverage.py) compares the generated IDs with the ownership
table and tests the two independent proof paths above. It also tests that §2.1 does not
wait for LocalFieldsRamificationPartII §1.5. A missing section can otherwise
go unnoticed when an internal link renders correctly on GitHub but the generator skips it.

[snapshot]: https://github.com/dadaurs/TauCeti/commit/ba518f2d3a045bce31ca465460b4055379c19171
[uh]: ../TauCeti/AlgebraicGeometry/Descent/Perfection/UniversalHomeomorphism.lean
[flat]: ../TauCeti/AlgebraicGeometry/Descent/Perfection/Fppf.lean
[square]: ../TauCeti/CategoryTheory/Sites/Descent/Square/Basic.lean
[bundles]: ../TauCeti/AlgebraicGeometry/VectorBundle/Perfection.lean
[prestack]: ../TauCeti/AlgebraicGeometry/Descent/Perfection/Prestack.lean
[equalizer]: ../TauCeti/RingTheory/Perfect/VCoverDescent.lean
[frame]: ../TauCeti/AlgebraicGeometry/Blowup/RelativeFrobeniusTrivialization.lean
[local]: ../TauCeti/AlgebraicGeometry/Descent/Perfection/Blowup/Local.lean
[pair]: ../TauCeti/AlgebraicGeometry/Descent/Perfection/ClosedPair.lean
[blow]: ../TauCeti/AlgebraicGeometry/Descent/Perfection/Blowup/Basic.lean
[noeth]: ../TauCeti/AlgebraicGeometry/Descent/Perfection/Noetherian.lean
[vstack]: ../TauCeti/AlgebraicGeometry/Descent/Perfection/VStack/Basic.lean
[core]: ../TauCeti/AlgebraicGeometry/Descent/Perfection/VStack/Core.lean
[inv]: ../TauCeti/AlgebraicGeometry/Descent/Perfection/VStack/Invertible.lean
[abs]: ../TauCeti/AlgebraicGeometry/Descent/Perfection/VStack/AbstractBlowup.lean
[fp]: ../TauCeti/AlgebraicGeometry/Descent/Perfection/VStack/FinitelyPresented.lean
[amitsur]: ../TauCeti/RingTheory/Flat/Amitsur/VCover.lean
[perfect]: ../TauCeti/AlgebraicGeometry/Descent/Perfection/VStack/Perfect.lean
[fixedrank]: ../TauCeti/AlgebraicGeometry/Descent/Perfection/VStack/FixedRank.lean
[dual]: ../TauCeti/Examples/AlgebraicGeometry/Descent/VectorBundleDualNumber.lean
[monoidal]: ../TauCeti/AlgebraicGeometry/Descent/Perfection/VStack/Monoidal.lean
[refinement]: ../TauCeti/AlgebraicGeometry/Descent/Perfection/VStack/Refinement.lean
[units]: ../TauCeti/AlgebraicGeometry/Descent/Perfection/VStack/Units.lean
[node]: ../TauCeti/Examples/AlgebraicGeometry/Descent/PerfectNode.lean
[refine]: ../TauCeti/AlgebraicGeometry/Blowup/VCoverRefinement.lean
[induction]: ../TauCeti/AlgebraicGeometry/Descent/NoetherianInduction.lean
[stage]: ../TauCeti/RingTheory/RingHom/VCover/Stage.lean
[limit]: ../TauCeti/AlgebraicGeometry/Descent/Perfection/Limit.lean
[cofiltered]: ../TauCeti/CategoryTheory/Sites/Descent/CofilteredLimit.lean
[uhiso]: ../TauCeti/AlgebraicGeometry/Frobenius/Perfection/UniversalHomeomorphism.lean
[pfpchar]: ../TauCeti/AlgebraicGeometry/Morphisms/PerfectlyFinitelyPresented/Characterization.lean
[pfpmodel]: ../TauCeti/AlgebraicGeometry/Morphisms/PerfectlyFinitelyPresented/Model.lean
[pfpdesc]: ../TauCeti/AlgebraicGeometry/Morphisms/PerfectlyFinitelyPresented/Descent.lean
[pproper]: ../TauCeti/AlgebraicGeometry/Morphisms/PerfectlyProper.lean
[affexc]: ../TauCeti/AlgebraicGeometry/Cohomology/Perfection/AffineExcision.lean
[les]: ../TauCeti/AlgebraicGeometry/Cohomology/Excision/LongExactSequence.lean
[absmon]: ../TauCeti/AlgebraicGeometry/Descent/Perfection/VStack/AbstractBlowup/Monoidal.lean
[vcoh]: ../TauCeti/AlgebraicGeometry/Cohomology/VTopology/Affine.lean
[vderived]: ../TauCeti/AlgebraicGeometry/Cohomology/VTopology/Derived.lean
[vperf]: ../TauCeti/AlgebraicGeometry/Cohomology/VTopology/Perfection.lean
[wamitsur]: ../TauCeti/RingTheory/Flat/Amitsur/WittVector/Basic.lean
[wloc]: ../TauCeti/RingTheory/Flat/Amitsur/WittVector/Localization.lean
[wfpqc]: ../TauCeti/AlgebraicGeometry/Descent/TruncatedWittBundle.lean
[lattices]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/FunctorOfLattices.lean
[perfrings]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Perfect.lean
[bound]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/SchubertBound.lean
[unions]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/TypeUnion.lean
[latdesc]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/VDescent.lean
[pointdesc]: ../TauCeti/AlgebraicGeometry/Descent/Perfection/PointModule.lean
[res]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Demazure/Resolution/Basic.lean
[resiso]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Resolution/Comparison.lean
[trunc]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Resolution/Truncation.lean
[resproj]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Resolution/Projective.lean
[reslocal]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Resolution/Local.lean
[canon]: ../TauCeti/RingTheory/WittVector/DeterminantLine/Existence.lean
[detline]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/DeterminantLine/Basic.lean
[compat]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Projective/Compatibility.lean
[uniq]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Projective/Uniqueness.lean
[ff]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Projective/FullyFaithful.lean
[bounded]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Projective/Bounded.lean
[intbound]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/IntegralBound.lean
[demconn]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Demazure/Connected.lean
[fibre]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Resolution/NaturalFunction.lean
[plucker]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Resolution/PluckerSections.lean
[model]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Sections/Model.lean
[keel]: ../TauCeti/AlgebraicGeometry/LineBundle/Semiample/AugmentedBaseLocus.lean
[keelperf]: ../TauCeti/AlgebraicGeometry/LineBundle/Perfection/AugmentedBaseLocus.lean
[glue]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Sections/Gluing.lean
[extend]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Sections/Extension.lean
[separate]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Sections/Separation.lean
[finite]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Sections/Finite.lean
[criterion]: ../TauCeti/AlgebraicGeometry/Frobenius/Perfect/PointModule/Representability.lean
[step]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Projective/Step.lean
[proj]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Projective/Basic.lean
[schubert]: ../TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Projective/Schubert.lean
[ledger]: https://github.com/dadaurs/TauCeti/blob/3fdb545388af0df8079c90de00139550dc499973/roadmap/PerfectSchemeVDescent/README.md#L579-L894
[base]: https://github.com/TauCetiProject/TauCetiRoadmap/commit/5006ff29e22442f49d854e50ca3fb4b2616c5bf1
[fingerprint]: goals/fingerprint-changes/WittGrassmannian.toml
