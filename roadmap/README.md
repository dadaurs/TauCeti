# Bhatt–Scholze on the Witt vector affine Grassmannian

Start with the [mathematical roadmap](PerfectSchemeVDescent/README.md). Its
[ownership table](PerfectSchemeVDescent/README.md#scope-and-ownership) locates the results of
[BS17](https://arxiv.org/abs/1507.06490v3) across the contributing roadmaps.
[Suggested.lean](PerfectSchemeVDescent/Suggested.lean) gives three example signatures for
§2.3. Each `sorry` marks an open proof. Its loop group section has no `sorry`. It proves
the pointwise lattice statement of §3.3 from Tau Ceti's
`ProjectiveLattice.exists_GL_smul_standard_eq`.

This directory travels with `bs17/vdescent-sync` so the proof and its plan can be read
together. The roadmap package is destined for
[TauCetiRoadmap](https://github.com/TauCetiProject/TauCetiRoadmap). Keep it separate from
Lean implementation pull requests.

## Proof order

1. **Effective descent at length one (§2.1).** Prove descent of maps first. For objects,
   supply flat covers, closed pairs and blowups with their centres to Noetherian induction.
   Approximate affine v-covers, first at fixed base and then with varying base. General
   abstract blowup gluing follows in §2.1a.
2. **Cohomology and Witt bundles (§§2.2–2.6).** Independently use cohomological excision
   in §1.1 to pass from fppf to v-cohomology. Form the Witt Čech complex level by level.
   Use GeometricSatakeAndFusion §0.22 for the higher Witt lengths on affines and §2.6
   for Zariski gluing and the formal system.
3. **Projectivity and comparison.** GeometricSatakeAndFusion §0.27 proves projectivity
   using the geometric determinant. Its proof is independent of the finite-jet
   representability argument in §0.19. Layer 3 identifies the loop quotient. Layer 4
   compares the graded determinants, fixes the central extension convention and treats
   the descent and K-theory appendices.

## Where to look in Tau Ceti

These are entry points at [the implementation snapshot][snapshot]. Each link identifies
an input, a reduction or the theorem itself.

| Target | Lean entry points |
| --- | --- |
| §§0.1, 1.5 | [Universal homeomorphisms][uh], [flat covers][flat], [closed pairs][pair] |
| §§1.2–1.3 | [Descent data for a square][square], [bundles on perfections][bundles] |
| §1.4 | [v-prestack on perfections][prestack], [affine equalizer][equalizer] |
| §§1.6–1.7 | [Extending a frame after Frobenius pullback][frame], [local effectivity for a blowup square][local], [blowup pairs][blow] |
| §§1.8–1.9 | [Valuation refinement][refine], [conditional induction theorem][induction] |
| §2.1 | [v-stack theorem][vstack], [groupoids and single covers][core], [invertible modules][inv], [passing a v-cover to a finite stage][stage], [abstract continuity][cofiltered], [continuity for bundles on perfections][limit], [dual numbers][dual] |
| §2.1a | [Gluing along abstract blowups][abs], [h-descent on finitely presented schemes][fp] |
| §2.3 | [Degree zero at Witt length one][amitsur] |
| §§2.4–2.5 | [Perfect schemes and Hom sheaves][perfect], [fixed rank][fixedrank], [tensor products and duals][monoidal], [refinements][refinement], [units][units], [perfected node][node] |

At the snapshot §2.1 is proved with no `sorry`. The induction theorem takes the three cover
cases of §1.9 as hypotheses, and [the Noetherian case][noeth] discharges them. Of §2.1a the
gluing equivalence, its groupoid form and h-descent are proved. Its compatibility with
tensor products and duals is not. Section 2.5 is proved, including
compatibility with rank, duals, tensor products and refinements, the Hom sheaves and the
unit check. This also gives §2.4 at Witt length one.

The affine equalizer and the Amitsur complex put the coefficient module on opposite
sides of the tensor product. Use tensor symmetry when comparing the augmentations.
To check the proposed signatures, run `lake env lean roadmap/PerfectSchemeVDescent/Suggested.lean`
in a built Tau Ceti checkout. The file imports `TauCeti.RingTheory.WittVector.Units` and
`TauCeti.Algebra.Module.ProjectiveLattice`, which must be built. Inspect
`#check @exact_augmentation_of_isVCover` in the file's namespace. The type must retain p,
primality, characteristic p and perfectness of both rings.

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

[snapshot]: https://github.com/dadaurs/TauCeti/commit/814da8c0f1e5a6dd828ca25d58174529a268854e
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
[ledger]: https://github.com/dadaurs/TauCeti/blob/3fdb545388af0df8079c90de00139550dc499973/roadmap/PerfectSchemeVDescent/README.md#L579-L894
[base]: https://github.com/TauCetiProject/TauCetiRoadmap/commit/5006ff29e22442f49d854e50ca3fb4b2616c5bf1
[fingerprint]: goals/fingerprint-changes/WittGrassmannian.toml
