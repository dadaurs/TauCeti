# Bhatt–Scholze on the Witt vector affine Grassmannian

Start with the [mathematical roadmap](PerfectSchemeVDescent/README.md). Its
[ownership table](PerfectSchemeVDescent/README.md#scope-and-ownership) locates the results of
[BS17](https://arxiv.org/abs/1507.06490v3) across the contributing roadmaps.
[Suggested.lean](PerfectSchemeVDescent/Suggested.lean) gives four example signatures.
Each `sorry` marks an open proof.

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
an input or a reduction. In particular the induction theorem takes the three cover cases
as hypotheses. Check the hypotheses against §1.9 when assembling §2.1.

| Target | Lean entry points |
| --- | --- |
| §§0.1, 1.5 | [Universal homeomorphisms][uh], [flat covers][flat] |
| §§1.2–1.3 | [Descent data for a square][square], [bundles on perfections][bundles] |
| §1.4 | [Prestack on perfections][prestack], [affine equalizer][equalizer] |
| §§1.6–1.7 | [Extending a frame after Frobenius pullback][frame] |
| §§1.8–1.9 | [Valuation refinement][refine], [conditional induction theorem][induction] |
| §2.1 | [Passing a v-cover to a finite stage][stage], [abstract continuity][cofiltered], [bundles on a limit come from a stage][limit] |

The continuity theorem of §1.9 for `U ↦ Vect(U_perf)` is not in the snapshot.
`PerfectionLimit.lean` proves that objects come from a stage. Its module docstring
also lists theorems on maps and on effective descent that the file does not contain.

The affine equalizer and the Amitsur complex put the coefficient module on opposite
sides of the tensor product. Use tensor symmetry when comparing the augmentations.
To check the proposed signatures, run `lake env lean roadmap/PerfectSchemeVDescent/Suggested.lean`
in a built Tau Ceti checkout. Inspect `#check @exact_augmentation_of_isVCover` in the
file's namespace. The type must retain p, primality, characteristic p and perfectness of
both rings.

For the Prisms étale comparison, §2.3 gives the localized length-one complex with ordinary
tensor products. The hypothesis `HasRemainingTiltDescent` on `work/etale-comparison`
involves tilts of tensor products. A separate comparison with the completed Čech nerve
in `tiltedSlice` and `liftedAdditive` is still needed.

The [earlier implementation ledger][ledger] records the original scouting notes.
The proof obligations live in the numbered sections of the mathematical roadmap.

## Transferring the package

Apply all six [patches](patches/) together. PrismaticCohomology, SchemeKTheoryOperations
and EnhancedDerivedSheaves separate out the classical site definitions. ArcTopologyAndDescent
adds the classical comparison and the varying-base argument. GeometricSatakeAndFusion
separates the fibre criterion and makes the internal dependencies readable by the generator.
KTheoryLowDegrees uses §2.5 for line bundles.

The patch base is [`c41578b`][base]. The same six supplier READMEs occur at
[`1203429`][tools], whose scripts support the [fingerprint record][fp]. That record
distinguishes changed proof obligations from edits to references and section boundaries.
Recheck it against the intended base if the suppliers have changed.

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
goal. Commit the two WittGrassmannian files together with the regenerated
`umbrellas/GRH.toml`, `umbrellas/GRH-targets.md` and `goals/GRH-items.md`, and
regenerate all five after each rebase.

[The coverage check](check_coverage.py) compares the generated IDs with the ownership
table and tests the two independent proof paths above. A missing section can otherwise
go unnoticed when an internal link renders correctly on GitHub but the generator skips it.

[snapshot]: https://github.com/dadaurs/TauCeti/commit/3fdb545388af0df8079c90de00139550dc499973
[uh]: ../TauCeti/AlgebraicGeometry/Descent/Perfection/UniversalHomeomorphism.lean
[flat]: ../TauCeti/AlgebraicGeometry/Descent/PerfectionFppf.lean
[square]: ../TauCeti/CategoryTheory/Sites/Descent/Square.lean
[bundles]: ../TauCeti/AlgebraicGeometry/VectorBundle/Perfection.lean
[prestack]: ../TauCeti/AlgebraicGeometry/Descent/Perfection/Prestack.lean
[equalizer]: ../TauCeti/RingTheory/Perfect/VCoverDescent.lean
[frame]: ../TauCeti/AlgebraicGeometry/Blowup/RelativeFrobeniusTrivialization.lean
[refine]: ../TauCeti/AlgebraicGeometry/Blowup/VCoverRefinement.lean
[induction]: ../TauCeti/AlgebraicGeometry/Descent/NoetherianInduction.lean
[stage]: ../TauCeti/AlgebraicGeometry/Limits/Affine/VCoverStage.lean
[limit]: ../TauCeti/AlgebraicGeometry/Descent/PerfectionLimit.lean
[cofiltered]: ../TauCeti/CategoryTheory/Sites/Descent/CofilteredLimit.lean
[ledger]: https://github.com/dadaurs/TauCeti/blob/3fdb545388af0df8079c90de00139550dc499973/roadmap/PerfectSchemeVDescent/README.md#L579-L894
[base]: https://github.com/dadaurs/TauCetiRoadmap/commit/c41578b4ba04eb4bfda4ccfa8f4f630a70ab2c74
[tools]: https://github.com/dadaurs/TauCetiRoadmap/commit/1203429d1c28e4a8e9dd9f19dce716ec2888ddef
[fp]: goals/fingerprint-changes/WittGrassmannian.toml
