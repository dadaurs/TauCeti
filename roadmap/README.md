# Bhatt–Scholze Witt vector affine Grassmannian: roadmap workspace

This directory is a local draft, laid out as in
[TauCetiRoadmap](https://github.com/TauCetiProject/TauCetiRoadmap). It lives on the TauCeti
branch `roadmap/witt-grassmannian`, a worktree of `~/Projects/Prisms/work/TauCeti` based on
`work/etale-comparison`. Keep it out of any commit that becomes a TauCeti pull request: roadmaps
belong in TauCetiRoadmap.

- `PerfectSchemeVDescent/`: the roadmap (`README.md` is definitive; `metadata.toml`;
  `Suggested.lean`). It owns the parts of BS17 that no existing roadmap states, and its scope
  table assigns the results of each section of the paper to their owners.
- `umbrellas/WittGrassmannian.toml`: the hand-written fields of an umbrella whose root is
  `PerfectSchemeVDescent`. TauCetiRoadmap's `gen_umbrella.py` generates the member areas and the
  target list `WittGrassmannian-targets.md` from the *Needs:* lines.
- `patches/`: edits to existing roadmaps that go in the same TauCetiRoadmap pull request.
  - `GeometricSatakeAndFusion-0.22-needs.patch` restricts §0.22 to `m ≥ 2`, takes `m = 1` from
    §2.5, and replaces its EnhancedDerivedSheaves §E2.8 input with §§2.2 and 2.5.
  - `KTheoryLowDegrees-14.4-needs.patch` points the v-descent of line bundles at §2.5. Before the
    patch it cited a SchemeKTheoryOperations §4.10 statement that does not exist.
  - Four `*-classical-split.patch` files move the classical statements that v-descent needs out of
    sections that also contain ∞-categorical theorems. Each new section is written with a letter
    suffix. Its old section cites it, and nothing is stated twice.
    - EnhancedDerivedSheaves §E2.8a: the perfect h-topology and the inductive level of proper
      surjections, moved verbatim from §E2.8. The h-topology's need *QuasicoherentDerived* is
      dropped, because defining the topology does not use it.
    - PrismaticCohomology §2.0a: v-covers of schemes and the finite-presentation refinement,
      moved from §2.0. It points to Tau Ceti's `RingHom.IsVCover`.
    - SchemeKTheoryOperations §4.10a: the v-topology on perfect schemes, moved from §4.10.
    - ArcTopologyAndDescent §1.4a: new; the abstract blowup criterion for sheaves of sets and
      stacks in groupoids.
    - ArcTopologyAndDescent §3.4a: new; continuous h-to-v descent for sets and groupoids, and
      the comparison of fppf and v-cohomology through Čech double complexes. §§1.3, 1.5 and 1.6
      now cite §2.0a, §4.10a and §E2.8a; §§1.4 and 3.4 keep the space-valued cases.

Both patches apply cleanly to the TauCetiRoadmap clone at `~/Projects/TauCetiRoadmap` (commit
`c41578b`): `git apply --check roadmap/patches/*.patch`.

The local branch `local/perfect-scheme-vdescent` of that clone holds the draft with the patches
applied, as local commits that are never pushed. On it:

- `check_roadmap_topics.py` passes;
- `check_sections.py --base main` reports no cycles, unresolved references or missing *Needs:*;
- `gen_umbrella.py --fix` generates the umbrella: 100 areas, about 3,000 items.

Known limitations of the generated umbrella:

- GeometricSatakeAndFusion writes its internal *Needs:* as markdown anchor links, which the
  generator does not read. So GS0 sections reached through those links (§§0.17, 0.21, 0.22,
  0.25, 0.26, …) are not scheduled. Converting them to `§0.NN` ids would fix this.
- GS §§0.31, 0.36 and CrystallineCohomologyPartII §§1.5–1.6 have no consumer here and are not
  in the umbrella.
- Dependency sizes, with all patches applied: Layers 0–2 need at most 80 items each, and Layer 3
  §§3.1–3.2 need 133. None of these depend on any ∞-categorical section: the only
  EnhancedDerivedSheaves section they use is §E2.8a, and they avoid PrismaticCohomology §2.0.
  §3.3 needs about 2,770 items through GeometricSatakeAndFusion §0.16. Layer 4 needs between
  340 and 2,970 items; §§4.3–4.4 are the derived-category results of BS17 §11 and do need
  ∞-categories.

## Checking

`Suggested.lean` imports Mathlib and three upstream TauCeti modules. It compiles with only
`sorry` warnings when run as `lake env lean` from `~/Projects/Prisms/work/TauCeti` (TauCeti at
`5df25fa`, Lean v4.37.0-rc1).

## Reference material

- Paper source: arXiv:1507.06490v3.
- Axiom's Lean Stacks Project, blobless clone at `~/Projects/AxiomStacks` (Lean v4.37.0, a newer
  Mathlib than TauCeti). Tags 0EXB–0EXE and 0EXH are the provenance for §§1.2–2.1 and for
  GeometricSatakeAndFusion §0.23. It is a port source, not a Lake dependency: TauCeti's lakefile is
  human-owned and the pins differ.

## Relation to the Prisms étale comparison

The open hypothesis `HasRemainingTiltDescent`
(`TauCeti/AlgebraicGeometry/Sites/Etale/Perfectoid/TiltFlatValuation.lean`, branch
`work/etale-comparison`) asks for Čech descent of the localized tilt along finite v-families of
valuation-product covers. PerfectSchemeVDescent §2.3 gives Amitsur exactness of a perfect ring,
localized at an element, along a v-cover, with ordinary tensor products. The tilted Čech nerve in
that hypothesis is built from tilts of tensor products. That is a completed object, so §2.3 is
only the uncompleted input. Whether d-completion of the §2.3 complex already gives the completed
nerve has not been checked: perfect rings have bounded d-power torsion, but a comparison of the
nerves is still needed. Read `tiltedSlice` and `liftedAdditive` before claiming that §2.3
discharges the hypothesis.

## §2.1 dependency ledger (v-descent of Vect on perfect schemes), against TauCeti main 1d6a8ac64b7 (2026-12-19)

| Leaf | Status on main | Where / note |
|---|---|---|
| Finite projective modules over filtered ring colimits (objects) | local, built | `ModuleCat/FiniteProjective/Colimit.lean` (this worktree, uncommitted) |
| Maps of base-changed modules descend; equalities at later stage | present | `ModuleCat/FinitePresentation/Descent.lean` |
| Affine dictionary: pullback of `M~` along `Spec φ` is `(S ⊗ M)~` | present | `Modules/Tilde/Basic.lean` `tildeFunctorCompPullbackIso` |
| Cofiltered affine-transition limits of schemes, fp-scheme descent | present | `Limits/Affine/*`, `Limits/Descent.lean` (01ZM) |
| Finite locally free sheaves on such limits come from a stage (01ZR) | absent | rank 1 only in open PR #58809 (`LineBundle/Limit/Basic.lean`) |
| Perfection; X_perf → X universal homeomorphism | present | `Frobenius/Perfection.lean` |
| X_perf = lim of Frobenius tower | absent | needed for §1.3 via 01ZR |
| §1.3 colim_F Vect(U) ≃ Vect(U_perf) | absent | Phase A + B in progress |
| Zariski / fpqc stack of qcoh modules; fpqc descent of finite locally free | present | `Descent/QuasicoherentSheaf/{Zariski,Fpqc}.lean`, `Descent/FiniteLocallyFreeSheaf/*` |
| h-site (finite type), big h-topology | present | `Sites/H.lean`, `Sites/Big/H.lean` |
| Affine v-covers are limits of fp v-covers (BS17 2.12) | present | `Limits/Affine/VCover.lean` |
| v-topology on schemes, h-to-v criterion (BS17 2.8/2.9, Arc §§1.3, 3.4a) | absent | |
| Abstract blowup squares | absent | |
| Blowups (charts, ample, cohomology, strict transform, …) | present | `Blowup/*` |
| Chow's lemma; finiteness of proper coherent cohomology | present | `Chow.lean`, `Cohomology/Proper/*` |
| Serre vanishing | present | `Cohomology/Ample.lean` and others |
| Theorem on formal functions | partial | injectivity only: `AdicThickeningSystem/InfinitesimalFiberSections.lean` |
| Grothendieck existence | partial | category `CoherentFormalModule` exists; existence theorem absent |
| Flattening by blowup (Raynaud–Gruson), or another reduction of abstract blowups to blowups | absent | largest single gap |
| §1.1 excision on perfections, §1.2 gluing | absent | need the four rows above |
| Perfection preserves flatness / fppf stack of U ↦ Vect(U_perf) | unchecked | |
