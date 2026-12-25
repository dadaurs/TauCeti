# Bhatt–Scholze, *Projectivity of the Witt vector affine Grassmannian*: coverage

State of `bs17/vdescent-sync` on 24 December 2026. "Done" means proved on the branch or already in Tau Ceti main.
Sizes are planned lines of Lean before review. On the three parts measured so far, the finished code was 1.4 times as long.

## Summary

| | Planned lines | With the factor 1.4 | Parts |
|---|---|---|---|
| Written so far on the branch | – | 36,000 (actual) | – |
| Still needed for Theorem 8.3 | 11,250 | about 16,000 | 32 |
| Everything else with an estimate | about 49,000 | about 69,000 | 100 |
| Blocked by missing theory | not in the totals | | |

## Sections 2–4: v-topology, perfect schemes, descent

| Result | State | What is missing | Planned lines |
|---|---|---|---|
| 2.1–2.4 v-covers, valuation tests, refinement | done | | |
| 2.5–2.6 inductive level | not started | not needed: the branch uses Noetherian induction | 700 |
| 2.7–2.8 h-topology, h-sheaves | done | (through generating covers) | |
| 2.9–2.15 criteria, change of topology | partly done | done for stacks; the version for complexes; the version for spaces needs ∞-categories | with 11.40–11.45 |
| 3.1–3.9 perfection, line bundles, étale site | done | | |
| 3.10–3.15 perfectly finitely presented maps, models | done | | |
| 3.16–3.17 Tor-independence | done | | |
| 3.18 base change for D_qc | not started | the affine Tor statement exists | 400 |
| 4.1 (i) cohomology, length one | mostly done | comparison with the site of all F_p-schemes (written, in review) | 700 |
| 4.1 (ii), 4.4 vector bundles, length one | done | also for non-affine schemes | |
| 4.1, 4.4 for W_n and W, affine | not started | induction on the length, limit | 1,500 |
| 4.1, 4.4 for W_n and W, non-affine | not started | gluing of Witt modules | 800 |
| 4.2 subcanonicity | not started | not needed for 8.3 | 400 |
| 4.5 transfer to all schemes | mostly done | done for stacks; the version for spaces needs ∞-categories | not estimated |
| 4.6 (i) excision triangle | partly done | long exact sequence in review; then the affine case and the natural triangle | 1,200 |
| 4.6 (ii) gluing of bundles | done | (without Noetherian hypothesis) | |

## Sections 5–6: determinants, descent along proper maps

| Result | State | What is missing | Planned lines |
|---|---|---|---|
| 5.1, 5.2, 5.4 graded lines | mostly done | the grading with its signs | 750 |
| 5.3 determinant of perfect complexes | not started | as a determinant functor; as a map of spectra it needs K-theory | 2,000 |
| 5.5–5.7 dévissage, supported determinant | blocked | localization for K-theory spectra; a truncated form needs alterations | (3,250 for the truncated form, without alterations) |
| 6.1 descent along maps with connected fibres | not started | the case needed for 8.3 is treated there | 1,200 |
| 6.2–6.10 fibral criterion | not started | not needed for 8.3 | 5,000 |
| 6.11 triviality of the product of determinants | not started | follows from 8.8 | 150 |
| 6.12–6.13 | not started | Raynaud–Gruson flattening, bundles over valuation rings | 3,500 |
| 6.14 | done | | |

## Sections 7–8: lattices, Demazure resolution, Theorem 8.3

| Result | State | What is missing | Planned lines |
|---|---|---|---|
| 7.1–7.9 types, isogenies, closedness | done | | |
| 7.10–7.11 Demazure scheme | partly done | the functor is done; representability over a base | 700 |
| 7.13–7.14 image and functions | partly done | image done; functions are part of 8.3; higher cohomology | 1,500 |
| 8.1 the functor | done | | |
| 8.4–8.7, 8.9 the resolution | not started | for 8.3 | 3,300 |
| 8.8 the line bundle and its uniqueness | not started | for 8.3 | 3,450 |
| 8.10–8.11 nefness, bigness | not started | the proof of 8.3 uses another argument | 150 |
| **Theorem 8.3** projectivity | partly done | the positivity criterion is done; sections, embedding, induction (started) | 4,500 |
| 8.2 Zhu's result | not started | corollary of 8.3 | 100 |

## Sections 9–10: affine Grassmannians, central extension

| Result | State | What is missing | Planned lines |
|---|---|---|---|
| 9.1–9.2 loop groups | not started | ramified Witt vectors, strict ind-schemes | 2,300 |
| 9.4–9.5 Gr as a quotient, GL_n | not started | torsors, sheafification | 1,800 |
| 9.6 general G | not started | without parahoric group schemes | 3,000 |
| 9.7 components | blocked | Kottwitz map, parahoric group schemes | (more than 5,000) |
| 10.1–10.3 Gr of SL_n and the extension | not started | relative determinants | 1,800 |
| 10.4 tame symbol | not started | comparison with 10.3 | 1,500 |
| 10.5 sections | not started | | 500 |

## Sections 11–12: derived descent, K-theory

| Result | State | What is missing | Planned lines |
|---|---|---|---|
| 11.2 (1), (3), 11.30, 11.33, 11.34 descent of D_qc | not started | on homotopy categories; affine 2,400, general 2,000 | 4,400 |
| 11.2 (2) perfect complexes, also over W_n and W | not started | proof to be refereed; hypercovers have an open point | 2,650 |
| 11.2 (4), 11.36–11.39 hyperdescent | not started | affine case | 1,000 |
| 11.2 as a statement on ∞-categories, 11.12 | blocked | localization for families, derived Čech nerves | (8,000, and 35,000 for 11.12) |
| 11.6–11.11 perfect simplicial rings | not started | | 350 |
| 11.14–11.23 descendability | partly done | first part done; tensor structure on D(A) in repair after review | 2,000 |
| 11.25, 11.27 h-covers are descendable | not started | affine 1,600, general 900 | 2,500 |
| 11.26 valuation criterion | not started | | 1,000 |
| 11.28 blowup squares of D_qc | not started | full faithfulness; the rest with the general form of 11.2 | 300 |
| 11.29, 11.31, 11.32, 11.35 | done | | |
| 11.40–11.45 Witt cohomology with F or p inverted | partly done | | 2,700 |
| 12.1–12.3, 12.14, 12.15, 12.18 | partly done | statements on π₀ and π₁ | 650 |
| 12.4–12.13, 12.16, 12.17 | blocked | group completion, spectra, Γ-spaces | (not estimated) |

Items 4.3, 7.12, 9.3, 10.6, 11.1, 11.3–11.5, 11.13 and 11.24 are definitions, comments or open questions.
