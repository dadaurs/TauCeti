STATE: DRAFT FINISHED. If you are not the draft agent: write TAKEN OVER here, port the draft to the committed inputs and finish the unit.

# P7c: exists_finite_family_separating
All own proofs are complete (no sorry; only standard axioms outside the stubs), linters pass. Compile: `./build.sh NAME` for draft/NAME.lean, in this order:
Cancel, NoetherianCover, Separation, SchemeCover, Stubs, Finite, lint (it renames the imports of drafts to P7cNAME; no output = no error; oleans in out/).

| draft | place in the tree | needs |
|---|---|---|
| draft/Cancel.lean | TauCeti/LinearAlgebra/TensorProduct/Cancel.lean | committed files only |
| draft/NoetherianCover.lean | TauCeti/RingTheory/Perfect/PointModule/NoetherianCover.lean | committed files only |
| draft/Separation.lean | TauCeti/RingTheory/Perfect/PointModule/Separation.lean | committed files only |
| draft/SchemeCover.lean | TauCeti/AlgebraicGeometry/Frobenius/Perfect/NoetherianCover.lean | committed files only |
| draft/Finite.lean | TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Sections/Finite.lean | stubs |

The first four are final: copy them, their imports already have the final names. In Finite.lean replace `public import P7cStubs` by the imports of the committed inputs
(G3, P7b; Witt.Resolution.Local and Mathlib.CategoryTheory.Subfunctor.Image are also used, and came through the stub file) and adapt names.

## Proof (simpler than the plan)
* `HasNoetherianCover F`: finitely many points of F over perfect rings with noetherian spectrum give all points over perfect fields. Then, for any family of pairs of sections of
  vector bundles on F, finitely many pairs define the common locus of agreement (`exists_finset_forall_eval_eq`; closedness by linear forms on the values).
* Applied to F × F and s ⊠ t, t ⊠ s it gives finitely many pairs that separate. One degree: `eval_tmul_eval_comm_of_tensorPow_iso`, i.e. T_{mr} ⊆ T_m for EVERY r > 0; the plan's
  condition that D^m is generated is not needed. The base loci T_m are never defined.
* Charts: only the resolutions of the types in S ∪ {μ} (G3 + `mem_wittTypeSubfunctor_iff_exists_demazureResolutionEnd_eq` of E1a), not the model of Gr_S and not the four products of the plan. So
  `hasNoetherianCover_prod_wittTypeSubfunctor` holds for every finite S. No field extension is needed. `hmod`, `hμ`, `hμS` are used only through P7b.

## Stubs (draft/Stubs.lean), exact statements there
* D3: `effectiveWittLatticeSubfunctor`, `wittTypeSubfunctor_le_effective S`, `wittDetLine p n`, `isVectorBundle_wittDetLine`.
* P5: abbreviations `wittTypeι p n S`, `schubertDetPow p n S m`.
* G3: `exists_projective_model_demazureResolution p μ` as in Stmts83. Used: X projective over Fp, hX, and the isomorphism e. The line bundles P are not used.
* P7a: `HasAmpleModel p n S` (only as a hypothesis passed to P7b).
* P7b: `exists_section_ne_zero`, `exists_sections_separating`, as in Stmts83, with `Majorizes` for `TypeLE`. Used: `exists_sections_separating` without its first conclusion `eval s Λ ≠ 0`.
Everything else is committed. If `schubertDetPow` is not reducible, or not the pullback of `tensorPow (wittDetLine p n) m`, the two arguments (bundle, isomorphism) in the last proof change.

## The plan
No statement is false, weak or missing. `exists_finite_family_separating` is proved as in Stmts83 (only `TypeLE` -> `Majorizes`). P7c uses G3 directly (the units list has it only through P7b).

## Quality pass
* Q1/Q2: searched cancellation in tensor products (only `IsPrimitive.tmul_left_injective` over Z, `tmul_ne_zero`), products of sections of point modules (none), noetherian covers (none),
  vanishing loci of elements of projective modules (`Module.Dual.eq_of_baseChange_eq` is reused), maps to Spec (ZMod n) (`subsingleton_hom_spec_zmod` is reused). Open PRs not searched.
* Q3: `eval_tmul_eval_comm_of_tensorPow_iso`: m ≠ 0 needed (M^0 is the unit module, whose sections can all be constant). Generation hypotheses were dropped. Finite type in
  `hasNoetherianCover_prod_..`: needed for the product to be noetherian. Rank r arbitrary everywhere (no line bundle needed).
* Q5: longest proof about 30 lines.

DEFERRED (edits to existing files): `tmul_left_injective_of_ne_zero` could go to LinearAlgebra/TensorProduct/Separation.lean, beside `tmul_ne_zero`; `tensorSection` to
RingTheory/Perfect/PointModule/Pow.lean; `PointModule.IsCartesian.restrict_eq_restrict_iff` to PointModule/VCover.lean or Basic.lean.
