STATE: DRAFT FINISHED (workflow ahead.js: later units are drafted against the statements of Stmts83.lean while their inputs are being proved). If you are not the draft agent: if this line says DRAFT IN PROGRESS and a file in this folder changed in the last 20 minutes, wait with sleeps until it says DRAFT FINISHED; otherwise write TAKEN OVER here, take over what is in this folder, port it to the committed inputs and finish the unit.

# P8b: result
`HasAmpleModel.insert` is proved as in Stmts83 (`Majorizes` for `TypeLE`; form checked in src/P8b/Check.lean). All own proofs are complete; sorry only in src/P8b/Stubs.lean.
The three general files have no stub, use only committed inputs (R0, R1, N1a, N1b, N1c) and standard axioms: they can go into the tree NOW. #lint and the style linters are clean.

| draft (src/P8b/) | place in the tree | content | needs |
|---|---|---|---|
| VCover.lean | TauCeti/AlgebraicGeometry/Frobenius/Perfect/VCover.lean | `AlgebraicGeometry.isVSurjective_specMap_iff_isVCover_pi`, `IsVSurjective.hom_ext_of_isReduced`, `IsVSurjective.exists_isVCover_comp_eq` | committed |
| ClosedImage.lean | TauCeti/AlgebraicGeometry/Frobenius/Perfect/ClosedImage.lean | `TauCeti.exists_iso_perfectPoints_of_universallyClosed` | committed |
| Representability.lean | TauCeti/AlgebraicGeometry/Frobenius/Perfect/PointModule/Representability.lean | `PointModule.IsVectorBundle.exists_isAmple_pullback_iso`, `PointModule.IsVectorBundle.exists_isProjectiveOver_iso_perfectPoints` | committed |
| Cover.lean | TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Resolution/Cover.lean | `exists_isProjectiveOver_cover_wittTypeSubfunctor p S` | G3 |
| Step.lean | TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Projective/Step.lean | `existsUnique_wittTypeSubfunctor_map_eq_of_isVCover`, `HasAmpleModel.insert` | W3, D3, P7a, P7c, P8a, Cover |

To port: copy the files; replace `import P8b.VCover|ClosedImage|Representability|Cover` and `import P8a.ProjectiveSpace` by the tree modules; `public import P8b.Stubs` in Cover.lean by the file of G3
(public imports TypeUnion, Perfect.Points, Perfection, ProjectiveOver.Basic, and Resolution.Local, are listed already; check which are still needed), in Step.lean by the files of P7a (`HasAmpleModel`; public),
P7c and W3 (non public, except TypeUnion if it is not reexported). Keep imports sorted. Build.
Compile the drafts: ./c.sh Name [-o] (order VCover, ClosedImage, Representability, Stubs, Cover, Step, Check, Lint). lib/P8a is a copy of the oleans of the draft of P8a. If the tree changes, delete the file `path`.
./imp.sh Name lists removable imports (run on the general files: done).

# Proof
* VCover: points over perfect rings lift along a finite v-surjective family of quasi-compact morphisms after a finite v-cover by perfect rings (affine cover of the base change, then `exists_perfectRing_isPRadical`).
* ClosedImage: steps 1, 3 of the plan for any functor F with gluing along finite v-covers, any scheme Z (not separated), any finite family of universally closed `Y i -> Z` which covers the field points. Only
  existence of the glued point is assumed: uniqueness follows from the injectivity of Phi.
* Representability: step 4; Z any proper scheme over F_p with an ample line bundle; the morphisms `Y i -> Z` come from full faithfulness. Projectivity of X by `IsProjectiveOver.of_isAmple`.
* Step: step 2 (`le_iff_forall_perfectField`), W3 + L0 for the gluing, P7c and P8a for Phi, the resolutions of ALL types of S + mu as cover (not the model of Gr_S). `hmod`, `hmu`, `hmuS` are used only through P7c.

# Stubs (src/P8b/Stubs.lean, exact text there; same as in Stmts83 with Majorizes for TypeLE)
* D3: `effectiveWittLatticeSubfunctor p n`, `wittTypeSubfunctor_le_effective S`, `wittDetLine p n`, `isVectorBundle_wittDetLine : (wittDetLine p n).IsVectorBundle 1`.
* D3/P5: abbreviations `wittTypeι p n S := Subfunctor.homOfLe (wittTypeSubfunctor_le_effective S)`, `schubertDetPow p n S m := (PointModule.pullback (wittTypeι p n S)).obj (tensorPow (wittDetLine p n) m)`.
  Both must stay reducible (or the isomorphism `pullbackTensorPowIso` and `hDm` in the last proof change).
* W3: `existsUnique_perfectWittLatticeFunctor_map_eq_of_isVCover f hf Λ h`.
* G3: `exists_projective_model_demazureResolution p μ`; only X, hX, e are used.
* P7a: `HasAmpleModel p n S`, and `hasAmpleModel_iff` (not in Stmts83, but in the draft of P7a with the same text).
* P7c: `exists_finite_family_separating hS hmod hμ hμS`.

# The plan
No statement of the plan is false, too weak or missing.
* `Cover.lean` repeats the construction in `hasNoetherianCover_prod_wittTypeSubfunctor` of the draft of P7c (`η`, `hη`). Do it once: P7c should import Resolution/Cover.lean and use
  `obtain ⟨X, _, _, hX, η, hη⟩ := exists_isProjectiveOver_cover_wittTypeSubfunctor p S`.
* R2 has a private `isVSurjective_specMap` (one direction of `isVSurjective_specMap_iff_isVCover_pi`): replace it by the lemma here.
* `existsUnique_wittTypeSubfunctor_map_eq_of_isVCover` is best placed in the file of W3 (WG/VDescent.lean, needs TypeUnion). It is in Step.lean only because W3 is not finished.

# Quality pass
* Q1/Q2: looked for extension of morphisms equal on a surjective cover (`ext_of_isDominant` needs a separated target, `ext_of_forall_fromSpecResidueField_eq` is the case of residue fields), families of spectra and
  v-covers (`isVSurjective_specMap_iff` is for one map), affine refinements (`exists_isAffine_of_mem_vTopology` needs perfect qcqs schemes and gives no ring maps), closed images. Open PRs not searched.
* Q3: quasi-compactness of `g i`, `c i` dropped (universally closed implies it), separatedness of Z dropped in ClosedImage, `p = 0` on Z derived. `0 < m` is needed (D^0 is the unit). Finiteness of the families is needed
  for v-covers and for the image to be closed. `hμ`, `hμS` in `insert`: conditions of the induction step, passed to P7c (`insert` is contained in the final theorem, which has no condition).
* Q5: longest proof 32 lines.
* The gluing hypothesis `hF` is written out in the two general theorems (and one private one); if a reviewer objects, introduce a definition with an iff lemma.

# DEFERRED (edits of existing files, not made)
* `isVSurjective_specMap_iff_isVCover_pi` belongs in Morphisms/VSurjective.lean beside `isVSurjective_specMap_iff`; `IsVSurjective.hom_ext_of_isReduced` in Morphisms/Immersion.lean beside
  `ext_of_forall_fromSpecResidueField_eq`, which is a special case of its argument.
