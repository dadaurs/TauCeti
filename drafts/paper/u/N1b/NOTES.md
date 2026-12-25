# N1b notes
Plan (4 files; drafts here with these names, c.sh X compiles draft X):
1. HomGluing -> RingTheory/Perfect/PointModule/HomGluing.lean: morphisms of Cartesian modules glue from a family of points x i (abstract F),
   by a relation Rel n m tested on field points, elements glued with IsCartesian.existsUnique_restrict_eq.
2. SheafAff -> AlgebraicGeometry/Modules/Gluing/AffineOpens.lean: presheaf of modules N on affine opens with localizations => qc sheaf E with E|aff = N
   (P(U)=compatible families, then sheafify; isQuasicoherent_sheafification_of_isLocalizedModule, bijective_sheafificationAdjunction_unit_app_of_isLocalizedModule).
3. VectorBundle -> Frobenius/Perfect/PointModule/VectorBundle.lean: isVectorBundle_pointModuleFunctor (isBaseChange_app_pullbackSectionsLE_of_isIso).
4. Gluing -> .../PointModule/Gluing.lean: exists_pointModuleFunctor_iso.
HomGluing draft proofs done if c.sh silent; then docs
HomGluing.lean proofs done (needs docs); next AffinePoints.lean (perfectPoints: isVCovering_fromSpec, hom gluing over affine opens)
HomGluing in tree & built (re-run ll.sh for long lines before finish). hb.sh Draft Mod/Path installs+builds.
AffineOpens.lean (-> Frobenius/Perfect/PointModule/AffineOpens.lean) proofs done, docs partly. exists_iso_of_affineOpens is what Gluing uses. Next SheafAff.lean
SheafAff.lean almost done (two IsIso sorries -> private isIso_of_bijective via isoMk); final place Modules/Quasicoherent/AffineOpens.lean. Next VectorBundle.lean
VectorBundle.lean: isCartesian proof nearly done (split in lemmas in progress), then finite/projective/rank via moduleSpecΓFunctor
VectorBundle proofs done. Next Gluing.lean. Need trees: AffineOpens -> PointModule/AffineOpens, SheafAff -> Modules/Quasicoherent/AffineOpens (install for compile)
ALL PROOFS DONE (Gluing.lean draft compiles). Left: docs/headers, long lines, <50-line proofs, rubrics, install Gluing, lint, CHANGES.md
DONE: five files in tree, built, linted, axioms ok, CHANGES.md updated. Final drafts = tree files.
DEFERRED (edits of existing files, not made): `perfectSectionsMap` and `map_perfectSectionsMap_fromSpec` could move to Frobenius/Perfect/Points.lean;
`IsCartesian.existsUnique_linearMap` to RingTheory/Perfect/PointModule/Basic.lean (then `exists_addEquiv` in VCover.lean could use it), also the private
`restrict_restrict_of_comp_eq`; `isIso_of_forall_bijective` (presheaves of modules) into Algebra/Category/ModuleCat/Presheaf, where Submodule.lean `isIso_lift`
has the same argument inline; Sites/Big/AffineOpensLimit.lean could use `Scheme.affineOpensInclusion`.

# REPAIR ROUND (drafts in r2/, compile with r2/c.sh X)
Findings: VectorBundle -> rev/V.lean proof (+docs); Gluing -> fromSpec_appLE_self; hflat removed from affine theorem.
Design: HomGluing core = IsImage over ALL perfect rings, hypothesis `structure IsDescentFamily M y f` (gluing of elements + separation after any base change; index any type);
v-version (flat M, compat on fields) derived. AffineOpens.lean: lemma `IsCartesian.exists_isQuasicoherent_linearEquiv` (E qc sheaf with values of M, moved from Gluing),
elements glue over affine covers of Spec B via that sheaf on Spec B applied to pullback M along y => IsDescentFamily; affine theorem for all Cartesian M.
isVCovering_fromSpec (only used for old proof) dropped with its helpers. Gluing: qc version `exists_isQuasicoherent_pointModuleFunctor_iso`, then vector bundles.
r2/HomGluing.lean in tree+built; r2/AffineOpens.lean: descent along affine covers compiles (isDescentFamily_of_iSup_eq_top); left: map_restrict (HomGluing cleanup: exists_linearMap_restrict_comp), final theorem of AffineOpens, then Gluing, VectorBundle, docs, lint, CHANGES.
REPAIR DONE: r2/{HomGluing,AffineOpens,Gluing,VectorBundle}.lean = tree files, built, linted (r2/chk.lean), axioms ok, CHANGES.md updated.
DEFERRED update: `restrict_restrict_of_comp_eq`, `restrict_restrict_eq_of_comp_eq` are now public in HomGluing.lean and belong in PointModule/Basic.lean.
Dead end: do not unfold `restrict` of a pullback module (not exposed): use `restrict_pullback`; mixing it in one term with ∃! timed out, hence the lemma with `fromSpec ≫ y`.
