# G2 notes
Plan: (1) RingTheory/Perfect/PointModule/UniversalQuotient.lean: structure `IsUniversalQuotient` (N bundle, q surjective, huniv) and uniqueness of (F',q) up to iso over F≅F₂, M≅M₂ (Cartesian).
(2) AG/Grassmannian/Perfect/Functor.lean: perfectPoints of G(r,E) with q := pullbackIso.hom ≫ PM(univQuotπ) is universal (via grassmannianSectionPoint at ⊤ for affine T).
(3) .../Perfect/Projective.lean: final theorem (V = q_m^*V0, G(r,V0), g from bijective_perfectPointsMap, ampleness lemma).
- U.lean (draft of file 1): COMPILES, needs docs only.
- A.lean = draft of AG/Grassmannian/Relative/AffinePoints.lean (points on affine T = Module.Grassmannian of global sections).
- c.sh NAME.. compiles drafts (o/ has oleans; import as `U`, `A`). A.lean, F.lean (Perfect/Functor.lean) COMPILE; docs/cleanup left. Next: P.lean (Projective).
- Q.lean = Frobenius/Perfection/Points.lean (X^perf → X stages iso on perfectPoints): COMPILES. P.lean = Perfect/Projective.lean in progress.
- ALL drafts compile, no sorry: U A Q W F P. Left: docs/cleanup, then place:
  U→RingTheory/Perfect/PointModule/UniversalQuotient, W→RingTheory/Perfect/PointModule/PullbackExteriorPower, A→AG/Grassmannian/Relative/AffinePoints,
  Q→AG/Frobenius/Perfection/Points, F→AG/Grassmannian/Perfect/Functor, P→AG/Grassmannian/Perfect/Projective. Check derivation of Stmts83 form, CHANGES.md.
- U.lean polished (docs done). Now polishing A, F, P (general base ring R, name IsUniversalQuotient.exists_isProjectiveOver_iso_perfectPoints)
- placed all six files in the tree (24 Dec); left: build, import minimality, lint, axioms, CHANGES.md, Stmts83 check
- lint, axioms, Check.lean (old statement) all pass; CHANGES.md written. Left: remove unneeded imports reported by imp.py (Elementwise in UniversalQuotient), rebuild.
DEFERRED (edits of existing files, not made): `perfectPointsMap_comp` belongs in Frobenius/Perfect/Points.lean;
 the isomorphism `E.det.obj ≅ ⋀^r E` for constant rank r (built inline in Projective.lean and Relative/Ample.lean) could be a lemma in VectorBundle/Determinant/LocallyConstantRank.lean;
 `PullbackExteriorPower.lean` could be merged into PointModule/ExteriorPower.lean (G4).
- DONE 24 Dec: all six files in the tree, built, linted, imports minimal, axioms standard. Nothing left.

Repair after review (done, builds): `nonempty_pullback_det_iso` uses `det_obj` + `locallyConstantExteriorPowerIso` (no new lemma
in VectorBundle/Determinant/LocallyConstantRank.lean needed any more: drop that DEFERRED item; Relative/Ample.lean could use the same
two-term isomorphism); `appAt_pointModuleGrassmannianQuotientπ` moved to `AlgebraicGeometry.Scheme.Modules`; docstrings say "finite projective".
