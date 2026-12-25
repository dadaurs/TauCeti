STATE: DRAFT FINISHED (workflow ahead.js: later units are drafted against the statements of Stmts83.lean while their inputs are being proved). If you are not the draft agent: if this line says DRAFT FINISHED and a file in this folder changed in the last 20 minutes, wait with sleeps until it says DRAFT FINISHED; otherwise write TAKEN OVER here, take over what is in this folder, port it to the committed inputs and finish the unit.

# P8a: result
All proofs complete, no sorry, no stub in the four files; standard axioms; #lint and the style linters are clean. NO input of D3 or L0 is used:
the theorem is proved for every functor F, line bundle M and sections s, so P8a can go into the tree NOW (inputs R0, N1a, N1b only, all committed).

| draft (src/P8a/) | place in the tree | content |
|---|---|---|
| Proportional.lean | TauCeti/RingTheory/PicardGroup/Proportional.lean | `Module.Invertible.exists_linearEquiv_apply_eq_iff_tmul_eq` |
| Span.lean | TauCeti/RingTheory/Perfect/PointModule/Span.lean | `PointModule.IsCartesian.span_range_eq_top_of_forall_isField`, `IsVectorBundle.invertible`, `IsVectorBundle.span_range_eval_eq_top` |
| AffinePoints.lean | TauCeti/AlgebraicGeometry/LineBundle/ProjectiveMap/AffinePoints.lean | `TauCeti.AlgebraicGeometry.existsUnique_specHom_proj_of_span_eq_top` |
| ProjectiveSpace.lean | TauCeti/AlgebraicGeometry/Frobenius/Perfect/PointModule/ProjectiveSpace.lean | `pointModuleCoordinate R p i`, `IsVectorBundle.existsUnique_hom_perfectPoints_proj`, `app_eq_app_iff_tmul_eval_eq`, `IsVectorBundle.exists_hom_perfectPoints_proj_isAmple` |

To port: copy the files, in ProjectiveSpace.lean replace `import P8a.AffinePoints|Proportional|Span` by the tree modules (keep imports sorted), build.
WG/Projective/Map.lean is NOT needed: the statement of Stmts83 is an instance (8 lines, proved in src/P8a/Check.lean); P8b uses the general theorem directly.
Compile drafts: ./c.sh Name [-o] (oleans in lib/P8a; order Proportional, AffinePoints, Span, ProjectiveSpace, Check, Lint).

# Stubs (only in src/P8a/Check.lean, only to check the interface; all owned by D3, statements copied from Stmts83)
* `effectiveWittLatticeSubfunctor p n : Subfunctor (perfectWittLatticeFunctor p n)` (field `map` is sorry)
* `wittTypeSubfunctor_le_effective S : wittTypeSubfunctor p n S <= effectiveWittLatticeSubfunctor p n`
* `wittDetLine p n : PointModule (effectiveWittLatticeSubfunctor p n).toFunctor`
* `isVectorBundle_wittDetLine : (wittDetLine p n).IsVectorBundle 1`
* `wittTypeι p n S`, `schubertDetPow p n S m`: literal definitions.

# Changes against Stmts83 (also in CHANGES.md)
* any F, M, index type I : Type u finite (Stmts83: ULift (Fin N) with s indexed by Fin N); the criterion for equal images holds over every perfect ring, not only fields.
* No statement of the plan is false, too weak or missing for this unit.

# DEFERRED (edits of existing files, not made)
* Perfect/PointModule/VectorBundle.lean: the private `valueEquiv` could be a public A-linear form of `pointModuleValue` in PointModule/Basic.lean,
  stated for Γ(x^* E, ⊤) with its A-module structure; it would replace `twistingSheafValueEquiv` here.
* Perfect/PointModule/Sections.lean: the private `toPointModuleSections` (section of the module of points given by s in Γ(E, ⊤), Y any scheme) could be public;
  `pointModuleCoordinate R p i` is its value on the coordinate section.
* `IsVectorBundle.invertible` belongs in RingTheory/Perfect/PointModule/Basic.lean.

# Dead ends
* `local notation` with `Fp.{u} p` is rejected (quotPrecheck), and `Fp p` leaves the universe free; hence the version over any R, and `Fp.{u} p` written out in the last theorem.
* `rw` with sections over `g ⁻¹ᵁ ⊤` fails; use `pullbackSectionsLE .. ⊤ ⊤` in statements.
