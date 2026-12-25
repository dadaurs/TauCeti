STATE: DRAFT FINISHED (workflow ahead.js: later units are drafted against the statements of Stmts83.lean while their inputs are being proved). If you are not the draft agent: if this line says DRAFT IN PROGRESS and a file in this folder changed in the last 20 minutes, wait with sleeps until it says DRAFT FINISHED; otherwise write TAKEN OVER here, take over what is in this folder, port it to the committed inputs and finish the unit.

# P5: draft finished, all own proofs complete (sorry only in src/P5x/StubsD3.lean)
Build: `./c.sh Name [-o]` compiles src/P5x/Name.lean (order: StubsD3, SectionGluing, Dual, Gluing with -o, then Check). If the tree changes, delete the file `path` and rebuild.

## Files and their place in the tree
| draft (src/P5x/) | place | needs D3? |
|---|---|---|
| SectionGluing.lean | TauCeti/RingTheory/Perfect/PointModule/SectionGluing.lean | no, can go in now |
| Dual.lean | TauCeti/RingTheory/Perfect/PointModule/Dual.lean | no, can go in now |
| Gluing.lean | TauCeti/AlgebraicGeometry/AffineGrassmannian/Witt/Sections/Gluing.lean | only its last section, "Powers of the determinant line" |
| Check.lean | stays here: derives the statement of Stmts83, the form used by (E) of P7a, and prints the axioms | |
To finish: copy the files, replace `import P5x.Dual`, `P5x.SectionGluing` by the module names, `public import P5x.StubsD3` by the D3 file with the determinant line
(plus `Resolution.Basic` if it is not reexported), adapt names, keep imports sorted, `lake build` the three modules.

## Declarations
* `PointModule.IsCartesian.existsUnique_section_of_isVCovering`: sections of Cartesian modules with flat values glue along v-covering families of points, compatibility at fields only.
* `PointModule.restrict_restrict_id_eval`; `PointModule.IsCartesian.exists_natural_dual`.
* `restrict_eval_eq_restrict_eval_of_demazureResolution`: a section over the resolution is constant on fibres (any Cartesian `M` on a subfunctor `G`, flat value at the point).
* `existsUnique_section_wittTypeSubfunctor_insert`: the gluing for any Cartesian `M` with flat values on a subfunctor `G` with maps `π`, `i`, `j` over the lattices.
* `resolutionDetPow`, `existsUnique_section_insert`.

## Stubs (all owned by D3; exact text in src/P5x/StubsD3.lean)
* `effectiveWittLatticeSubfunctor p n : Subfunctor (perfectWittLatticeFunctor p n)` (map is a sorry)
* `wittTypeSubfunctor_le_effective S : wittTypeSubfunctor p n S ≤ effectiveWittLatticeSubfunctor p n`
* `wittDetLine p n : PointModule (effectiveWittLatticeSubfunctor p n).toFunctor`
* `isVectorBundle_wittDetLine : (wittDetLine p n).IsVectorBundle 1`
* `demazureResolutionToEffective μ : demazureResolution p n μ ⟶ (effectiveWittLatticeSubfunctor p n).toFunctor := Subfunctor.lift (demazureResolutionEnd μ) _`
* `demazureResolutionToEffective_ι μ : demazureResolutionToEffective μ ≫ Subfunctor.ι _ = demazureResolutionEnd μ` (NOT in Stmts83; `Subfunctor.lift_ι _ _`. D3 must export it,
  because the body of the map is hidden outside its file)
* `wittTypeι p n S := Subfunctor.homOfLe (wittTypeSubfunctor_le_effective S)` and
  `schubertDetPow p n S m := (PointModule.pullback (wittTypeι p n S)).obj (tensorPow (wittDetLine p n) m)`, abbreviations. If `wittTypeι` becomes a def, export `wittTypeι p n S ≫ Subfunctor.ι _ = Subfunctor.ι _`.
Not stubs, taken from the tree: E1a, L0, L1, R0, N1a, N1b (committed), E1b (`Resolution/NaturalFunction.lean`, in the tree, not yet committed when this was written).

## Test of the plan
The statement of the plan is true and sufficient. Improvements: `hS : S.Finite` is not needed (the cover of E1a is regrouped into the member of `μ` and one product);
`hst` is needed over perfect fields only; `m` is implicit and `μ` implicit.

## Quality pass
* Q1: nothing in Mathlib (modules on functors of perfect rings, lattices). Existence of functionals: Mathlib `Module.forall_dual_apply_eq_zero_iff` is used.
* Q2: looked for: gluing of sections (`existsUnique_hom_of_isVCovering` is reused through the unit module), `existsUnique_restrict_eq`, natural functions on chains, functionals on values of modules. No duplicate in
  the tree. Open PRs not searched (Q2 line must begin `declined` or be done before the PR).
* Q3: dropped: `hS` finite; `hst` weakened to fields; projective values weakened to flat; vector bundle weakened to Cartesian; base field of E1b.
  Kept: flat values in the gluing theorems. False without it: where two components with coordinates `x`, `y` on them (`x` zero on one, `y` zero on the other) meet, the module `O/(x - y)` has the nonzero
  element `x`, which is zero on both (`x = (x - y) h` would give `h = 1` on one and `h = 0` on the other).
  `hπ`, `hi`, `hj`: they say that the maps are the end of a chain and the inclusions. Without them `i`, `j` could send lattices elsewhere, and nothing relates the values.
  `hM` Cartesian: without it elements do not descend. `hst`: necessary for the existence.
  NOT decided (write `declined`): flat value in `restrict_eval_eq_restrict_eval_of_demazureResolution` (it may follow from Rψ_*O = O also for other modules).
* Q4: no unused section variables (linter). * Q5: longest proof 36 lines.
* `#lint` clean on the three files, axioms propext, Classical.choice, Quot.sound for everything except `existsUnique_section_insert` (sorryAx through the D3 stubs). Every import needed (removed one at a time).

DEFERRED (edits to existing files):
* `perfectWittLatticeFunctor` maps the standard lattice to the standard lattice: proved inside `exists_isVCover_and_demazureResolutionEnd_eq` (Local.lean) and again here (`hstd`); name it in WG/Perfect.lean or TypeUnion.lean.
* `apply_eq_of_demazureResolutionEnd_eq` (private in Gluing.lean) could move to Resolution/NaturalFunction.lean as the public form for points of the resolution.
* `exists_natural_dual` could move next to `IsCartesian.exists_linearMap_restrict_comp` (HomGluing.lean) for any target module.
