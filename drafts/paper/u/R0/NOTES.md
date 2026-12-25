# R0 notes: COMPLETE (24 Dec)
All files in the tree, built, axioms checked (ax.lean), runLinter clean, interface tested in T.lean. Changes are in paper/CHANGES.md.
Files: Algebra/Category/Ring/PerfAlg.lean; RingTheory/Perfect/PointModule/{Basic,Pow,VCover}.lean; CategoryTheory/Monoidal/TensorPow/Mul.lean;
RingTheory/Flat/Reduced/PrimeDetection.lean; RingTheory/RingHom/VCover/FiniteFamily.lean.

## DEFERRED (edits of existing files)
* Move `tensorPowMulIso_zero/_succ/_succ_hom` from TensorPow/Mul.lean into TensorPow/Basic.lean (then drop Mul.lean and its `import all`).
* `ModuleCat.isIso_extendRestrictScalarsAdj_homEquiv_symm_of_isBaseChange` (ModuleCat/ChangeOfRings.lean) could be an iff; then
  `PointModule.isIso_homEquiv_symm_restrict_iff` follows from it.
* `CommRingCat.isPerfectFpAlgebra` (StrictPRing.lean) duplicates `TauCeti.isPerfectFpAlgebra` (Ring/Perfect.lean).

## Practical
* `simp`/`rw` with elements of `M.value y` coming from `restrict` often fail on types (restrictScalars): use `(lemma ..).trans`, `exact`, `congrArg`.
* In `@[simp]`/rw lemmas on pullbacks the element is typed in `((pullback η).obj M).value x`.

## Review round 1 (all four findings fixed; drafts in u/R0/fix)
* Deleted `Module.Flat.one_tmul_eq_zero_iff_mem_ker_smul_top` (use `Module.Flat.mem_smul_top_of_one_tmul_mem`) and `PointModule.tmul_ne_zero`
  (use `TauCeti.tmul_ne_zero`); three `@[simp]` tags in Pow.lean; FiniteFamily.lean now goes through `TensorProduct.piRight`.
