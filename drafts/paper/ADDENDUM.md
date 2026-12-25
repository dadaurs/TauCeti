# Referee report on paper/PLAN.md: addendum for the new main (f55e3bd6b47)

**Verdict: still ok=false.** The earlier report (StructuredOutput) stands except where corrected here. The mathematical route to 8.3 is sound, but the plan's inventory is now badly out of date.
- **Units:** A1 and A7 disappear. A2, L0, A4, W1, D4, G1, G2 and G4 shrink.
- **Size:** the route goes from 13,150 to about 10,250 raw lines, in 26 units. These are my estimates.

**How I checked.** I read the main files with `git show`. They are not built here, because main uses Lean 4.38.0-rc2 and another Mathlib. So names and statements from main are read, not elaborated. I elaborated only the flag claim below, against the branch. I changed nothing in the tree.

## Definitions the plan should adopt
- **Test category:** `(TauCeti.isPerfectFpAlgebra p).FullSubcategory` (Algebra/Category/Ring/Perfect.lean), not a new `PerfRing`.
- **Lattices:** `ProjectiveLattice (W A) (W A)[1/p] (Fin n → (W A)[1/p])`, base change `awayNatCastBaseChange`, functor `TauCeti.AffineGrassmannian.perfectWittLatticeFunctor p n`. They live in `W[1/p]ⁿ`, not in `W(R)ⁿ`.
- **Quotient W(R)ⁿ/E:** `ProjectiveLattice.RelQuotient (standard ..) Λ`, with `relQuotientAwayNatCastBaseChangeEquiv`.
- **Gr_{≤λ}:** `schubertWittLatticeSubfunctor p n μ`. It is defined on reduced rings, so grLE is its restriction to perfect rings.
- **Order:** "equal totals and `∑ min k μ ≤ ∑ min k ν`", as in `HasQuotientTypeLE`. μ need not be antitone. The induction on λ should still run over antitone representatives.
- **Filtrations:** `(Ideal.span {p}).DemazureFiltration μ Q`. A complete flag of length d is the case `μ = fun _ : Unit ↦ d`. I checked in Lean that its column lengths are 1 below d and 0 after, and that one exists on every module of length d over a DVR. So A3 and D1–D3 need no second filtration notion.
- **Order of tensor factors:** main's `Ideal.Filtration.detLine` lists the quotient first and swaps factors without a sign. The plan lists the bottom line first. The two differ by the unsigned reversal, so section B carries over. Define iota_F with `detLineSuccEquiv`, which splits off the bottom piece, and use `detLineRefine` for c_F.

## Unit by unit
"Needs merge" means that the unit should be stated with definitions that exist only in main.

| unit | in main | what remains | lines | needs merge |
|---|---|---|---|---|
| R0 | the category only | systems; ring-level v-descent (branch only) | 600 → 500 | category yes, descent part no |
| R1 | no | all | 250 | no |
| A1 | **yes** | drop; type under field extension and the kernel's type go to A4 | 450 → 0 | – |
| A2 | **mostly** | kernel of Q → G for one projective step; A.2 for general Q, if used | 600 → 150 | yes |
| L0 | **yes** | restriction to perfect rings, glue lemmas | 400 → 100 | yes |
| A3 | no | V.2–V.3, for `DemazureFiltration` | 500 → 450 | yes for A.2 on lattices; the rest no |
| A4 | first half (also on the branch) | bounds a_m, nonemptiness, field extension | 450 → 300 | no |
| A5 | no | all | 250 | no |
| A6 | functor and first step | E.2–E.3; comparison of Dem(Q) over R-algebras with Dem(Q_R) | 500 → 450 | yes |
| A7 | **yes** | drop; the closed subset of X_µ (about 60 lines) goes to P6 | 200 → 0 | – |
| W1 | fpqc case only | v-covers | 550 → 400 | yes |
| D1 | carriers only | B.0–B.2 | 450 | yes |
| D2 | no | D.1 | 550 → 500 | yes |
| D3 | no | D.2 | 450 | yes |
| D4 | **about half** | comparison with det(Q); line system on grLE | 450 → 250 | yes |
| N1 | no | all | 700 | only through R0 |
| G1 | **about half** | O(1) pulls back to det of the universal quotient; relative ampleness | 350 → 250 | yes |
| G2 | **about half** | systems to bundles, ampleness, perfect points | 700 → 400 | yes |
| G3 | pointwise only | tower, model, ample class | 500 → 450 | yes |
| G4 | exact-type part | minors as sections | 350 → 300 | yes |
| P1 | no | all | 300 | only through N1 |
| P2, P3 | no | all | 300, 600 | no |
| P4 | avoidance exists (also on the branch) | Keel-lite | 650 → 450 | no |
| P5 | no | all | 350 → 300 | yes |
| P6 | closedness | the rest, plus the item from A7 | 550 → 600 | yes |
| P7 | no | all | 550 | yes |
| P8 | A.3 and closedness | the rest | 600 → 550 | yes |

### Names for the units that change
- **A1:**
  - `IsDiscreteValuationRing.elementaryDivisors`, `nonempty_linearEquiv_iff_elementaryDivisors_eq`, `length_eq_sum_elementaryDivisors` (main).
  - `ProjectiveLattice.HasQuotientTypeLE`, `hasQuotientTypeLE_iff_dominates` (RingTheory/AffineGrassmannian/Lattice/QuotientType.lean).
- **A2:**
  - Witt torsion modules are the `p`-power torsion modules with `Module.IsFPD 1`: `Module.isFPD_one_and_isTorsion'_iff_exists_isogeny` (BS 7.7).
  - Base change: `TauCeti.WittVector.isFPD_one_and_isTorsion'_baseChange`.
  - Steps of a filtration: `DemazureFiltration.isFPD_N`, `lTensor_subtype_N_injective`.
  - A.2 for lattices: `compLeft_mem_awayNatCastBaseChange_iff_mem`.
  - A.3 for lattices: `le_iff_forall_perfectField`.
- **L0:** `mem_schubertWittLatticeSubfunctor_iff_forall_perfectField`, `schubertWittLatticeSubfunctor_mono`, `schubertWittLatticeSubfunctor_obj_subset_bounded`, `mem_schubertWittLatticeSubfunctor_iff_nonempty_demazureFiltration`.
- **A4:** `DemazureFiltration.nonempty_iff_sum_min_le`, `N_eq_maximalIdeal_pow_smul_top`, `equivSigma`, `fiberEquiv`.
- **A6:** `wittDemazureFunctor`, `wittDemazureToGrassmannian`, `wittDemazureFiberIso`. The fibre isomorphism is for a point over the base ring only, hence the comparison listed in the table.
- **A7:** `exists_ideal_map_mem_schubertWittLatticeSubfunctor_iff` (lattices); `wittTypeLeIdeal_le_ker_iff` and `mem_zeroLocus_wittTypeLeIdeal_iff_dominates` (modules, among points of the right total length).
- **W1:**
  - `isSheaf_perfectWittLatticeFunctor` and `existsUnique_perfectWittLatticeFunctor_map_eq` need a **faithfully flat** map. P.8 uses a proper surjection, so they do not replace W1.
  - Uniqueness is free: `perfectWittLatticeFunctor_map_injective` with `RingHom.IsVCover.injective` (branch).
  - Reuse `WittVector.bijective_quotSMulTop_map_productMap` for the reduction modulo p. Conclude with `∃! Λ₀`, as in main.
- **D1:** `gr_p Q` should be `Ideal.Filtration.AssociatedGraded` of the p-adic filtration (also on the branch), or the unit must say why not. The quotient flag F/ℓ is not in main.
- **D4:** `Ideal.DemazureFiltration.detLine`, `detLineBaseChangeEquiv`, `detLineMapEquiv`, `Ideal.Filtration.detLineRefine`, `detLineRefine_baseChange`. The coefficients are `W(R) ⧸ p`, so transport to R by `WittVector.quotientPEquiv`. The comparison with different graded pieces is given only where p kills the module; that gap is exactly D1–D3.
- **G1:** `grassmannianPlucker`, `isClosedImmersion_grassmannianPlucker`, `grassmannianPlucker_eq_grassmannianClassifyingHom`, `grassmannianOneIso`. No ampleness statement exists in main's Grassmannian directory. Restate G1 relatively: det of the universal quotient is relatively ample for G(k,E) → X.
- **G2:** plan 1.4 ("relative Grassmannian not needed") should be reversed.
  - Representability natural in T is now proved: `comp_grassmannianClassifyingHom`, `grassmannianUniversalQuotientPullbackIso` (Relative/Functor.lean).
  - Take X' = G(r, 𝓥) directly, proper by `isProper_grassmannianToBase` (branch), with ampleness from `eventually_isAmple_mul_pullback_pow`.
  - **New obligation:** the old construction made X' reduced, and P.4 needs that. Use `smooth_grassmannianToBase` (main), or pass to the reduced subscheme.
- **G3:** points of the resolution are pairs of Λ and a Demazure filtration of `RelQuotient`. Well-definedness of psi is `mem_schubertWittLatticeSubfunctor_of_demazureFiltration`. No representing scheme exists in main.
- **G4:** `TauCeti.WittVector.exists_forall_N_eq_pow_smul_top_iff_forall_nonempty_linearEquiv`, `nonempty_unique_demazureFiltration_baseChange`.

## Coverage table changes
- **Done in main:** 7.3 (constant type), 7.7, 7.9 for lattices, and the functor of 8.1.
- **Partly done:** 7.10 as a functor on perfect algebras, without representability; the 4.1(ii) statement for W on lattices, fpqc only; the line of 8.8 per filtration, not descended.
- **Untouched:** 7.11, 7.13–7.14, 8.2–8.6, 8.8 on Gr, 8.9. The other corrections in my earlier report (section 6, rows 4.6, 3.18, 6.14, 10.4) still apply.

## Merge
- **Why:** every "yes" above needs one tree with both sides. The v-stack results are only on the branch: main has no `VStack` files and no `PerfectQCQSScheme`.
- **Textual conflicts:** a dry run (`git merge-tree`, no ref or working file changed) reports two add/add conflicts, CategoryTheory/Sites/Descent/ObjectProperty.lean and Topology/QuasiSeparated.lean. Seven other files changed on both sides and merge automatically.
- **Further work:** the toolchain moves from 4.37.0 to 4.38.0-rc2, with a new Mathlib pin. At least `RingTheory.Perfect.IsPRadical` moved (to `IsPRadical/Basic`), and `IdealSheaf.TensorSequence` was renamed or removed. I did not test compilation of the branch against main.
- **Decision:** the unit instructions say never to merge main, so this is for you or the user.

**Can start without the merge:** R1, A4, A5, P2, P3, P4, and the ring-level descent part of R0. This replaces the start list in my earlier report. **Wait for the merge:** A2, L0, W1, all D units, G1 and G2; written now, they would duplicate main.

## Before the plan is accepted
1. Rewrite section 0, plan 1.1 and plan 1.4, and the specs of the changed units, with the definitions above.
2. Delete A1 and A7 and update the dependencies: L0, A4 and A6 lose A1; P5 loses A7.
3. Add the reducedness step to G2.
4. Decide on the merge first, because most units depend on it.

Check files: /tmp/claude-0/s/646376591868/scratchpad/paper-ref/r2/ (F.lean is the flag check; it compiles without errors).
