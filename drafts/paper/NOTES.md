# NOTES (paper planning unit)
Task: PLAN.md for rest of BS17 (main thm 8.3) + coverage table. No tree files.
- Read paper §§5-12, roadmap Layers 2-4, GS 0.16-0.27, coho/PLAN.md. 
- Next: inventory of library (branch + refs/upstream/main).
- Inventory done (see below). KEY DECISIONS so far:
  * det line: elementary route via complete flags + swap correspondences + pointwise Zassenhaus iso + v-descent of sections
    (closed cover {L1=L1', closure of L1!=L1'} makes length-2 swap iso global). Avoids §5 and Thm 6.8/6.9/6.11.
  * Gr_{<=lambda} v-sheaf needs affine W-bundle descent (GS 0.22): deformation from length one + Amitsur H^1 (route C T1).
  * positivity: perfect-world Keel step: H^1(X_perf, ample)=0 (Serre + Frobenius colimit) => sections lift from D_perf.
    Open issue: needs L^j (x) A ample for all j (nef+ample). Checking Keel's paper.
- POSITIVITY DECISION (keel read: Keel uses Artin contraction; avoid): Keel-lite with explicit sections:
  P1' Fujita for SEMIAMPLE (bigraded Serre on P^M x P^M'), chain trick H^1(A^{k+1}L^{c-N}) ->> H^1(A^k L^c) using L|_D semiample,
  Frobenius thickening, Keel step (L^N=A(D), L|_D semiample => L semiample; no nef needed), induction over closed Y in Gr~
  with Ext(Y) (sections from boundary extend). Boundary sections via compatible extension + Serre on each Gr_{<=mu}.
  Identification Gr ~= image in P^M by separation of points (no Stein, no curves, no nef, no Lemma 8.10/8.11).
  Work over F_pbar (generic sigma), descend semiample to F_p (library isSemiample_pullback_iff_of_isPullback).
- Positivity refined: no nef/curves/Stein/Kleiman/Fujita-for-nef needed. P3 Fujita only for SEMIAMPLE (bigraded Serre).
  Keel step: L^N=A(D), L|_{D_red} semiample => L semiample (Frobenius thickening + chain vanishing).
  KL theorem: Ext(Y) induction over reduced closed Y of a projective X with V subset H^0(L^N A^-1), B=zero locus, R boundary ring.
- W2 deformation argument checked (V^{m-1}-kernel square zero for m>=2, Frobenius twist harmless, T1 degree 1).
- Library facts: ProjectiveLattice (branch+upstream, baseChange), WittVector/BaseChange, Perfect/Tor, Perfect/Projective/Dimension,
  Grassmannian (module, Plucker, Projective; Relative w/o universal property), RelativelyAmple.eventually_isAmple_mul_pullback_pow,
  IsAmple.mul_mk_of_isGloballyGenerated, Semiample (descends along ff base change), Cohomology/Proper finiteness,
  VSurjective.of_universallyClosed, no Keel/Fujita/Kleiman/Snapper, no subcanonicity of v-topology on Perf, no Witt Gr.
- Writing PLAN.md now.
- DONE: PLAN.md written (25 units S0,A1,A2,A4,A5,G1-G3,V1,W1-W4,D1-D5,P1-P7; coverage table §§2-12; ∞ section).
  Nothing in the tree. Remaining: StructuredOutput only.

## 24 Dec, revision round after referee (PLAN.md being rewritten)
All 13 referee points checked and accepted (sign in B.1 real; upstream rel. Grassmannian exists; branch has Det/ShortExact, PicardGroupoid).
NEW DESIGN (replaces schemes Fl(Q), Dem(Q), Z_j, W-modules on nonaffine schemes, V1, A5 topology, G2):
- v-cover R -> prod V_i, V_i = all valuation subrings of residue fields k(p) containing image of R (perfect). W(prod)=prod W (WittVector/Pi).
  Over V: flags/filtrations of Q_K saturate (Q -> Q_K injective, image f.g. torsion free => free). So flags exist over prod V_i.
- iota_F : D(F) -> Lambda^d gr_p Q (exterior algebra of the graded space gives the Koszul sign automatically), by recursion on bottom line.
- canonical iso D(F)=D(F') = pointwise iota'^-1 iota; exists over prod V_i by induction on d (split index set into l=l', l!=l'), over any R by v-descent (reduced).
- det(Q) over ring R by descent + universal property. Natural systems of modules on functors PerfRing => Type.
- connectedness of Dem fibres replaced by: natural functions on Dem_lam(Q) are constant (pencils {H+<u+tv>} stay in the incidence locus; H^0(P^1perf)=k by k[t]∩k[1/t]=k).
- type <= mu locus closed: image of Spec prod_{x in T} k(x) + specialization by valuation rings (Mathlib isClosed_range_of_stableUnderSpecialization).
- identification: Gr -> P^M via descended sections; no subcanonicity needed.
- W descent directly over W(R): E = E' ∩ W(R)^n, H^1 by p-adic successive approx from length one.
- Fujita for semiample: pulled-back Koszul complex + Serre on finitely many sheaves, induct on c (no P^MxP^M').
- finite base field OK: homogeneous prime avoidance (N -> Nj, A -> A^j). Work over F_p.
- rel. Grassmannian avoided: G(r,E) closed in X x G(r, k^M) after twisting by A^k; ampleness from absolute Pluecker.
- Brute force checks passed: paper/chk/zass.py (iota_F with exterior algebra sign, all swaps, 6 types, p=3), paper/chk/pencil.py. Names: paper/chk/Chk.lean.
- Unit ids now: R0 R1 L0 A1-A7 W1 D1-D4 N1 G1-G4 P1-P8 (28 units, ~13150 lines raw, 16-20k with overhead). Writing PLAN.md (part 1 then part 2 appended).
- DONE: PLAN.md rewritten (old: PLAN.old.md). Remaining: final read-through, StructuredOutput.

## 24 Dec, REVISION 3 round (after main merged; task: PLAN.md rev 3 + Stmts83.lean typechecked + coverage)
- PLAN.rev2.md = backup of revision 2. All inputs read (PLAN, ADDENDUM, REFEREE1/2). Next: read branch definitions, write Stmts83.lean.
- Read: Witt/{FunctorOfLattices,SchubertBound,Demazure,Descent,Perfect}, Filtration/{Demazure/*,DeterminantLine}, Grassmannian/Relative/*, Semiample/*, LineBundle/Perfection/*. sig.py prints statements of a file.
  Conventions agree: detSubquotientEquiv(u⊗v)=u∧lift v with u = bottom (sub), detLineSuccEquiv puts bottom last in ⊗ without sign => iota_F as in PLAN B works.
- DESIGN REV 3 (big simplification): (1) represent Gr_M for a finite down-closed set M of types (finite union of Schubert varieties), induct on |M|:
  M=M0∪{λ}, U = X̃_λ ⊔ X_{M0}; ample L on X_{M0} replaces P5/P6 boundary work (no I_Z, no closedness of Z); B⊂X̃ zero locus of Pluecker sections.
  sections of det^m on Gr_M = pairs (s̃ on X̃, t on X_{M0}) agreeing on B^perf. Base case M=∅ (empty scheme).
  (2) X̃ needs NO reducedness (P4 is for any proper scheme; surjectivity via U ×_{P^M} Spec R). (3) resolution = chains of lattices (strict functor, base change = equality).
- MORE DESIGN: lattice-chain language for resolution/E.2 (c:ℕ→Gr(A), c 0=std, step i rank #{j|i<μ j}); D-units in module language with I.Filtration + HasFiniteProjectiveGradedPieces (nonconstant rank ok), N 0=⊤,N h=⊥;
  kappa_F : F.detLine h ≃ projectiveDeterminant(gr_I M) for I maximal, any filtration; carry line bundles on X^perf (no twist bookkeeping): model=(X projective/F_p, e: F≅perfectPoints X), bundles on X.perfection.
  systems = PresheafOfModules on F.Elements (try) ; W2 (others) gives module descent -> W3 lattices along v-covers.
- Lean: paper/t/A.lean compiles: PointModule F := PresheafOfModules over F.Elementsᵒᵖᵒᵖ works, with tensorPow, sections, pullback=pushforward (use NatTrans.mapElements, Functor.Elements.π). E.bigPresheaf is a PresheafOfModules on Over S => pointModule by pushforward.
- NEW UNIT IDS (rev 3): R0 R1 L0 L1 A3 A4 A5 D1 D2 D3 W3 E1 N1 G1 G2 G3 G4 P5 P6 P7 P8
- FINAL SHAPE decided (all proofs re-derived): 
  L0 wittTypeSubfunctor M={Λ|∀K φ ∃μ∈M HasQuotientTypeLE}; L1 chains c:ℕ→Gr(A), demazureResolution μ, ψ=c(sup μ), chain≃DemazureFiltration of RelQuotient, modifications≃Grassmannian of Λ/p.
  A3 saturation over ∏V_i (DemazureFiltration μ); P5a: for Λ∈Gr_M(A), M finite: ∃ finite family A→B_μ (μ∈M) jointly v-cover with chain of type μ on each. 
  A4 explicit incidence inequality ∑min k(μ-1)+∑(ν-k)+#{0<ν} ≤ ∑μ+#{k<ν}+len((P⊓N_k)/mM). 
  D1 kappa_F (I maximal), D2 ∃! canonical iso of detLines of DemazureFiltrations, D3 wittDetLine : PointModule on lattices ≤ std.
  E1 natural functions on chains Λ₀→Λ: s(c)=s(c') all S; no Dem(Q)/Dem(Q_R) comparison needed (strict base change of lattices).
  N1 bundles on Y=X.perfection ↔ PointModules on perfectPoints Y; sections; Yoneda. Model: X projective/F_p, e : F ≅ perfectPoints (X.perfection).
  G4 functor-level Plücker sections v_i, nonzero at exact-type point, some v_i=0 at nonexact points. P6 = augmented base locus/extension on perfections.
  P7a pairs/separation, P7b finite family (noetherian), P8a map to P^M + image, P8b surjectivity by W3, P8c induction on |M| (base ∅).
  Writing Stmts83.lean now (paper/t/A.lean was test).
- Stmts83.lean: R0,R1,L0,L1 typecheck (paper/run.sh compiles; note: LE/mem not found on (perfectWittLatticeFunctor p n).obj A → abbrev WittLattice n A). Next: A3 A4 A5 D1 D2 D3 W3 E1, then N1 G P.
- Stmts83.lean now has R0 R1 L0 L1 A3 A4 A5 D1 D2 D3 W3 E1, all typecheck (backup t/part2.lean older). chk/incidence.py verifies A4 inequality (683 cases ok). Next: N1 G1 G2 G3 G4 P6 P7a P7b P8, final theorem.
  Caveat for provers: coercion of F.detLine ≃ G.detLine over RelQuotient times out in CoeFun synthesis -> work with generic module Q, use .toLinearMap.
- Stmts83.lean: N1 G1 G2 G3 G4 P5 added, typecheck. Next: P6 (perfection versions), P7a, P7b, P8, final theorem + name checks; then PLAN.md rev 3 + coverage.
- Stmts83.lean COMPLETE and typechecks (all units + final theorem exists_isProjectiveOver_perfection_iso_schubert). Now: formally check assembly (P8c from P8b by induction; final from P8c); names file; then PLAN.md.
- Assembly VERIFIED in Lean: hasAmpleModel_of_finite (induction, from hasAmpleModel_empty + HasAmpleModel.insert) and the final theorem are proved from the unit statements in Stmts83.lean.
- Added unit R2 (descent of vector bundles along v-locally surjective maps of functors, from branch v-stack + N1); D3 = R2 + D2. So route does not depend on W2 (W3 may use W2 or F.1).
- paper/Names83.lean: #check of all library names cited in the plan (all must resolve). Next: coverage inventory for §§2-12 (qt/PLAN.md, git state), then write PLAN.md rev 3.
- Read qt/PLAN.md (table of costs for §§5,11,12 in its section 6: use those numbers), roadmap ownership table. X3 files installed (3.10-3.15 done). Next: write PLAN.md rev 3 (sections: summary, inventory, decisions, math, units, parallelism, coverage).
- FINAL unit list (26, 10 050 raw lines): R0 300,R1 200,L0 250,L1 350,L2 350,A3 450,A4 250,A5 250,D1 550,D2 550,R2 350,D3 500,W3 250,E1 600,N1a 400,N1b 400,G1 250,G2 550,G3 450,G4 250,P5 400,P6 300,P7a 500,P7b 350,P8a 400,P8b 600.
  Calibration: P2-P4 planned 1350 → committed 1847 (x1.4); P1 300 → 1341. Branch: 176 files, +32.6k lines, 109 commits.
- Doing: reorder Stmts (L2 block moved before A3), then write PLAN.md.
- DONE: PLAN.md revision 3 written (26 units, 10 050 raw lines; other rows 49 100 lines, 101 units), Stmts83.lean and Names83.lean compile, chk/tot.py checks the sums. Remaining: StructuredOutput only.

## 24 Dec, REVISION 4 round (referee report 3: D1 general filtrations, base change/bottom step/adapted bases, N1 pullback+tensor power data, L2 restrict, D3 base change, E1 split)
- All points accepted. Backups PLAN.rev3.md, t/Stmts83.rev3.lean. Drafts of new statements in paper/t4/*.lean, then integrate in Stmts83.lean, then PLAN.md, chk/tot.py.
- EXTRA defect found: D2 fixed ideal span{p}, but baseChange has ideal I.map -> IsCanonicalDetLineEquiv must take general I with hI : I = span {p}.
- Split units: E1a/E1b, P7a (sections E,V) / P7b (separation) / P7c (uniform degree, old P7b), P8a / P8b (step) / P8c (induction+final).
- D1/D2/A3 (general filtrations, uniqueness) integrated in Stmts83.lean, compile. Next: R0 powElement, L2, N1a/b data, D3 restrict, P6, P7 split (via python edits).
- N1a/N1b data statements integrated, compile. Next L1 base change of filtrations, D3 wittDetLineMap_restrict, P6 ne_zero, P7a (E,V), P7b/c, then PLAN.md
- Stmts83.lean revision 4 COMPLETE and compiles (backup t4/Stmts83.rev4.lean). Now: Lean check that D1 gives the refinement step of D2 (t4/CheckD2.lean), P7b from P7a (t4/CheckP7.lean); then PLAN.md.
- t4/CheckD2.lean: PROVED in Lean: D1 (general) => exists_isCanonicalDetLineEquiv_of_refines (the 'Different' step). Next t4/CheckP7.lean: P7b from P7a + N1b (found missing: PointModule.pullbackSection, mem_or_hasExactType: added).
- generation (exists_section_ne_zero) PROVED inside Stmts83.lean from unit statements; trying separation (t4/CheckSep.lean)
- P7b (generation+separation) fully PROVED in Stmts83.lean from the other unit statements. Next: rewrite PLAN.md rev 4 + tot.py + Names83.
- PLAN.md rev 4 written by t4/edit.py (from PLAN.rev3.md). Left: proofread, tot.py, StructuredOutput.
- DONE rev 4: PLAN.md, Stmts83.lean, Names83.lean, t4/CheckD2.lean compile. Remaining: StructuredOutput only.
