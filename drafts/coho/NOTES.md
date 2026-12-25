# NOTES (coho)
Key finding (24 Dec): SHORT ROUTE. Theorem♭: A->B v-cover of ARBITRARY F_p-algebras, z Amitsur cocycle => z^(p^e) coboundary.
Proof: induct on degree; fixed z, predicate D(R): exists e, 1⊗z^(p^e) in range d of R⊗_A K. Facts: D(V) for valuation rings (V->W ff, section),
nil-invariance by Frobenius, finitary, chart step: 0->N->C->C[x]/(gx-f) x C[y]/(fy-g)->C[x,y]/(xy-1,..)->0 exact, N nil, any C.
Valuative principle (Zorn on ideals, then subalgebras of Frac): these => D(A). No blowups/noetherian/sites/Tor needed.
PLAN.md to be written with this as route C. Still: survey names, typecheck statements.
- VP.lean: `TauCeti.ValuativePred.holds` (valuative induction) FULLY PROVED, no sorry (scratch, compile with leanslot lake env lean).
- Next: Core.lean = chart sequence + abstract theorem (complex of algebras exact at valuation rings => exact up to Frobenius).
- Sites: use Cech/Detection.lean `cohomologyPresheaf_eq_zero_of_cechExactAt` + AcyclicResolution `cohomologyPresheaf_equalizerSieve_zero_mem`.
- Chart.lean: chart sequence, tensored exactness, nil kernel FULLY PROVED (no sorry).
- Core.lean (in progress): imports VP Chart via LEAN_PATH=scratch/coho (oleans built with lean -o).
- Core.lean: `TauCeti.AlgComplex.exists_pow_mem_range` FULLY PROVED (axioms standard): complex of algebras over A with p=0, d in AddSubgroup.closure of AlgHoms,
  K 0 subsingleton, exact over every valuation ring => cocycle z has z^(p^e) coboundary. Compile with coho/run.sh Core.
- Next App.lean: apply to Amitsur complex of a v-cover (TauCeti imports), then sites part, then write PLAN.md.
- App.lean: Amitsur complex of a v-cover: exists_differential_eq_pow etc. FULLY PROVED for arbitrary F_p-algebras (tensorPowerDifferential form). Next: perfect corollary with flat coefficients (Perf.lean), sites statements (Site.lean), PLAN.md.
- Perf.lean: roadmap 2.3 m=1 FULLY PROVED for A,B perfect, M flat: injective_augmentation_of_isVCover, exact_augmentation_of_isVCover, exact_differential_of_isVCover, exactAt_amitsur_succ_of_isVCover (axioms standard).
- Remaining: site part (Cartan on site -> H^i_v(Spec A,M)=0), 1.1 as corollary; write PLAN.md.
- Site.lean: Cartan criterion on a site (subsingleton_H'_succ_of_forall_cech_exactAt) FULLY PROVED.
- Checking universe set-up for v-cohomology on ULiftHom of C_p (Univ.lean).
- Univ.lean: ULiftHom.{u+1} C_p with induced v-topology: all instances found; statement of v-vanishing typechecks.
- Coefficients: F_N := (Over.post (perfection p)).op ⋙ N.bigPresheaf.presheaf ⋙ ulift on Over X. Stmts.lean = typecheck of remaining unit statements. Names.lean = #check of cited names.
- Site.lean hypothesis corrected: singleton cover T need not lie in the sieve S, only pieces V i -> T on which sheaves split as products (DisjointSections). Proved.
- Names.lean: all cited names check (bigPresheafFunctor is AlgebraicGeometry.Scheme.bigPresheafFunctor). Stmts.lean typechecks.
- NOW: write PLAN.md.
- PLAN.md WRITTEN (complete). All scratch files recompiled 24 Dec; T1 proved, Cartan proved; S2-S5 are statements only.
- REVISION (24 Dec, referee report): plan = drop S4 from critical path; T3 by site-free Čech argument (CoreNU.lean = Theorem V for multiplicative maps + exactness up to Frobenius) then triangle in D(Y_perf modules); T2 on Perf (PerfectQCQSScheme) directly.
- CoreNU.lean PROVED (Theorem V for multiplicative A-linear differentials, hypothesis "exact up to Frobenius at valuation rings").
- Next: Cone.lean: abstract closed-pair lemma for cones of AlgComplex (P,S,E,T) + p-radical transfer; then rewrite PLAN.md §§3,4,7.
- Cone.lean PROVED: cone, frobExact_cone (closed gluing), exact_of_isPRadical. App/Perf not yet adapted to CoreNU.
- AppNU.lean PROVED (App adapted to CoreNU). So CoreNU/AppNU replace Core/App in unit C3/C4.
- T3 design: abelian sheaves on Y_perf; triangle P -> Rf_*f^*P + i_*i^*P -> Rf_*(e_*e^*f^*P) via criterion lemma (unique delta since Hom(A[1],D^{>=0})=0); local input = Čech cone. RΓ(Y,-) then gives §1.1. Use naturality in the module of homologyCechComplexIsoCohomology (no pullback Čech naturality needed).
- T2 design: do it on PerfectQCQSScheme; C_p version by dense subsite.
- S2 on Perf: SheafPerf.lean in progress (isSheaf of bundle presheaf from isStack_ι_comp_vectPseudofunctor)
- Tri.lean PROVED: existsUnique_distinguished (criterion lemma), mor₃_comp_of_subsingleton (naturality of delta).
- SheafPerf.lean PROVED: isSheaf_sectionsPresheaf on PerfectQCQSScheme slices (S2 core), presheafHomCompIso. StmtsT3.lean typechecks (excision triangle in D(Ab sheaves on Y_perf)).
- UnivPerf.lean: site Big p over PerfectQCQSScheme, isSheaf_bundlePresheaf PROVED (S2 done), bundleSheaf; S1 applies on slices (instances ok); T2 statements typecheck, only hcov verification left (S3). Next: Prod.lean (PreservesFiniteProducts for Over.post ι), then sketch S4 universe lemma, then REWRITE PLAN.md.
- Prod.lean PROVED (toSchemes preserves finite products). Left: write PLAN.md; optionally S4 universe lemma sketch.
- StmtsExtra.lean typechecks (E1-E5, optional Z units). Now writing PLAN.md.
- PerfNU ok; bijective_cohomologyMap typechecks. WRITING PLAN.md via make_plan.py (backup PLAN.old.md).
- PLAN.md REVISED (rev 2, 24 Dec; old one in PLAN.old.md). T3 statement fixed: e', q' pinned to the perfections of e, q. Proved: C1-C5, S1, S2, E3, E5. Not proved: S3, S4, E1, E2, E4, E6, optional Z1-Z3. No file of the repo was edited.

# PLAN3 (24 Dec, planning unit: S4 and E1-E6 corrected). Continue from here.
- Decisions: (a) AlgComplex.cech for a presheaf of rings F on X.Opens (P=O_X, Q=e_*O_E, S=s_*O_SpecV, T=(t>>e)_*O_W, W=SpecV x_Y Z), augmentation ring A0 free. general Y, affine V0.
  (b) kernel sheaf K_X=ker(f'^*P -> e'_*e'^*f'^*P): input (I) = K_Y ~ f'_*K_X and R^q f'_*K_X=0. (c) P -> O by zigzag P -> j_*j^*P ~ j_*j^*O^r <- O^r.
  (d) first target = long exact sequence of Scheme.Modules.Cohomology via cohomologyMap_cohomologyPullback_cohomologyδ and lerayEdge; (e) then D(Ab) for every open V by RGcomp.
- Files to write: PLAN3.md, Stmts3.lean (imports Cone Tri UnivPerf).
- (cont., planning agent 2) SIMPLIFIED DESIGN, supersedes (a): Q := L/IL termwise (quotient of the Cech AlgComplex L by I=ker(A->Γ(Z))), no geometric Q,S/IS,T.
  Algebraic theorem: L.K0=0, for every val ring V with IV≠0 a quotient a: V⊗L ->> S (S complex over V with V-LINEAR contraction), ker a ∩ I(V⊗L) nil
  => x∈I L^{n+1}, dx=0 => x^{p^e}=du, u∈I L^n. Proof: Theorem V for cone(L->L/IL); over V: wlog x∈I(V⊗L), w=h(a x)∈IS, lift u∈I(V⊗L), x-du nil. frobExact_cone not needed.
  cechAlg with K 1 = A IS then right. Perfected step elementwise with radical ideals J n ⊂ L'.K n (no cone', no Q').
  nil kernel/ section: use maps Spec κ -> X and uniqueness of lifts off the centre, no points of X×_Y Spec V.
  D(Ab(Y')): only ONE derived functor Rf'_* : P[0] -> Rf_*M ⊕ i_*N[0] -> Rf_*(e_*e^*M); u v=0 trivial. D(Ab): ρ_g : RΓ(S,g_*G) -> RΓ(T,G),
  characterized by unit_S(g_*K) ≫ ρ_g = unit_T(K); functoriality checked on K-injectives. This is the only coherence lemma.
  Reduction P->O: zigzag P -> j_*j^*P ≅ j_*j^*O^r <- O^r, isos over V.
- (cont.) FINAL UNIT LIST: E1 abstract homology (Tri.lean + existsUnique_distinguished for F:C->D, 0->K->M->N->0, IsPullback φ r (F g) s, R^{q+1}F K=0;
  + edge ρ). E2 algebra kernel theorem (Alg3.lean, to be proved in scratch). E3 geometry of blowup squares (lifts off centre, valuative section, Spec κ).
  E4 explicit Cech cochains + cechAlg + contraction + Cech for cohomologyOn of an open W. E5 affine base, perfected. E6 (I): square P->f_*f^*P, i_*i^*P->f_*e_*e^*f^*P
  cartesian + R^{q+1}f_* ker(M->e_*e^*M)=0 (isZero_higherDirectImage_succ_of_isBasis). E7 LES of Cohomology (first target). E8 D(Ab), opens, naturality.
  Stmts3.lean = statements; Alg3.lean = proof of E2.
- Alg3.lean PROVED (axioms standard): cone, shift, lTensor, quotCone, exists_mem_d_eq_pow (Theorem V for the ideal I·L), exists_mem_d_eq (perfected, radical ideals J n). This is unit E2.
- NEXT: Stmts3.lean (statements of E1, E3-E8), Tri3.lean (proof of abstract triangle), then PLAN3.md.
- CechAlg3.lean PROVED: cechAlg (K = PUnit, A, CC r U hU m), D, D_D, contraction cechAlg_contraction, sum_sum_succAbove_eq_zero. (algebra half of unit E4)
- Stmts3.lean drafted (needs cechAlg part replaced by import CechAlg3).
- Stmts3.lean TYPECHECKS (all statements E1, E3-E8, incl. final D(Ab) theorem exists_distinguished_RΓ, all definitions without sorry). Next: Cech3.lean (try to prove exactAt iff + cohomology of open W), Tri3.lean, then PLAN3.md, then return.
- Cech3.lean PROVED: exactAt_cechComplexFunctor_iff, subsingleton_H'_of_exact (cohomology of an open W, via J.over W). So unit E4 is proved except cechD_eq_D.
- Tri3.lean in progress: abstract triangle E1.
- Tri3.lean PROVED: existsUnique_distinguished_of_shortExact, connecting_naturality (abstract triangle). Next Edge3.lean (edge map characterization/functoriality), then PLAN3.md.
- Edge3.lean PROVED: unith_comp_edgeh, edgeh_comp (coherence for D(Ab)). ALL of E1, E2, E4 proved in scratch. Next: rewire Stmts3 imports, write PLAN3.md, return units.
- PLAN3.md WRITTEN. Only the structured return is left.
- REVISION after ref3 report (planning agent 3): originals saved in coho/old-nomod/; converting Tri,Tri3,Edge3,Alg3,CechAlg3,Cech3,Stmts3 to Lean modules in place (from coho-ref3/mod), then new lemmas (Comm3.lean), then edit PLAN3.md §§2,5,6,7,9.
- (planning agent 3) ALL 6 proved files now MODULES in place and recompiled (Alg3 lTensor_mem_intSpan done with intSpan_le; CechAlg3 uses Fin.faceSwap). squareIso = (pullbackCompIsoOfCommSq ⟨w.symm⟩).app P (library!). Writing Sq3.lean (E5(a) proofs: naturality, resSquare_app_apply, cohomologyPullback_comp) and Der3.lean (NatTrans.rightDerivedFunctor, E8(a)); Stmts3 will import them.
- Sq3.lean PROVED (E5 (a) lemmas: squareIso/resSquare naturality, resSquare_app_apply, res_comp_map_res, cohomologyPullback_comp). Der3.lean PROVED (NatTrans.rightDerivedFunctor, commShift, single unit). Next: PushZero3.lean (isZero_rightDerived_push), naturality of edgeh in 2nd functor, rewire Stmts3, edit PLAN3.
- Edge3 gained natTrans_ext_of_isKInjective, edgeh_naturality_right (proved); PushZero3.lean PROVED (isZero_rightDerived_push, unit E5). Now CohEdge3.lean: cohomologyEdge lemmas (E5 (b)).
- CohEdge3.lean PROVED (toSheafPullbackComparison_comp_counit, cohomologyEdge_*, cohomologyMap_squareIso_cohomologyPullback, cohomologyEdge_resSquare). Now rewiring Stmts3.lean (script), then PLAN3.md edits, then return units.
- Stmts3.lean REWIRED and compiles (module): proofs of cechD_eq_D, hom_ext_of_disjoint, isAffineOpen_iInf, existsUnique_distinguished, RΓedge_RΓres inside. RΓedge now via rightDerivedFunctorCompIso + presKInj_push. NEXT: check cited names, edit PLAN3.md (script plan3edit.py), return units E1-E8.
- PLAN3.md EDITED (plan3edit.py applied, do not rerun). Left: append paths section, return units.
- PLAN3.md complete with path table; Ax3.lean checks axioms of the proofs in Stmts3. ONLY the structured return is left.
