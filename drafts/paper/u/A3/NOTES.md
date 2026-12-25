# A3 plan (decided)
Files:
1. RingTheory/Grassmannian/ProductRing.lean: S -> prod S_i bijective, S_i local (or val rings with K_i): points of G(k,M) glue/extend, M finite.
2. Algebra/Module/PseudoCoherent/IsogenyCokernel/Detection.lean: Q 1-fpd s-torsion, S->prod B_i with a in sB_i all i => a in sR: Q -> prod B_i⊗Q injective.
3. RingTheory/Filtration/BaseChange/Detection.lean: x in N j iff 1⊗x in (N j)_{B_i} for all i (no fpd/torsion hyps needed), any Filtration with fin proj gradeds.
4. RingTheory/Filtration/Demazure/ValuationRing.lean: general existence by induction on type with fiberBaseChangeEquiv + cons.
5. RingTheory/WittVector/DemazureFiltration/ValuationRing.lean: Witt statements.
files 1-3 done and in the tree (drafts ProductRing, Detection1, Detection2). Next: Demazure4.lean, Witt5.lean
Demazure4 done (compiles); next Witt5.lean
All 5 files in tree and pass lint. Polishing: generalise ProductRing (drop IsLocalRing, use rankIdempotent; state as existsUnique), then CHANGES.md
DONE: tree files are the final versions (scratch drafts are older). Lints pass, axioms standard. Names in CHANGES.md.
Lean pitfall: in `variable` lines write `WittVector p R`, not the local notation (instances are then not found).
Q3 notes: perfectness of R needed (R=F_p[t^p] -> F_p(t)); I.FG needed (V + K square zero); 1-fpd needed (Q=V/m), torsion needed (Q=W(V)/[a]).
  `[IsReduced (K i)]` in mem_demazureFiltration_N_iff_of_injective: needed for base change of filtrations to exist (Tor); no counterexample to the bare statement known.
DEFERRED (edits of existing files):
* the private map `toGr` and `exact_inclusion_toGr` in Filtration/BaseChange.lean could be public; Detection.lean has the same map as a local `π`.
* Grassmannian/ValuationRing.lean could move with ProductRing.lean into a common directory; Filtration/BaseChange.lean -> BaseChange/Basic.lean.
Repair round 2 applied by fix.py (weakened hgr, reuse of Projective vanishing, IsSMulRegular.rTensor, citations); next: build+lint+shake-free check
Repair round 2 done: built, linted, CHANGES.md updated. New Mathlib: simp [<- quotTensorEquivQuotSMul_symm_mk] fails, explicit rw used.
