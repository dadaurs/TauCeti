STATE: DRAFT IN PROGRESS (workflow ahead.js: later units are drafted against the statements of Stmts83.lean while their inputs are being proved). If you are not the draft agent: if this line says DRAFT IN PROGRESS and a file in this folder changed in the last 20 minutes, wait with sleeps until it says DRAFT FINISHED; otherwise write TAKEN OVER here, take over what is in this folder, port it to the committed inputs and finish the unit.

# P7a design (draft agent)
Build: `./c.sh Name [-o]` compiles src/P7a/Name.lean. lib/ has copies of the oleans of the drafts of P5 (P5x.*) and P7c (P7cSeparation, for tensorSection, eval_tmul_eval_comm_of_tensorPow_iso).
* P6a gives surjectivity of restriction to B^perf without p-powers. So (E) becomes: EVERY section of D^m (m > 0) on Gr_S extends to Gr_{S+mu} itself; no unit tracking, only Nonempty isos.
* B := closed set of points of X^perf whose chain ends in Gr_S (closed: complement is a union of D(v)). (E) needs mem_or_hasExactType, which PLAN gives to P7b (depends on P7a!): do it here, file ExactType.lean.
* Files: ExactType (WG/ExactType), LineBundle (Frobenius/Perfect/PointModule/LineBundle: sections of PM(L) nonzero at field point iff in nonvanishing locus, mk L = mk L' iff PM iso),
  Model (HasAmpleModel; resolution model with L, A ample, M, N: l^N = A*M, sections of M detecting exact type), Extension (E), Vanishing (V).
STATUS LOG
* compile: ExactType, FieldPoints, ClosedImmersion, PullbackSection, LineBundle, Model (docs of Model TODO). NEXT: ExtendSections (general extension theorem on X^perf in terms of functors), Extension, Vanishing.
* FieldPoints not needed (moved to src/unused). ExtendSections, Extension compile without sorry (main theorem exists_section_insert_eval_eq: extension without p-powers). NEXT: Vanishing, then docs, Check (old statements), lint, CHANGES.
* ALL PROOFS DONE (no sorry outside stubs), incl. Vanishing. LEFT: docs/final names (Transport, CommonPower, FunctorOfPoints), Check.lean (old statements), lint, port script, CHANGES.
