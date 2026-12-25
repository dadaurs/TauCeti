export const meta = {
  name: 'bs17-parallel',
  description: 'In parallel with bs17-paper: tensor and duals in 2.1a, line bundles and finitely presented models on perfections (needed for Theorem 8.3), and excision for abstract blowups (1.1)',
  phases: [{ title: 'Plan' }, { title: 'Prove' }, { title: 'Verify' }, { title: 'Repair' }, { title: 'Commit' }],
}
const SP = '/tmp/claude-0/s/646376591868/scratchpad'
const COMMON = `Repo /home/user/TauCeti (Lean 4, Mathlib), branch bs17/vdescent-sync. Machine shared by several agents (4 cores, 15GB): run EVERY Lean or lake command through the slot wrapper: '${SP}/leanslot lake env lean <file>' or '${SP}/leanslot lake build <Module>' (it waits for a free slot: use a 600000 ms tool timeout or background). Never 'lake update'. If an import's olean is missing, build that module.
Upstream main is git ref refs/upstream/main (newer, other toolchain): git grep/show it for existing results; never merge it. Mathlib source: .lake/packages/mathlib.
Shared working tree: touch only your unit's own file(s). Do NOT commit, push, stash, checkout, reset or open PRs. Scratch goes in ${SP}/<unit>/. Agents can be killed by a usage limit: keep ${SP}/<unit>/NOTES.md current (what works, what is left, dead ends), and read it first if it exists, with any draft of your file already in the tree: continue that draft rather than restarting.
Tau Ceti guidelines are binding: .claude/CLAUDE.md, .github/pull_request_template.md (checks Q1-Q5) and the review rubrics in /home/user/taucetiproject/taucetireview/rubrics (read api-design, generality, placement, naming with references/naming-conventions.md, documentation, proof-quality, reuse, attribution before writing). In particular: no proof over 50 lines (split at natural stages), no undocumented change/show, no unused or removable hypotheses, no duplicated blocks, minimal public API, one topic per file, sibling files sharing a stem go in a directory, references cited in the module docstring.
The current work is v-cohomology at Witt length one, by the elementary route of ${SP}/coho/PLAN.md (route C; unit names C1-C5, S1-S4, E1-E6 refer to its section 7; the author's proved scratch files are in ${SP}/coho/, compile with coho/run.sh). Four agents work at the same time. The units K1-K6, W1, W2 (elementary Amitsur exactness, v-cohomology, Witt vectors) and the plan for Theorem 8.3 in ${SP}/paper/ belong to others: do not do them, do not touch their files; use their results once they are committed (git log). leanslot refuses lake shake and whole-library builds. Finished drafts of the files of unit K1, with their intended paths, are in ${SP}/K1/tree/. The goal is the whole paper (text: ${SP}/roadmap/paper/bs17.txt, pdf beside it); roadmap 2.5 is finished too. Never run leanchecker --help. Section 2.1 is PROVED and committed (Descent/Perfection/VStack/); this is follow-up work. Improvements that need edits to existing files are NOT to be made: list them under DEFERRED in the notes. Another agent is refactoring the existing files of the branch at the same time and may split, rename or move them: if an import disappears, look in git log. Keep drafts in the scratch directory and compile them from there; put a file into the tree only when it is finished.
Rules: no sorry/admit, no axioms beyond propext, Classical.choice, Quot.sound, no native_decide, no set_option, no maxHeartbeats, no meta code, lines <= 100 chars, Mathlib naming/docstrings, the repo's module header style ('module', 'public import', 'public section'; see a neighbouring file). Prefer focused lemmas.
Specification sources: the user's current roadmap roadmap/PerfectSchemeVDescent/README.md, rewritten on 23 December (authoritative for targets; sections 1.2-1.9 and 2.1 are the route: closed pairs 1.5, blowup pairs 1.6-1.7, Noetherian induction and continuity 1.9, assembly 2.1, corollaries 2.1a; do not edit roadmap/, and cite BS17 or the Stacks Project rather than roadmap section numbers in Lean docstrings); ${SP}/ledger.md, section 'Dependency ledger and critical path (December 2026)' of the previous version (statement of every unit; 'README <unit>' in a specification means this file); ${SP}/units.md (paths and sketches for M1,C1,C2,V0,C3,S1,G1,G2,G3,P1,T1,T3,D,T4); ${SP}/referee.md (referee's detailed proofs and corrections for T1-T6, L1-L3); ${SP}/referee-blowups.md and ${SP}/referee-morphisms.md (detailed proofs and corrections for G1-G5,D,E1,E2 and M1-M3,S1-S3,C1-C3,P1). Referee corrections override the README. All units already verified are committed on the branch: see 'git log --oneline -30' and the files. If a statement is false or badly shaped, prove the corrected version that still delivers what dependent units need, and say so. Iterate until done, it may be long. If truly stuck, status 'blocked' with 'needs X'; never leave a sorry, add a trivializing hypothesis, or silently weaken.`
const R = { type:'object', required:['status','files','declarations','notes'], properties:{ status:{enum:['proved','partial','blocked']}, files:{type:'array',items:{type:'string'}}, declarations:{type:'array',items:{type:'string'}}, notes:{type:'string'} } }
const V = { type:'object', required:['ok','issues','remarks'], properties:{ ok:{type:'boolean'}, issues:{type:'array',items:{type:'string'}}, remarks:{type:'string'} } }
const C = { type:'object', required:['committed','pushed','output'], properties:{ committed:{type:'boolean'}, pushed:{type:'boolean'}, output:{type:'string'} } }
const run = (p, o) => agent(p, {effort:'high', ...o}).catch(() => null)
const done = []
const U = {
  X1: 'the rest of roadmap section 2.1a: for an abstract blowup square of qcqs F_p-schemes the equivalence from finite locally free modules on Y_perf to the categorical pullback (Descent/Perfection/VStack/AbstractBlowup.lean, Sites/VTopology/CategoricalPullback.lean, Sites/Descent/Square/CategoricalPullback.lean) is compatible with pullback along morphisms of squares, with tensor products (monoidal structure on the categorical pullback of monoidal functors) and with duals. Reuse Sites/Descent/Monoidal/, VStack/Monoidal.lean, CategoryTheory/Monoidal/TensorHom.lean; refs/upstream/main has Limits/Shapes/Pullback/Categorical/Monoidal.lean, which is not on this branch: look at it, reuse its design, and if you need it, write the statements so that they can later be replaced by it (list this under DEFERRED)',
  X2: 'BS17 Lemma 3.5 and its surroundings: for a qcqs F_p-scheme X, every line bundle on X_perf comes, after a p-power, from X: Pic(X)[1/p] = Pic(X_perf), with multiplication by p given by Frobenius pullback; injectivity and surjectivity, also for the groupoid level statement needed to descend a trivialization or an isomorphism to a Frobenius stage; and the same for global sections of a line bundle on X_perf as a colimit along Frobenius. First search the branch and refs/upstream/main (VectorBundle/Perfection.lean, VectorBundle/Limit, LineBundle/Limit.lean on main, Frobenius/Perfection/*) and prove only what is missing. Consequence to include: L on X is ample iff its pullback to X_perf is ample (or the version for a model X of a perfect scheme that the text of BS17 sections 3 and 8 uses)',
  X3: 'BS17 section 3 on finite presentation: perfectly finitely presented morphisms of perfect qcqs F_p-schemes (Definition 3.10 and Propositions 3.11 to 3.13 of the paper): definition, equivalent characterization by commuting with filtered limits if feasible, existence of finitely presented models and descent of maps between perfections to a Frobenius stage, stability under composition and base change, perfectly proper morphisms, and that properness and separatedness can be tested on a model. Read SchemeAndStackFoundations sections 0.23-0.26 in '+SP+'/offsrwd/TauCetiRoadmap for the statements. Split into several files; status partial with a clear list is fine if it is long',
}
const go = async (u) => {
  const spec = 'unit ' + u + ': ' + U[u] + '.' + (done.length ? '\nCommitted before: ' + done.join('; ') : '')
  let r = null
  for (let k = 0; k < 5 && (!r || r.status === 'partial'); k++) {
    const n = await run(COMMON + '\nTASK: prove ' + spec + (r ? '\nContinue; earlier report: ' + JSON.stringify(r) : ''), {label:'prove:' + u + (k ? '#' + (k+1) : ''), phase:'Prove', schema:R})
    if (!n) break
    r = n
  }
  let ok = false, issues = [], defer = ''
  for (let i = 0; r && r.status === 'proved' && i < 3; i++) {
    const v = await run(COMMON + '\nYou are an adversarial reviewer independent of the author; edit no project file. Check ' + spec + '\nReport: ' + JSON.stringify(r) + '\n(1) CORRECTNESS: build the modules, zero errors and warnings; #print axioms of every public declaration; hunt for weakened or vacuous statements, hidden hypotheses, docstrings that promise more than is proved. ' + (i === 0 ? '(2) TAU CETI GUIDELINES: apply all code rubrics and Q1-Q5 of the pull request template to every declaration, once and completely. ' : '(2) Only check that the earlier findings are fixed: ' + JSON.stringify(issues) + ' ') + 'issues: only what must be fixed and can be fixed inside these files, with location, evidence and fix. Findings that need other files go in remarks under DEFERRED.', {label:'verify:' + u + '#' + (i+1), phase:'Verify', schema:V})
    if (!v) break
    if (v.remarks) defer += v.remarks + '\n'
    issues = v.issues
    if (v.ok) { ok = true; break }
    if (i === 2) break
    const n = await run(COMMON + '\nRepair ' + spec + '\nReport: ' + JSON.stringify(r) + '\nFix these findings, weakening nothing; if one is wrong say so with evidence: ' + JSON.stringify(issues), {label:'repair:' + u + '#' + (i+1), phase:'Repair', schema:R})
    if (!n) break
    r = n
  }
  const c = ok ? await run('In /home/user/TauCeti, commit finished unit ' + u + ', files ' + JSON.stringify(r.files) + '. Run ' + SP + "/leanslot lake build on their modules (600000 ms timeout); if it fails, do NOT commit and return the errors. Write a commit message (subject 'feat(BS17): ...' under 90 chars, short body naming the main declarations; no AI model names or trailers) to " + SP + '/msg-' + u + " and run '" + SP + '/commit-unit ' + SP + '/msg-' + u + " <files>', which commits just those paths and pushes. Nothing else with git.", {label:'commit:' + u, phase:'Commit', effort:'low', schema:C}) : null
  if (c && c.pushed) done.push(u + ' (' + r.files.join(', ') + ')')
  log(u + ': ' + (r ? r.status : 'agent failed') + ', reviewed=' + ok + ', pushed=' + !!(c && c.pushed))
  return {u, ok, r, c, issues, defer}
}


const PU = { type:'object', required:['units','summary'], properties:{ summary:{type:'string'}, units:{type:'array',maxItems:8,items:{type:'object',required:['id','spec'],properties:{id:{type:'string',description:'E1, E2, ...'},spec:{type:'string',description:'file, exact statements, inputs by name, proof in outline with reference to the section of PLAN3.md'}}}} } }
const REF = 'The last referee report on PLAN.md is the last result of the journal of workflow wf_553690e0-674; it is copied to ' + SP + '/coho/REFEREE2.json.'
const planning = (async () => {
  let p = await run(COMMON + '\nTASK (no Lean files in the tree). Write ' + SP + '/coho/PLAN3.md: a corrected, self-contained plan for the parts of PLAN.md that are not proved: S4 (comparison with the site of all qcqs schemes, statement of M[0] = R Gamma_v) and the chain E1-E6 for excision (T3, roadmap 1.1). ' + REF + ' Every BLOCKING item and GAP must be resolved by a written proof, with the simplest option (the referee suggests the kernel sheaf argument for E6, an AlgComplex with a free choice of K 1 and an explicit shift for E2, and stating E4 over affine opens of a general Y). Give exact Lean statements that typecheck, in a file coho/Stmts3.lean, including the final theorem in D(Ab) with its maps, its version over opens and its naturality. If full T3 in D(Ab) is disproportionately expensive, say so and give a cheaper form that still contains BS17 Lemma 4.6(i) as a long exact sequence with specified maps, as a first target. Return the units, dependency ordered, each small enough for one agent, starting with those already proved in scratch (coho/Tri.lean, coho/Cone.lean) and those that do not need Theorem V (unit K2, coho/CoreNU.lean), which another agent is moving into the project. S4 is NOT part of your task: it is unit K6 of another agent.', {label:'plan3', phase:'Plan', schema:PU})
  for (let i = 0; p && i < 2; i++) {
    const v = await run(COMMON + '\nReferee ' + SP + '/coho/PLAN3.md and Stmts3.lean as a hostile expert who did not write them; edit nothing. ' + REF + ' Check that every point is really resolved, re-derive each proof, test statements on small cases (I = 0, I = (1), X empty, E empty, nilpotents), and check library names and statements with Lean. ok=true only if a prover could follow each unit as written. Units: ' + JSON.stringify(p.units), {label:'referee3#' + (i+1), phase:'Plan', schema:V})
    if (!v || v.ok || i === 1) { if (v && !v.ok) p.open = v.issues; break }
    p = await run(COMMON + '\nRevise PLAN3.md and Stmts3.lean in place according to this report, answering wrong points with a proof, and return the units again. ' + JSON.stringify(v), {label:'revise3#' + (i+1), phase:'Plan', schema:PU}) || p
  }
  return p
})()
const res = []
const laneX = (async () => { for (const u of ['X1','X2','X3']) res.push(await go(u)) })()
const laneE = (async () => {
  const p = await planning
  if (!p) return
  for (const x of p.units) {
    U[x.id] = 'unit ' + x.id + ' of ' + SP + '/coho/PLAN3.md. ' + x.spec + ' If a needed result of unit K2 (Theorem V) is not committed yet, look in the working tree and in coho/CoreNU.lean, develop against that, and report partial rather than duplicating it.' + (p.open ? ' Open remarks of the last referee, to be resolved where they concern this unit: ' + JSON.stringify(p.open) : '')
    const r = await go(x.id); res.push(r)
    if (!r.ok) { log(x.id + ' not finished: later excision units wait'); break }
  }
})()
await Promise.all([laneX, laneE])
return {res, plan: await planning}
