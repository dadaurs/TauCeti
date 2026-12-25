export const meta = {
  name: 'descendability',
  description: 'Separate contribution: descendable maps and their index in the derived category (Mathew, section 3; roadmap layer E5:descent), based on Tau Ceti main, one part after another',
  phases: [{ title: 'Prove' }, { title: 'Verify' }, { title: 'Repair' }, { title: 'Commit' }],
}
const SP = '/tmp/claude-0/s/646376591868/scratchpad'
const COMMON = `Repo /home/user/TauCeti (Lean 4, Mathlib), branch bs17/vdescent-sync. Machine shared by several agents (4 cores, 15GB): run EVERY Lean or lake command through the slot wrapper: '${SP}/leanslot lake env lean <file>' or '${SP}/leanslot lake build <Module>' (it waits for a free slot: use a 600000 ms tool timeout or background). Never 'lake update'. If an import's olean is missing, build that module.
Upstream main is git ref refs/upstream/main (newer, other toolchain): git grep/show it for existing results; never merge it. Mathlib source: .lake/packages/mathlib.
Shared working tree: touch only your unit's own file(s). Do NOT commit, push, stash, checkout, reset or open PRs. Scratch goes in ${SP}/<unit>/. Agents can be killed by a usage limit: keep ${SP}/<unit>/NOTES.md current (what works, what is left, dead ends), and read it first if it exists, with any draft of your file already in the tree: continue that draft rather than restarting.
Tau Ceti guidelines are binding: .claude/CLAUDE.md, .github/pull_request_template.md (checks Q1-Q5) and the review rubrics in /home/user/taucetiproject/taucetireview/rubrics (read api-design, generality, placement, naming with references/naming-conventions.md, documentation, proof-quality, reuse, attribution before writing). In particular: no proof over 50 lines (split at natural stages), no undocumented change/show, no unused or removable hypotheses, no duplicated blocks, minimal public API, one topic per file, sibling files sharing a stem go in a directory, references cited in the module docstring.
The task is the separate contribution on descendability (A. Mathew, The Galois group of a stable homotopy theory, arXiv 1404.2156, section 3) and its use in Bhatt-Scholze (arXiv 1507.06490, section 11; text: ${SP}/roadmap/paper/bs17.txt), done in the derived category without infinity-categories. Read ${SP}/qt/PLAN.md (sections 0, 5 'Track D', 6, 7) and ${SP}/qt/E5-descent.md, the roadmap layer. The shared tree contains Tau Ceti main f55e3bd6b47 and the Bhatt-Scholze branch. These units go on a branch of their own based on Tau Ceti main and will become separate pull requests to Tau Ceti: your NEW files may import only Mathlib, files that are on refs/upstream/main (check: git cat-file -e refs/upstream/main:<path>) and earlier units of this list, never files that exist only on the Bhatt-Scholze branch; do not mention BS17 branch files in docstrings. Search the tree and Mathlib for duplicates before adding anything. Improvements that need edits to existing files are NOT to be made: list them under DEFERRED. Do not use the names IsDescendable and descendabilityIndex_le, reserved by the roadmap for CAlg(C). Five agents work at the same time; the others are on other topics: leave their files alone. leanslot refuses lake shake and whole-library builds; never run leanchecker --help. Keep drafts in the scratch directory; put a file into the tree only when it is finished.
Rules: no sorry/admit, no axioms beyond propext, Classical.choice, Quot.sound, no native_decide, no set_option, no maxHeartbeats, no meta code, lines <= 100 chars, Mathlib naming/docstrings, the repo's module header style ('module', 'public import', 'public section'; see a neighbouring file). Prefer focused lemmas. The proofs in PLAN.md are partly unrefereed: check them on paper first; if a statement is false or badly shaped, prove the corrected version that still delivers what dependent units need, and say so. Iterate until done, it may be long. If truly stuck, status 'blocked' with 'needs X'; never leave a sorry, add a trivializing hypothesis, or silently weaken.`
const R = { type:'object', required:['status','files','declarations','notes'], properties:{ status:{enum:['proved','partial','blocked']}, files:{type:'array',items:{type:'string'}}, declarations:{type:'array',items:{type:'string'}}, notes:{type:'string'} } }
const V = { type:'object', required:['ok','issues','remarks'], properties:{ ok:{type:'boolean'}, issues:{type:'array',items:{type:'string'}}, remarks:{type:'string'} } }
const C = { type:'object', required:['committed','pushed','output'], properties:{ committed:{type:'boolean'}, pushed:{type:'boolean'}, output:{type:'string'} } }
const run = (p, o) => agent(p, {effort:'high', ...o}).catch(() => null)
const done = []
const T = 'unit ID of ' + SP + '/qt/PLAN.md section 5, Track D (statement and proof there; also the entry ID in ' + SP + '/qt/RESULT.json)'
const U = {}
for (const x of ['D1','D2','D3','D4','D5']) U[x] = T.replaceAll('ID', x)
U.D1 += '. This is the first pull request: general braided tensor triangulated categories, small and clean API'
U.D2 += '. Split into several files if it is long'
U.I0 = 'unit I0: existence of SSet.CoCartesianTransport p e for a coCartesian fibration p. A complete compiling proof is in ' + SP + '/qt/i0/Exist.lean; see PLAN.md section 5, Track I. Polish it to Tau Ceti style (use horn_one_\u03b9_eq_const) and add docstrings'
U.S1 = 'unit S1 of ' + SP + '/qt/PLAN.md section 5, Track S: Frobenius is zero on the higher homotopy of a simplicial F_p-algebra, and its perfection is discrete'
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
  const c = ok ? await run('In /home/user/TauCeti, commit finished unit ' + u + ', files ' + JSON.stringify(r.files) + '. Run ' + SP + "/leanslot lake build on their modules (600000 ms timeout); if it fails, do NOT commit and return the errors. Write a commit message (subject 'feat(<area>): ...' under 90 chars, short body naming the main declarations; no AI model names or trailers) to " + SP + '/msg-' + u + " and run '" + SP + '/commit-desc ' + SP + '/msg-' + u + " <files>', which commits just those paths on the separate branch, merges it and pushes the sync branch. If it refuses or fails, run git status in /home/user/TauCeti and report the output; repair nothing. Nothing else with git.", {label:'commit:' + u, phase:'Commit', effort:'low', schema:C}) : null
  if (c && c.pushed) done.push(u + ' (' + r.files.join(', ') + ')')
  log(u + ': ' + (r ? r.status : 'agent failed') + ', reviewed=' + ok + ', pushed=' + !!(c && c.pushed))
  return {u, ok, r, c, issues, defer}
}



for (const x of ['D3','D4','D5']) U[x] += '. D2 is committed: CategoryTheory/Localization/{DerivabilityStructure/LocalizedEquivalence,Monoidal/Transport}.lean and Algebra/Homology/Monoidal/KFlat/LeftDerivedTensor/Monoidal/{Basic,Triangulated}.lean'
U.S1 += '. The folder ' + SP + '/S1 belongs to older, unrelated work: use ' + SP + '/qt/S1 instead'
const res = []
for (const u of ['D1','D2','I0','D3','D4','D5','S1']) {
  if (['D3','D4','D5'].includes(u) && res.some(r => ['D1','D2','D3'].includes(r.u) && !r.ok && !(u === 'D4' && r.u === 'D3'))) { log(u + ' waits: an input is not finished'); continue }
  res.push(await go(u))
}
return {res}
