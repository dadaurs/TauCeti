# E1b notes
## Plan (agent 1)
* Reduce to T=K'=K field, phi=id (reducedness, PerfAlg.eq_of_forall_isField); induct on sup mu.
* Step1: predicate "a : T is the value at L1": forall g:T->T', chain d of type mu-1 from gL1 to gL: s(cons d) = g a. Existence via E1a + descent along
  v-cover (R0), equality on overlaps at field points by IH. No naturality lemma needed (predicate is stable under g).
* Step2: V=(latticeReduction p n).value L0, C k = image of {x | p^k x in p^(k+1)L0+L} (C 0 = image of L), a k = sum min k (mu-1) + n - len(L0/(p^(k+1)L0+L)).
  chain mu-1 from L1 to L exists iff a k <= dim(F ∩ C k) all k (A4). Under K->L': C_k(L') ⊇ span C_k(K) suffices, a_k same (type invariance).
* Pencils over R0=K[Q>=0] (AddMonoidAlgebra K NNRat, perfect), overlap K[Q]; charts x+ty and y+t^-1 x are the same lemma with x,y swapped.
  quotient of R⊗V by H_R+<x+ty> is free: transvection.
## Status
* IncidencePencil.lean (scratch): PROVED, needs docstrings/cleanup. `Module.Grassmannian.apply_baseChange_eq_of_le_finrank_inf`: lattice-free form of step 2
  (natural function s on points of G(k, V) with incidence conditions at all fields is constant on K-points). To become TauCeti/RingTheory/Grassmannian/IncidencePencil.lean (or similar).
* Next: FirstStep criterion over DVR with semilinear q : N -> V (A4 in terms of finrank); then lattices; then NaturalFunction.lean (descent + induction).
* ChainInc.lean (scratch): PROVED (`Ideal.DemazureFiltration.le_comap_and_nonempty_sub_one_iff`), needs docstrings. To become RingTheory/Filtration/Demazure/IncidenceSubspace.lean (or so).
* Next: Lat.lean (scratch): lattice criterion over fields + transport to G(r, T⊗V;T) via modificationEquiv + IsCartesian.isBaseChange, giving
  "natural function on first steps is constant"; then NaturalFunction.lean.
* In tree now: RingTheory/Grassmannian/Pencil.lean, RingTheory/Filtration/Demazure/FirstStep.lean, RingTheory/Length/BaseChange.lean (finished, documented). Next Lat.lean.
* Lat.lean: exists_isDemazureChain_iff (criterion for lattices over a field) PROVED; next: length invariance, incidenceSpace base change, transport (secondLattice / PhI map)
* Lat.lean: + length invariance, incidenceSpace base change, latticeOfPoint + map_latticeOfPoint PROVED. Next: Cons.lean (ProjectiveLattice/DemazureChain/Cons.lean: cons/tail of chains), final theorem of Lat, then NaturalFunction.lean
* Lat.lean: main theorem apply_eq_of_exists_isDemazureChain_sub_one proved modulo cleanup; next cleanup -> Resolution/FirstStep.lean
* Lat.lean: main theorem apply_eq_of_exists_isDemazureChain_sub_one proved modulo cleanup; next cleanup -> Resolution/FirstStep.lean
* In tree: ProjectiveLattice/DemazureChain/Cons.lean, WG/Resolution/FirstStep.lean (done). Next NatFun.lean
* NatFun.lean: exists_hasValue (descent) proved; left: isConstant (induction), public theorem, docs
* NatFun_proved.lean: full proof of constancy (isConstant) done. Left: split long proof, public theorem apply_eq_of_isDemazureChain, docs, move to tree, CHANGES.md
* NaturalFunction.lean in tree; Check.lean derives the stub. Left: lint/quality pass, CHANGES.md
* polishing: Pencil without FiniteDimensional, Length/Semilinear.lean new; all in tree. Left: build, #lint, CHANGES.md
DONE: 7 files in the tree, built, #lint clean, axioms standard, CHANGES.md written, Check.lean derives the stub.
## DEFERRED (edits to existing files, not made)
* `WG/Reduction.lean`: could host `ker_latticeReductionMk` and `finrank_latticeReduction` (private in WG/Resolution/FirstStep.lean).
* `ProjectiveLattice/Quotient.lean`: could host `relQuotientEquivMap` (Λ₁/Λ is the image of Λ₁ in Λ₀/Λ; private in WG/Resolution/FirstStep.lean).
* `Demazure/Incidence.lean` docstring could point to `Demazure/FirstStep.lean`.

## Repair round (agent 2), findings of the reviewer
Plan: PointModule/BaseChange.lean (new, def IsCartesian.baseChangeEquiv + _tmul + restrict_baseChangeEquiv); Span/Exchange.lean, Dimension/Quotient.lean (new, lin alg); LinearMap.length_map_eq_length_quotient_add in Length/Semilinear;
Length/BaseChange: drop baseChange_ideal_smul_top, main already has Submodule.baseChange_smul / baseChange_pow_smul_top (LinearAlgebra/TensorProduct/Submodule.lean); Functor.map_comp_apply/map_id_apply; docs of NaturalFunction, Cons.

DONE (repair): all 6 findings fixed, 10 files in the tree, built, #lint clean, Check.lean OK, CHANGES.md updated.
## DEFERRED (added in the repair)
* `RingTheory/Perfect/PointModule/VCover.lean`: replace the private `IsCartesian.exists_addEquiv` and `restrict_apply_eq_apply_lTensor` by `IsCartesian.baseChangeEquiv` and
  `IsCartesian.restrict_baseChangeEquiv` (factors are swapped: B on the left).
