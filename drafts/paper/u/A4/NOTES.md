# A4
Plan: two files. (1) RingTheory/Length/ScalarMultiple.lean: L(P/aP)+L(M/K)=L(M/aK)+L((P ⊓ a^-1(aK))/K), K<=P, no finiteness.
(2) RingTheory/Filtration/Demazure/Incidence.lean: intrinsic criterion via lengths, then nonempty_sub_one_iff. Drafts here: Scalar.lean, Incidence.lean.
Statement simplified: ∑ min k (μ-1) + #{0<ν} <= ∑ min (k+1) ν + c_k (equivalent to Stmts83 by hsum).
DONE: both files in the tree, built, axioms checked; CHANGES.md updated. Check.lean derives the Stmts83 form.
Hypotheses (counterexamples): hP: M=(R/m^2)^2, P=0+R/m^2, mu=(2,2). hlen: M=(R/m)^2=P, mu=(1,1). hsum/hM: M=R/m^2, P=mM, mu=(1).
hϖ: ϖ=0, nu=(2,1,1), mu=(2,2), P=first summand (k=1).
REVIEW FIX: length_map_quotient_comap_subtype and hmap removed, now via LinearMap.length_quotient_comap_of_surjective
and TauCeti.map_lsmul_eq_smul.
DEFERRED: Demazure.lean `nonempty_iff_sum_min_le` could be derived from / placed beside nonempty_iff_sum_min_le_length.
