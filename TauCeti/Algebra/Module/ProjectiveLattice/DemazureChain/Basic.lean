/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Modification
public import TauCeti.RingTheory.Filtration.Demazure
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-!
# Demazure chains of lattices

Let `B` be a commutative ring with an element `π`, let `K` be a commutative `B`-algebra in which `π`
is invertible, and `V` a `K`-module. Let `μ` be a finite family of natural numbers. A *Demazure
chain of type `μ`* is a sequence `c 0 ⊇ c 1 ⊇ ⋯` of finite projective lattices in `V`
(`TauCeti.ProjectiveLattice`) in which `c (i + 1)` is an elementary modification of `c i` of rank
`#{j | i < μ j}`: it contains `π c i`, and `c i ⧸ c (i + 1)` is finite projective of that rank over
`B ⧸ (π)`. The chain is constant from the largest part `h = sup μ` on.

For lattices `Λ ⊆ Λ₀`, the Demazure chains of type `μ` with `c 0 = Λ₀` and `c h = Λ` are the
Demazure filtrations of type `μ` of the `B`-module `Λ₀ ⧸ Λ` for the ideal `(π)`
(`Ideal.DemazureFiltration`): the chain `c` corresponds to the filtration by the `c i ⧸ Λ`. In
particular, the preimage in `Λ₀` of each step of such a filtration is again a finite projective
lattice.

For the Witt vectors `B = W(A)` of a perfect ring `A` of characteristic `p`, `π = p` and
`K = W(A)[1/p]`, chains that start at the standard lattice `W(A)ⁿ` are the points of the Demazure
resolution of Bhatt and Scholze. In contrast to the base change `W(A') ⊗ (Λ₀ ⧸ Λ)` of modules, the
base change of lattices is strictly functorial, so that the chains form a functor.

## Main definitions

* `TauCeti.ProjectiveLattice.IsDemazureChain π μ c`: the sequence `c` of lattices is a Demazure
  chain of type `μ`.
* `TauCeti.ProjectiveLattice.toDemazureFiltration`: the filtration of `Λ₀ ⧸ Λ` given by a chain.
* `TauCeti.ProjectiveLattice.demazureChainEquiv`: the chains from `Λ₀` to `Λ` are the Demazure
  filtrations of `Λ₀ ⧸ Λ`.

## Main results

* `TauCeti.ProjectiveLattice.IsDemazureChain.eq_of_sup_le`: a chain is constant from the largest
  part of its type on.
* `TauCeti.ProjectiveLattice.IsDemazureChain.awayNatCastBaseChange`: base change of chains.
* `TauCeti.ProjectiveLattice.mk_mem_toDemazureFiltration_N_iff`,
  `TauCeti.ProjectiveLattice.mk_mem_demazureChainEquiv_N_iff`: the class of `x ∈ Λ₀` lies in the
  `i`-th step of the filtration of `c` exactly when `x ∈ c i`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 7.10, Definition 8.4 and Proposition 8.6.
-/

public section

open Finset Module Submodule

namespace TauCeti.ProjectiveLattice

variable {B K V : Type*} [CommRing B] [CommRing K] [Algebra B K]
variable [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower B K V]
variable {κ : Type*} [Fintype κ]

/-! ### Chains of lattices -/

/-- A sequence `c` of lattices is a **Demazure chain of type `μ`** for the element `π` of `B` if
`c (i + 1)` is an elementary modification of `c i` of rank `#{j | i < μ j}` for every `i`: it
contains `π c i`, and `c i ⧸ c (i + 1)` is finite projective of that rank over `B ⧸ (π)`. -/
abbrev IsDemazureChain (π : B) (μ : κ → ℕ) (c : ℕ → ProjectiveLattice B K V) : Prop :=
  ∀ i, IsModification π #{j | i < μ j} (c i) (c (i + 1))

variable {π : B} {μ : κ → ℕ} {c : ℕ → ProjectiveLattice B K V}

namespace IsDemazureChain

/-- A Demazure chain is decreasing. -/
theorem antitone (hc : IsDemazureChain π μ c) : Antitone c :=
  antitone_nat_of_succ_le fun i ↦ (hc i).le

/-- A Demazure chain is constant from the largest part of its type on. -/
theorem eq_of_sup_le (hc : IsDemazureChain π μ c) {i : ℕ} (hi : univ.sup μ ≤ i) :
    c i = c (univ.sup μ) := by
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have h := hc i
    rw [filter_false_of_mem fun j hj ↦ ((le_sup hj).trans hi).not_gt, card_empty,
      isModification_zero_iff] at h
    exact h.trans ih

/-- The last lattice of a Demazure chain is contained in all others. -/
theorem apply_sup_le (hc : IsDemazureChain π μ c) (i : ℕ) : c (univ.sup μ) ≤ c i := by
  obtain hi | hi := le_total i (univ.sup μ)
  · exact hc.antitone hi
  · exact (hc.eq_of_sup_le hi).ge

/-- **Demazure chains are stable under base change** along a ring map `f : B →+* B'`, if `n` is
not a zero divisor in `B'`, so that `B'` is a subring of `B'[1/n]`. -/
theorem awayNatCastBaseChange {B' : Type*} [CommRing B'] {n : ℕ} {ι : Type*} [Finite ι]
    [FaithfulSMul B' (Localization.Away (n : B'))]
    {c : ℕ → ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    (hc : IsDemazureChain π μ c) (f : B →+* B') {π' : B'} (hπ : f π = π') :
    IsDemazureChain π' μ fun i ↦ (c i).awayNatCastBaseChange f :=
  fun i ↦ (hc i).awayNatCastBaseChange f hπ

end IsDemazureChain

/-! ### Chains and filtrations of the quotient -/

variable {Λ₀ Λ : ProjectiveLattice B K V}

section Subquotient

variable {N N' : Submodule B (RelQuotient Λ₀ Λ)} {P P' : Submodule B V}

/-- Let `N` and `N'` be submodules of `Λ₀ ⧸ Λ` with preimages `P` and `P'` in `Λ₀`. Then `P ⧸ P'` is
isomorphic to `N ⧸ N'`. -/
private noncomputable def subquotientEquiv (hP : (N.comap (mkQ _)).map Λ₀.toSubmodule.subtype = P)
    (hP' : (N'.comap (mkQ _)).map Λ₀.toSubmodule.subtype = P') :
    P.Subquotient P' ≃ₗ[B] N.Subquotient N' :=
  subquotientEquivOfEq _ _ _ _ hP'.symm hP.symm ≪≫ₗ
    LinearMap.mapSubquotientEquivOfInjective _ (injective_subtype _) _ _ ≪≫ₗ
      LinearMap.comapSubquotientEquivOfSurjective _ (mkQ_surjective _) _ _

/-- A submodule `P` of `Λ₀` is the preimage of `N ⊆ Λ₀ ⧸ Λ` if it has the same elements. -/
private theorem map_comap_eq (hP : P ≤ Λ₀.toSubmodule)
    (h : ∀ x : Λ₀.toSubmodule, (Submodule.Quotient.mk x : RelQuotient Λ₀ Λ) ∈ N ↔ (x : V) ∈ P) :
    (N.comap (mkQ _)).map Λ₀.toSubmodule.subtype = P := by
  ext x
  simpa [h] using fun hx ↦ hP hx

end Subquotient

/-- The submodule of `Λ₀ ⧸ Λ` given by a lattice of a chain. -/
private def chainStep (Λ₀ Λ : ProjectiveLattice B K V) (c : ℕ → ProjectiveLattice B K V) (i : ℕ) :
    Submodule B (RelQuotient Λ₀ Λ) :=
  ((c i).toSubmodule.comap Λ₀.toSubmodule.subtype).map (mkQ _)

/-- If `Λ ⊆ c i`, the class of `x` lies in `chainStep Λ₀ Λ c i` exactly when `x` lies in `c i`. -/
private theorem mk_mem_chainStep_iff {i : ℕ} (h : Λ ≤ c i) (x : Λ₀.toSubmodule) :
    (Submodule.Quotient.mk x : RelQuotient Λ₀ Λ) ∈ chainStep Λ₀ Λ c i ↔ (x : V) ∈ c i := by
  rw [← mkQ_apply, ← mem_comap, chainStep, comap_map_mkQ, sup_eq_right.2 (comap_mono h), mem_comap,
    subtype_apply, mem_toSubmodule]

/-- The filtration of `Λ₀ ⧸ Λ` given by a Demazure chain from `Λ₀` to `Λ`. The element `π` need not
be invertible in `K`. If it is, this is one direction of
`TauCeti.ProjectiveLattice.demazureChainEquiv`. -/
noncomputable def toDemazureFiltration (hc : IsDemazureChain π μ c) (h₀ : c 0 = Λ₀)
    (h : c (univ.sup μ) = Λ) :
    (Ideal.span {π}).DemazureFiltration μ (RelQuotient Λ₀ Λ) :=
  have hΛ (i) : Λ ≤ c i := h.ge.trans (hc.apply_sup_le i)
  have hstep (i) := map_comap_eq
    (toSubmodule_le_toSubmodule.2 ((hc.antitone i.zero_le).trans h₀.le))
    (mk_mem_chainStep_iff (hΛ i))
  have e (i) := (subquotientEquiv (hstep i) (hstep (i + 1))).baseChange B (B ⧸ Ideal.span {π}) _ _
  { N := chainStep Λ₀ Λ c
    mono i := Submodule.map_mono (comap_mono (hc i).le)
    smul_le i := by
      rw [ideal_span_singleton_smul]
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨π • x, (hc i).smul_mem x hx, rfl⟩
    N_zero := by simp [chainStep, h₀]
    N_eq_bot_of_forall_le i hi := by
      rw [chainStep, hc.eq_of_sup_le (Finset.sup_le fun j _ ↦ hi j), h, mkQ_map_self]
    hasFiniteProjectiveGradedPieces :=
      ⟨fun i ↦ .equiv (e i), fun i ↦ have := (hc i).projective; .of_equiv' (e i)⟩
    rankAtStalk_gr i q := by rw [← rankAtStalk_eq_of_equiv (e i), (hc i).rank] }

/-- The class of `x` lies in the `i`-th step exactly when `x` lies in the `i`-th lattice. -/
theorem mk_mem_toDemazureFiltration_N_iff (hc : IsDemazureChain π μ c) (h₀ : c 0 = Λ₀)
    (h : c (univ.sup μ) = Λ) (i : ℕ) (x : Λ₀.toSubmodule) :
    (Submodule.Quotient.mk x : RelQuotient Λ₀ Λ) ∈ (toDemazureFiltration hc h₀ h).N i ↔
      (x : V) ∈ c i :=
  mk_mem_chainStep_iff (h.ge.trans (hc.apply_sup_le i)) x

/-- Every Demazure filtration of `Λ₀ ⧸ Λ` comes from a chain: the preimages of its steps are
lattices, since each is an elementary modification of the one before. -/
private theorem exists_isDemazureChain (hπ : IsUnit (algebraMap B K π)) (h : Λ ≤ Λ₀)
    (F : (Ideal.span {π}).DemazureFiltration μ (RelQuotient Λ₀ Λ)) :
    ∃ c : ℕ → ProjectiveLattice B K V, (c 0 = Λ₀ ∧ IsDemazureChain π μ c ∧ c (univ.sup μ) = Λ) ∧
      ∀ i (x : Λ₀.toSubmodule),
        (Submodule.Quotient.mk x : RelQuotient Λ₀ Λ) ∈ F.N i ↔ (x : V) ∈ c i := by
  let P (i : ℕ) : Submodule B V := ((F.N i).comap (mkQ _)).map Λ₀.toSubmodule.subtype
  have hP (i) (x : Λ₀.toSubmodule) :
      (Submodule.Quotient.mk x : RelQuotient Λ₀ Λ) ∈ F.N i ↔ (x : V) ∈ P i := by
    simp [P]
  have hstep (i) (L : ProjectiveLattice B K V) (hL : L.toSubmodule = P i) :
      ∃ L', IsModification π #{j | i < μ j} L L' ∧ L'.toSubmodule = P (i + 1) := by
    have e := (subquotientEquiv hL.symm (rfl : P (i + 1) = _)).baseChange B (B ⧸ Ideal.span {π}) _ _
    have := Module.Projective.of_equiv' e.symm
    refine exists_isModification_toSubmodule_eq hπ
      (hL ▸ Submodule.map_mono (comap_mono (F.mono i))) (fun v hv ↦ ?_)
      fun q ↦ (congrFun (rankAtStalk_eq_of_equiv e) q).trans (F.rankAtStalk_gr i q)
    rw [← mem_toSubmodule, hL] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    exact ⟨π • x, F.smul_le i (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self π)
      (mem_comap.1 hx)), rfl⟩
  have hP₀ : Λ₀.toSubmodule = P 0 := by simp [P]
  have hex (i) : ∃ L : ProjectiveLattice B K V, L.toSubmodule = P i := by
    induction i with
    | zero => exact ⟨Λ₀, hP₀⟩
    | succ i ih =>
      obtain ⟨L, hL⟩ := ih
      exact (hstep i L hL).imp fun _ ↦ And.right
  choose c hc using hex
  refine ⟨c, ⟨toSubmodule_injective ((hc 0).trans hP₀.symm), fun i ↦ ?_,
    toSubmodule_injective ?_⟩, fun i x ↦ by rw [hP, ← hc, mem_toSubmodule]⟩
  · obtain ⟨L, hL, h⟩ := hstep i (c i) (hc i)
    rwa [← toSubmodule_injective (h.trans (hc (i + 1)).symm)]
  · simpa [hc, P, F.N_sup_eq_bot] using h

/-- **Demazure chains are Demazure filtrations.** Let `π` be invertible in `K` and `Λ ⊆ Λ₀` lattices
in `V`. The Demazure chains `c` of type `μ` from `c 0 = Λ₀` to `c h = Λ`, where `h = sup μ`,
correspond to the Demazure filtrations of type `μ` of `Λ₀ ⧸ Λ` for the ideal `(π)`. The steps of the
filtration of `c` are the `c i ⧸ Λ` (`TauCeti.ProjectiveLattice.mk_mem_demazureChainEquiv_N_iff`).
-/
noncomputable def demazureChainEquiv (hπ : IsUnit (algebraMap B K π)) (μ : κ → ℕ) (h : Λ ≤ Λ₀) :
    {c : ℕ → ProjectiveLattice B K V //
      c 0 = Λ₀ ∧ IsDemazureChain π μ c ∧ c (univ.sup μ) = Λ} ≃
        (Ideal.span {π}).DemazureFiltration μ (RelQuotient Λ₀ Λ) :=
  .ofBijective (fun c ↦ toDemazureFiltration c.property.2.1 c.property.1 c.property.2.2) <| by
    refine ⟨fun c c' hcc' ↦ Subtype.ext <| funext fun i ↦ ext fun v ↦ ?_, fun F ↦ ?_⟩
    · -- All lattices of a chain are contained in `Λ₀`.
      by_cases hv : v ∈ Λ₀
      · exact (mk_mem_toDemazureFiltration_N_iff c.property.2.1 c.property.1 c.property.2.2 i
          ⟨v, hv⟩).symm.trans <| (iff_of_eq congr(_ ∈ ($hcc').N i)).trans <|
            mk_mem_toDemazureFiltration_N_iff c'.property.2.1 c'.property.1 c'.property.2.2 i _
      · exact iff_of_false (fun h ↦ hv (c.property.1.le (c.property.2.1.antitone i.zero_le h)))
          fun h ↦ hv (c'.property.1.le (c'.property.2.1.antitone i.zero_le h))
    · obtain ⟨c, hc, hN⟩ := exists_isDemazureChain hπ h F
      refine ⟨⟨c, hc⟩, Ideal.DemazureFiltration.ext fun i ↦ Submodule.ext fun y ↦ ?_⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [hN, mk_mem_toDemazureFiltration_N_iff]

/-- The class of `x ∈ Λ₀` lies in the `i`-th step of the filtration of `Λ₀ ⧸ Λ` given by a chain `c`
exactly when `x` lies in `c i`. -/
@[simp]
theorem mk_mem_demazureChainEquiv_N_iff (hπ : IsUnit (algebraMap B K π)) (h : Λ ≤ Λ₀)
    (c : {c : ℕ → ProjectiveLattice B K V //
      c 0 = Λ₀ ∧ IsDemazureChain π μ c ∧ c (univ.sup μ) = Λ}) (i : ℕ) (x : Λ₀.toSubmodule) :
    (Submodule.Quotient.mk x : RelQuotient Λ₀ Λ) ∈ (demazureChainEquiv hπ μ h c).N i ↔
      (x : V) ∈ c.val i :=
  mk_mem_toDemazureFiltration_N_iff c.property.2.1 c.property.1 c.property.2.2 i x

/-- A vector `x ∈ Λ₀` lies in the `i`-th lattice of the chain given by a filtration of `Λ₀ ⧸ Λ`
exactly when its class lies in the `i`-th step. -/
@[simp]
theorem coe_mem_demazureChainEquiv_symm_apply_iff (hπ : IsUnit (algebraMap B K π)) (h : Λ ≤ Λ₀)
    (F : (Ideal.span {π}).DemazureFiltration μ (RelQuotient Λ₀ Λ)) (i : ℕ) (x : Λ₀.toSubmodule) :
    (x : V) ∈ ((demazureChainEquiv hπ μ h).symm F).val i ↔
      (Submodule.Quotient.mk x : RelQuotient Λ₀ Λ) ∈ F.N i := by
  rw [← mk_mem_demazureChainEquiv_N_iff hπ h, Equiv.apply_symm_apply]

end TauCeti.ProjectiveLattice
