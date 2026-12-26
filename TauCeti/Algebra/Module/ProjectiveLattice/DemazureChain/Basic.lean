/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Demazure
public import TauCeti.Algebra.Module.ProjectiveLattice.Modification

/-!
# Demazure chains of lattices

Let `B` be a commutative ring with an element `π`, let `K` be a commutative `B`-algebra and `V` a
`K`-module. Let `μ` be a finite family of natural numbers. A *Demazure chain of type `μ`* is a
sequence `c 0 ⊇ c 1 ⊇ ⋯` of finite projective lattices in `V` (`TauCeti.ProjectiveLattice`) in which
`c (i + 1)` is an elementary modification of `c i` of rank `#{j | i < μ j}`: it contains `π c i`,
and `c i ⧸ c (i + 1)` is finite projective of that rank over `B ⧸ (π)`. The chain is constant from
the largest part `h = sup μ` on.

If `π` is a nonzerodivisor of `B`, the Demazure chains with `c 0 = Λ₀` are the same as the lattices
`Λ ⊆ Λ₀` with a Demazure filtration of type `μ` of `Λ₀ ⧸ Λ` for the ideal `(π)`
(`TauCeti.ProjectiveLattice.DemazureSublattice`): the lattice is the last one of the chain, and
`c i` is the preimage in `Λ₀` of the `i`-th step of the filtration. For a fixed lattice `Λ`, the
chains from `Λ₀` to `Λ` are the Demazure filtrations of `Λ₀ ⧸ Λ`. For `π = n` a natural number and
lattices in `B[1/n]^ι`, this is compatible with base change along ring maps `B → B'` such that `n`
is a nonzerodivisor of `B'`.

For the Witt vectors `B = W(A)` of a perfect ring `A` of characteristic `p`, `π = p` and
`K = W(A)[1/p]`, chains that start at the standard lattice `W(A)ⁿ` are the points of the Demazure
resolution of Bhatt and Scholze. In contrast to the base change `W(A') ⊗ (Λ₀ ⧸ Λ)` of modules, the
base change of lattices is strictly functorial, so that the chains form a functor.

## Main definitions

* `TauCeti.ProjectiveLattice.IsDemazureChain π μ c`: the sequence `c` of lattices is a Demazure
  chain of type `μ`.
* `TauCeti.ProjectiveLattice.IsDemazureChain.toSublattice`: the last lattice of a chain, with the
  filtration given by the chain.
* `TauCeti.ProjectiveLattice.demazureChainEquivSublattice`: the Demazure chains that start at `Λ₀`
  are the lattices in `Λ₀` with a Demazure filtration of the quotient.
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
* `TauCeti.ProjectiveLattice.IsDemazureChain.toSublattice_awayNatCastBaseChange`: compatibility of
  the filtration of a chain with base change.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 7.10, Definition 8.4 and Proposition 8.6.
-/

public section

open Finset
open scoped TensorProduct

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

namespace IsDemazureChain

variable (hc : IsDemazureChain π μ c) (h₀ : c 0 = Λ₀)

/-- The last lattice of a Demazure chain that starts at `Λ₀`, with the filtration of the quotient of
`Λ₀` by it that is given by the chain. The element `π` can be a zero divisor of `B`. If it is not,
this is one direction of `TauCeti.ProjectiveLattice.demazureChainEquivSublattice`. -/
noncomputable def toSublattice : DemazureSublattice (Ideal.span {π}) μ Λ₀ :=
  .ofSteps (fun i ↦ (c i).toSubmodule) (c (univ.sup μ)) (congrArg _ h₀) (fun i ↦ (hc i).le)
    (fun i ↦ by
      rw [Submodule.ideal_span_singleton_smul]
      rintro _ ⟨v, hv, rfl⟩
      exact (hc i).smul_mem v hv)
    (fun _ hi ↦ congrArg _ (hc.eq_of_sup_le (Finset.sup_le fun j _ ↦ hi j)))
    (fun i ↦ inferInstanceAs (Module.Finite _ (_ ⊗[B] RelQuotient (c i) (c (i + 1)))))
    (fun i ↦ (hc i).projective) fun i ↦ (hc i).rank

/-- The lattice given by a Demazure chain is the last lattice of the chain. -/
@[simp]
theorem lattice_toSublattice : (hc.toSublattice h₀).lattice = c (univ.sup μ) :=
  DemazureSublattice.lattice_ofSteps ..

/-- The preimage in `Λ₀` of the `i`-th step of the filtration given by a Demazure chain is the
`i`-th lattice of the chain. -/
@[simp]
theorem step_toSublattice (i : ℕ) : (hc.toSublattice h₀).step i = (c i).toSubmodule :=
  DemazureSublattice.step_ofSteps ..

end IsDemazureChain

/-- The filtration of `Λ₀ ⧸ Λ` given by a Demazure chain from `Λ₀` to `Λ`. The element `π` can be a
zero divisor of `B`. If it is not, this is one direction of
`TauCeti.ProjectiveLattice.demazureChainEquiv`. -/
noncomputable def toDemazureFiltration (hc : IsDemazureChain π μ c) (h₀ : c 0 = Λ₀)
    (h : c (univ.sup μ) = Λ) : (Ideal.span {π}).DemazureFiltration μ (RelQuotient Λ₀ Λ) :=
  DemazureSublattice.fiberEquiv (h.ge.trans ((hc.apply_sup_le 0).trans h₀.le))
    ⟨hc.toSublattice h₀, (hc.lattice_toSublattice h₀).trans h⟩

/-- The class of `x` lies in the `i`-th step exactly when `x` lies in the `i`-th lattice. -/
theorem mk_mem_toDemazureFiltration_N_iff (hc : IsDemazureChain π μ c) (h₀ : c 0 = Λ₀)
    (h : c (univ.sup μ) = Λ) (i : ℕ) (x : Λ₀.toSubmodule) :
    (Submodule.Quotient.mk x : RelQuotient Λ₀ Λ) ∈ (toDemazureFiltration hc h₀ h).N i ↔
      (x : V) ∈ c i := by
  have hle : Λ.toSubmodule ≤ (c i).toSubmodule := h.ge.trans (hc.apply_sup_le i)
  rw [toDemazureFiltration, DemazureSublattice.fiberEquiv_apply_N, hc.step_toSublattice,
    ← Submodule.mkQ_apply, ← Submodule.mem_comap, Submodule.comap_map_mkQ,
    sup_eq_right.2 (Submodule.comap_mono hle), Submodule.mem_comap, Submodule.subtype_apply,
    mem_toSubmodule]

section Equiv

variable (hπ : π ∈ nonZeroDivisors B)

variable (μ Λ₀) in
/-- **Demazure chains are lattices with a Demazure filtration of the quotient.** Let `π` be a
nonzerodivisor of `B` and `Λ₀` a lattice. A Demazure chain `c` of type `μ` with `c 0 = Λ₀`
corresponds to its last lattice `c h`, `h = sup μ`, with the Demazure filtration of `Λ₀ ⧸ c h` by
the `c i ⧸ c h`. The chain of a filtration consists of the preimages of its steps in `Λ₀`. -/
noncomputable def demazureChainEquivSublattice :
    {c : ℕ → ProjectiveLattice B K V // c 0 = Λ₀ ∧ IsDemazureChain π μ c} ≃
      DemazureSublattice (Ideal.span {π}) μ Λ₀ where
  toFun c := c.property.2.toSublattice c.property.1
  invFun x := ⟨x.stepLattice hπ, toSubmodule_injective (by simp), fun i ↦ by
    have h := x.finite_projective_rankAtStalk_stepQuotient i
    have hle := x.step_antitone i.le_succ
    have hsmul := x.smul_step_le i
    rw [← x.toSubmodule_stepLattice hπ i, ← x.toSubmodule_stepLattice hπ (i + 1)] at h hle hsmul
    exact ⟨hle, fun _ hv ↦ hsmul (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self π) hv),
      h.2.1, h.2.2⟩⟩
  left_inv c := Subtype.ext <| funext fun i ↦ toSubmodule_injective (by simp)
  right_inv x := DemazureSublattice.ext fun i ↦ by simp

/-- The lattice with a filtration given by a Demazure chain. -/
@[simp]
theorem demazureChainEquivSublattice_apply
    (c : {c : ℕ → ProjectiveLattice B K V // c 0 = Λ₀ ∧ IsDemazureChain π μ c}) :
    demazureChainEquivSublattice μ Λ₀ hπ c = c.property.2.toSublattice c.property.1 :=
  (rfl)

/-- The `i`-th lattice of the Demazure chain given by a filtration of `Λ₀ ⧸ Λ` is the preimage in
`Λ₀` of the `i`-th step. -/
@[simp]
theorem toSubmodule_demazureChainEquivSublattice_symm_apply
    (x : DemazureSublattice (Ideal.span {π}) μ Λ₀) (i : ℕ) :
    (((demazureChainEquivSublattice μ Λ₀ hπ).symm x).val i).toSubmodule = x.step i :=
  x.toSubmodule_stepLattice hπ i

/-- **Demazure chains are Demazure filtrations.** Let `π` be a nonzerodivisor of `B` and `Λ ⊆ Λ₀`
lattices in `V`. The Demazure chains `c` of type `μ` from `c 0 = Λ₀` to `c h = Λ`, where
`h = sup μ`, correspond to the Demazure filtrations of type `μ` of `Λ₀ ⧸ Λ` for the ideal `(π)`. The
steps of the filtration of `c` are the `c i ⧸ Λ`
(`TauCeti.ProjectiveLattice.mk_mem_demazureChainEquiv_N_iff`). -/
noncomputable def demazureChainEquiv (μ : κ → ℕ) (h : Λ ≤ Λ₀) :
    {c : ℕ → ProjectiveLattice B K V //
      c 0 = Λ₀ ∧ IsDemazureChain π μ c ∧ c (univ.sup μ) = Λ} ≃
        (Ideal.span {π}).DemazureFiltration μ (RelQuotient Λ₀ Λ) :=
  ((Equiv.subtypeEquivRight fun _ ↦ and_assoc.symm).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun c : ℕ → ProjectiveLattice B K V ↦
      c 0 = Λ₀ ∧ IsDemazureChain π μ c) fun c ↦ c (univ.sup μ) = Λ).symm).trans <|
  ((demazureChainEquivSublattice μ Λ₀ hπ).subtypeEquiv fun _ ↦ by
    rw [demazureChainEquivSublattice_apply, IsDemazureChain.lattice_toSublattice]).trans
      (DemazureSublattice.fiberEquiv h)

/-- The class of `x ∈ Λ₀` lies in the `i`-th step of the filtration of `Λ₀ ⧸ Λ` given by a chain `c`
exactly when `x` lies in `c i`. -/
@[simp]
theorem mk_mem_demazureChainEquiv_N_iff (h : Λ ≤ Λ₀)
    (c : {c : ℕ → ProjectiveLattice B K V //
      c 0 = Λ₀ ∧ IsDemazureChain π μ c ∧ c (univ.sup μ) = Λ}) (i : ℕ) (x : Λ₀.toSubmodule) :
    (Submodule.Quotient.mk x : RelQuotient Λ₀ Λ) ∈ (demazureChainEquiv hπ μ h c).N i ↔
      (x : V) ∈ c.val i :=
  mk_mem_toDemazureFiltration_N_iff c.property.2.1 c.property.1 c.property.2.2 i x

/-- A vector `x ∈ Λ₀` lies in the `i`-th lattice of the chain given by a filtration of `Λ₀ ⧸ Λ`
exactly when its class lies in the `i`-th step. -/
@[simp]
theorem coe_mem_demazureChainEquiv_symm_apply_iff (h : Λ ≤ Λ₀)
    (F : (Ideal.span {π}).DemazureFiltration μ (RelQuotient Λ₀ Λ)) (i : ℕ) (x : Λ₀.toSubmodule) :
    (x : V) ∈ ((demazureChainEquiv hπ μ h).symm F).val i ↔
      (Submodule.Quotient.mk x : RelQuotient Λ₀ Λ) ∈ F.N i := by
  rw [← mk_mem_demazureChainEquiv_N_iff hπ h, Equiv.apply_symm_apply]

end Equiv

/-- **Compatibility with base change.** Let `f : B →+* B'` be a ring map and `n` a natural number
that is a nonzerodivisor of `B'`, stated as faithfulness of `B'[1/n]`. If the chain `c'` consists of
the base changes of the lattices of `c` along `f`, then the lattice with filtration given by `c'` is
the base change of the one given by `c`. -/
theorem IsDemazureChain.toSublattice_awayNatCastBaseChange {B' ι : Type*} [CommRing B'] [Finite ι]
    {n : ℕ} [FaithfulSMul B' (Localization.Away (n : B'))]
    {Λ₀ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    {Λ₀' : ProjectiveLattice B' (Localization.Away (n : B')) (ι → Localization.Away (n : B'))}
    (f : B →+* B') (h : Λ₀.awayNatCastBaseChange f = Λ₀') {c : ℕ → ProjectiveLattice B _ _}
    {c' : ℕ → ProjectiveLattice B' _ _} (hc : IsDemazureChain (n : B) μ c) (h₀ : c 0 = Λ₀)
    (hc' : IsDemazureChain (n : B') μ c') (h₀' : c' 0 = Λ₀')
    (hcc' : ∀ i, c' i = (c i).awayNatCastBaseChange f) :
    hc'.toSublattice h₀' = (hc.toSublattice h₀).awayNatCastBaseChange f h := by
  ext1 i
  rw [step_toSublattice, hcc', toSubmodule_awayNatCastBaseChange,
    DemazureSublattice.step_awayNatCastBaseChange, step_toSublattice, coe_toSubmodule]

end TauCeti.ProjectiveLattice
