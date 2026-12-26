/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Demazure
public import TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.Basic

/-!
# Demazure chains and lattices with a Demazure filtration

Let `B` be a commutative ring with an element `π`, let `K` be a commutative `B`-algebra in which `π`
is invertible, and `Λ₀` a finite projective lattice in a `K`-module. A Demazure chain
`Λ₀ = c 0 ⊇ c 1 ⊇ ⋯` of type `μ` (`TauCeti.ProjectiveLattice.IsDemazureChain`) and a lattice
`Λ ⊆ Λ₀` with a Demazure filtration of type `μ` of `Λ₀ ⧸ Λ` for the ideal `(π)`
(`TauCeti.ProjectiveLattice.DemazureSublattice`) are the same data: the lattice is the last one of
the chain, and `c i` is the preimage in `Λ₀` of the `i`-th step of the filtration. For `π = n` a
natural number and lattices in `B[1/n]^ι`, this is compatible with base change along ring maps
`B → B'` such that `n` is a nonzerodivisor of `B'`.

For a fixed lattice `Λ`, this is `TauCeti.ProjectiveLattice.demazureChainEquiv`.

## Main definitions

* `TauCeti.ProjectiveLattice.demazureChainEquivSublattice`: the Demazure chains that start at `Λ₀`
  are the lattices in `Λ₀` with a Demazure filtration of the quotient.

## Main results

* `TauCeti.ProjectiveLattice.step_demazureChainEquivSublattice`: the submodules of `Λ₀` given by the
  filtration are the lattices of the chain.
* `TauCeti.ProjectiveLattice.demazureChainEquivSublattice_awayNatCastBaseChange`: compatibility with
  base change.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 8.4 and Proposition 8.6.
-/

public section

open Finset

namespace TauCeti.ProjectiveLattice

variable {κ : Type*} [Fintype κ] {μ : κ → ℕ}

section Equiv

variable {B K V : Type*} [CommRing B] [CommRing K] [Algebra B K]
variable [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower B K V]
variable {π : B} {Λ₀ : ProjectiveLattice B K V}

/-- The last lattice of a Demazure chain that starts at `Λ₀`, with the filtration of the quotient of
`Λ₀` by it that is given by the chain. -/
private noncomputable def chainToSublattice (hπ : IsUnit (algebraMap B K π))
    (c : {c : ℕ → ProjectiveLattice B K V // c 0 = Λ₀ ∧ IsDemazureChain π μ c}) :
    DemazureSublattice (Ideal.span {π}) μ Λ₀ :=
  have hle := (c.property.2.antitone (univ.sup μ).zero_le).trans c.property.1.le
  ⟨c.val (univ.sup μ), hle,
    demazureChainEquiv hπ μ hle ⟨c.val, c.property.1, c.property.2, rfl⟩⟩

private theorem step_chainToSublattice (hπ : IsUnit (algebraMap B K π))
    (c : {c : ℕ → ProjectiveLattice B K V // c 0 = Λ₀ ∧ IsDemazureChain π μ c}) (i : ℕ) :
    (chainToSublattice hπ c).step i = (c.val i).toSubmodule := by
  ext v
  rw [DemazureSublattice.mem_step_iff, mem_toSubmodule]
  exact ⟨fun ⟨_, h⟩ ↦ (mk_mem_demazureChainEquiv_N_iff hπ _ _ i _).mp h, fun h ↦
    ⟨c.property.1.le (c.property.2.antitone i.zero_le h),
      (mk_mem_demazureChainEquiv_N_iff hπ _ _ i _).mpr h⟩⟩

variable (μ Λ₀) in
/-- **Demazure chains are lattices with a Demazure filtration of the quotient.** Let `π` be
invertible in `K` and `Λ₀` a lattice. A Demazure chain `c` of type `μ` with `c 0 = Λ₀` corresponds
to its last lattice `c h`, `h = sup μ`, with the Demazure filtration of `Λ₀ ⧸ c h` by the
`c i ⧸ c h` (`TauCeti.ProjectiveLattice.demazureChainEquiv`). -/
noncomputable def demazureChainEquivSublattice (hπ : IsUnit (algebraMap B K π)) :
    {c : ℕ → ProjectiveLattice B K V // c 0 = Λ₀ ∧ IsDemazureChain π μ c} ≃
      DemazureSublattice (Ideal.span {π}) μ Λ₀ :=
  .ofBijective (chainToSublattice hπ) <| by
    refine ⟨fun c c' h ↦ Subtype.ext <| funext fun i ↦ toSubmodule_injective ?_, ?_⟩
    · rw [← step_chainToSublattice hπ, h, step_chainToSublattice]
    · rintro ⟨Λ, hΛ, F⟩
      obtain ⟨⟨c, h₀, hc, rfl⟩, rfl⟩ := (demazureChainEquiv hπ μ hΛ).surjective F
      exact ⟨⟨c, h₀, hc⟩, rfl⟩

/-- The lattice given by a Demazure chain is the last lattice of the chain. -/
@[simp]
theorem lattice_demazureChainEquivSublattice (hπ : IsUnit (algebraMap B K π))
    (c : {c : ℕ → ProjectiveLattice B K V // c 0 = Λ₀ ∧ IsDemazureChain π μ c}) :
    (demazureChainEquivSublattice μ Λ₀ hπ c).lattice = c.val (univ.sup μ) :=
  (rfl)

/-- The preimage in `Λ₀` of the `i`-th step of the filtration given by a Demazure chain is the
`i`-th lattice of the chain. -/
@[simp]
theorem step_demazureChainEquivSublattice (hπ : IsUnit (algebraMap B K π))
    (c : {c : ℕ → ProjectiveLattice B K V // c 0 = Λ₀ ∧ IsDemazureChain π μ c}) (i : ℕ) :
    (demazureChainEquivSublattice μ Λ₀ hπ c).step i = (c.val i).toSubmodule :=
  step_chainToSublattice hπ c i

/-- The `i`-th lattice of the Demazure chain given by a filtration of `Λ₀ ⧸ Λ` is the preimage in
`Λ₀` of the `i`-th step. -/
@[simp]
theorem toSubmodule_demazureChainEquivSublattice_symm_apply (hπ : IsUnit (algebraMap B K π))
    (x : DemazureSublattice (Ideal.span {π}) μ Λ₀) (i : ℕ) :
    (((demazureChainEquivSublattice μ Λ₀ hπ).symm x).val i).toSubmodule = x.step i := by
  rw [← step_demazureChainEquivSublattice hπ, Equiv.apply_symm_apply]

end Equiv

/-- **Compatibility with base change.** Let `f : B →+* B'` be a ring map and `n` a natural number
that is a nonzerodivisor of `B'`, stated as faithfulness of `B'[1/n]`. If the chain `c'` consists of
the base changes of the lattices of `c` along `f`, then the lattice with filtration given by `c'` is
the base change of the one given by `c`. -/
theorem demazureChainEquivSublattice_awayNatCastBaseChange {B B' ι : Type*} [CommRing B]
    [CommRing B'] [Finite ι] {n : ℕ} [FaithfulSMul B' (Localization.Away (n : B'))]
    {Λ₀ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    {Λ₀' : ProjectiveLattice B' (Localization.Away (n : B')) (ι → Localization.Away (n : B'))}
    (f : B →+* B') (h : Λ₀.awayNatCastBaseChange f = Λ₀')
    (c : {c : ℕ → ProjectiveLattice B _ _ // c 0 = Λ₀ ∧ IsDemazureChain (n : B) μ c})
    (c' : {c : ℕ → ProjectiveLattice B' _ _ // c 0 = Λ₀' ∧ IsDemazureChain (n : B') μ c})
    (hc : ∀ i, c'.val i = (c.val i).awayNatCastBaseChange f) :
    demazureChainEquivSublattice μ Λ₀' (IsLocalization.Away.algebraMap_isUnit _) c' =
      (demazureChainEquivSublattice μ Λ₀
        (IsLocalization.Away.algebraMap_isUnit _) c).awayNatCastBaseChange f h := by
  ext1 i
  rw [step_demazureChainEquivSublattice, hc, toSubmodule_awayNatCastBaseChange,
    DemazureSublattice.step_awayNatCastBaseChange, step_demazureChainEquivSublattice,
    coe_toSubmodule]

end TauCeti.ProjectiveLattice
