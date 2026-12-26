/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Demazure
public import TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.Basic

/-!
# Base change of Demazure chains and of their filtrations

Let `f : B → B'` be a map of commutative rings, `n` a natural number and `Λ ⊆ Λ₀` finite projective
lattices in `B[1/n]^ι`. The Demazure chains of type `μ` from `Λ₀` to `Λ` are the Demazure
filtrations of type `μ` of the `B`-module `Λ₀ ⧸ Λ`
(`TauCeti.ProjectiveLattice.demazureChainEquiv`). This file shows that the correspondence is
compatible with base change along `f`. No flatness is assumed: it applies to `W(A) → W(A')` for a
map `A → A'` of perfect rings of characteristic `p`.

The module `B' ⊗ (Λ₀ ⧸ Λ)` is isomorphic to the quotient of the base changes of `Λ₀` and `Λ`. The
isomorphism is characterized by its values: it carries `1 ⊗ [x]` to the class of the coordinatewise
image of `x` (`TauCeti.ProjectiveLattice.IsRelQuotientBaseChange`). Lattices over `B'` which are
only equal to the base changes of `Λ₀` and `Λ` are allowed, so the characterization can be used for
composites `B → B' → B''` without transport along equalities.

## Main definitions

* `TauCeti.ProjectiveLattice.IsRelQuotientBaseChange f e`: the linear equivalence `e` is the base
  change isomorphism of `Λ₀ ⧸ Λ` along `f`.

## Main results

* `TauCeti.ProjectiveLattice.exists_isRelQuotientBaseChange`: the base change isomorphism exists.
  For lattices with a Demazure filtration it is
  `TauCeti.ProjectiveLattice.DemazureSublattice.quotientAwayNatCastBaseChangeEquiv`.
* `TauCeti.ProjectiveLattice.IsRelQuotientBaseChange.eq`: it is unique.
* `TauCeti.ProjectiveLattice.map_baseChange_demazureChainEquiv_N`: the filtration of the base
  change of a chain is the base change of its filtration.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 7.10, Definition 8.4 and Proposition 8.6.
-/

public section

open Finset
open scoped TensorProduct

namespace TauCeti.ProjectiveLattice

variable {B B' : Type*} [CommRing B] [CommRing B'] [Algebra B B'] {f : B →+* B'}
variable {n : ℕ} {ι : Type*}
variable {Λ₀ Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
variable {Λ₀' Λ' :
  ProjectiveLattice B' (Localization.Away (n : B')) (ι → Localization.Away (n : B'))}

variable (f) in
/-- A linear equivalence `e` from `B' ⊗ (Λ₀ ⧸ Λ)` to `Λ₀' ⧸ Λ'` **is the base change isomorphism**
along `f : B →+* B'` if it carries `1 ⊗ [x]` to `[y]` whenever `y ∈ Λ₀'` is the image of `x ∈ Λ₀`
under the coordinatewise map `B[1/n]^ι → B'[1/n]^ι` induced by `f`. -/
def IsRelQuotientBaseChange (e : B' ⊗[B] RelQuotient Λ₀ Λ ≃ₗ[B'] RelQuotient Λ₀' Λ') : Prop :=
  ∀ (x : Λ₀.toSubmodule) (y : Λ₀'.toSubmodule),
    (y : ι → _) = (Localization.awayNatCastMap n f).compLeft ι (x : ι → Localization.Away (n : B)) →
      e (1 ⊗ₜ Submodule.Quotient.mk x) = Submodule.Quotient.mk y

/-- The characterization of the base change isomorphism by its values on the elements `1 ⊗ [x]`. -/
theorem isRelQuotientBaseChange_iff {e : B' ⊗[B] RelQuotient Λ₀ Λ ≃ₗ[B'] RelQuotient Λ₀' Λ'} :
    IsRelQuotientBaseChange f e ↔ ∀ (x : Λ₀.toSubmodule) (y : Λ₀'.toSubmodule),
      (y : ι → _) = (Localization.awayNatCastMap n f).compLeft ι
        (x : ι → Localization.Away (n : B)) →
        e (1 ⊗ₜ Submodule.Quotient.mk x) = Submodule.Quotient.mk y :=
  Iff.rfl

variable [Finite ι] [FaithfulSMul B' (Localization.Away (n : B'))]

/-- **The quotient of two lattices commutes with base change.** If `Λ ⊆ Λ₀`, and `Λ₀'` and `Λ'` are
the base changes of `Λ₀` and `Λ` along `f : B →+* B'`, then `B' ⊗ (Λ₀ ⧸ Λ)` is isomorphic to
`Λ₀' ⧸ Λ'` by the coordinatewise map. -/
theorem exists_isRelQuotientBaseChange (halg : algebraMap B B' = f) (h : Λ ≤ Λ₀)
    (h₀ : Λ₀.awayNatCastBaseChange f = Λ₀') (h₁ : Λ.awayNatCastBaseChange f = Λ') :
    ∃ e : B' ⊗[B] RelQuotient Λ₀ Λ ≃ₗ[B'] RelQuotient Λ₀' Λ', IsRelQuotientBaseChange f e := by
  subst h₀ h₁
  obtain rfl : ‹Algebra B B'› = f.toAlgebra := Algebra.algebra_ext _ _ (RingHom.congr_fun halg)
  refine ⟨relQuotientAwayNatCastBaseChangeEquiv f h, fun x y hxy ↦ ?_⟩
  rw [relQuotientAwayNatCastBaseChangeEquiv_tmul_mk]
  exact congrArg _ (Subtype.ext ((one_smul _ _).trans hxy.symm))

omit [Algebra B B'] in
/-- The base change isomorphism of the quotient by a lattice with a Demazure filtration is given by
the coordinatewise map. -/
theorem DemazureSublattice.isRelQuotientBaseChange_quotientAwayNatCastBaseChangeEquiv {κ : Type*}
    [Fintype κ] {μ : κ → ℕ} (f : B →+* B') (h : Λ₀.awayNatCastBaseChange f = Λ₀')
    (x : DemazureSublattice (Ideal.span {(n : B)}) μ Λ₀)
    {x' : DemazureSublattice (Ideal.span {(n : B')}) μ Λ₀'}
    (hx : x.awayNatCastBaseChange f h = x') :
    letI := f.toAlgebra
    IsRelQuotientBaseChange f (x.quotientAwayNatCastBaseChangeEquiv f h hx) :=
  letI := f.toAlgebra
  isRelQuotientBaseChange_iff.mpr fun v _ hw ↦
    (x.quotientAwayNatCastBaseChangeEquiv_tmul_mk f h hx 1 v).trans
      (congrArg _ (Subtype.ext ((one_smul _ _).trans hw.symm)))

/-- The base change isomorphism is unique, if the images of the elements of `Λ₀` lie in `Λ₀'`. -/
theorem IsRelQuotientBaseChange.eq
    {e e' : B' ⊗[B] RelQuotient Λ₀ Λ ≃ₗ[B'] RelQuotient Λ₀' Λ'}
    (he : IsRelQuotientBaseChange f e) (he' : IsRelQuotientBaseChange f e')
    (h₀ : Λ₀.awayNatCastBaseChange f ≤ Λ₀') : e = e' := by
  refine LinearEquiv.toLinearMap_injective ?_
  ext x
  exact (he x ⟨_, h₀ (compLeft_mem_awayNatCastBaseChange _ x.property)⟩ rfl).trans
    (he' x _ rfl).symm

/-- **The correspondence of chains and filtrations commutes with base change.** Let `c` be a
Demazure chain from `Λ₀` to `Λ` for an element `π` invertible in `B[1/n]`, and let its base change
`c'` along `f : B →+* B'` be a Demazure chain for an element `π'` invertible in `B'[1/n]`. The steps
of the filtration of `Λ₀' ⧸ Λ'` given by `c'` are the base changes of those of the filtration of
`Λ₀ ⧸ Λ` given by `c`. -/
theorem map_baseChange_demazureChainEquiv_N {κ : Type*} [Fintype κ] {μ : κ → ℕ} {π : B} {π' : B'}
    (hπ : IsUnit (algebraMap B (Localization.Away (n : B)) π))
    (hπ' : IsUnit (algebraMap B' (Localization.Away (n : B')) π')) (h : Λ ≤ Λ₀) (h' : Λ' ≤ Λ₀')
    {e : B' ⊗[B] RelQuotient Λ₀ Λ ≃ₗ[B'] RelQuotient Λ₀' Λ'}
    (he : IsRelQuotientBaseChange f e)
    (c : {c : ℕ → ProjectiveLattice B _ _ //
      c 0 = Λ₀ ∧ IsDemazureChain π μ c ∧ c (univ.sup μ) = Λ})
    (c' : {c : ℕ → ProjectiveLattice B' _ _ //
      c 0 = Λ₀' ∧ IsDemazureChain π' μ c ∧ c (univ.sup μ) = Λ'})
    (hc : ∀ i, (c.val i).awayNatCastBaseChange f = c'.val i) (i : ℕ) :
    (((demazureChainEquiv hπ μ h c).N i).baseChange B').map e.toLinearMap =
      (demazureChainEquiv hπ' μ h' c').N i := by
  have hle (i) : c.val i ≤ Λ₀ := (c.property.2.1.antitone i.zero_le).trans c.property.1.le
  have hle' (i) : c'.val i ≤ Λ₀' := (c'.property.2.1.antitone i.zero_le).trans c'.property.1.le
  -- The image of `x ∈ c i` lies in `c' i`.
  have hmem {x} (hx : x ∈ c.val i) :
      (Localization.awayNatCastMap n f).compLeft ι x ∈ c'.val i :=
    hc i ▸ compLeft_mem_awayNatCastBaseChange _ hx
  refine le_antisymm ?_ fun y hy ↦ ?_
  · rw [Submodule.map_le_iff_le_comap, Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hx := hmem ((mk_mem_demazureChainEquiv_N_iff _ h c i x).1 hy)
    rw [SetLike.mem_coe, Submodule.mem_comap]
    exact (he x ⟨_, hle' i hx⟩ rfl).symm ▸ (mk_mem_demazureChainEquiv_N_iff _ h' c' i _).2 hx
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [mk_mem_demazureChainEquiv_N_iff] at hy
    -- The lattice `c' i` is spanned by the images of the elements of `c i`.
    have hspan : (c'.val i).toSubmodule ≤ (Submodule.comap (Submodule.mkQ _)
        ((((demazureChainEquiv hπ μ h c).N i).baseChange B').map e.toLinearMap)).map
          Λ₀'.toSubmodule.subtype := by
      rw [← hc i]
      exact (toSubmodule_awayNatCastBaseChange_le_iff _).2 fun v hv ↦
        ⟨⟨_, hle' i (hmem hv)⟩, ⟨1 ⊗ₜ Submodule.Quotient.mk ⟨v, hle i hv⟩,
          Submodule.tmul_mem_baseChange_of_mem 1 ((mk_mem_demazureChainEquiv_N_iff _ h c i _).2 hv),
          he _ _ rfl⟩, rfl⟩
    obtain ⟨y', hy', hyy'⟩ := hspan hy
    exact Subtype.ext hyy' ▸ hy'

end TauCeti.ProjectiveLattice
