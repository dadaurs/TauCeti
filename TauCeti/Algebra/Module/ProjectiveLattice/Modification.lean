/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.Algebra.Module.ProjectiveLattice.Quotient
import TauCeti.Algebra.Module.PseudoCoherent.RegularElement
import TauCeti.LinearAlgebra.TensorProduct.Subquotient

/-!
# Elementary modifications of lattices

Let `B` be a commutative ring with an element `π`, let `K` be a commutative `B`-algebra and let `Λ`
be a finite projective lattice in a `K`-module `V` (`TauCeti.ProjectiveLattice`). An *elementary
modification* of `Λ` of rank `r` is a lattice `Λ'` with `π Λ ⊆ Λ' ⊆ Λ` for which `Λ ⧸ Λ'` is finite
projective of rank `r` over `B ⧸ (π)` (`TauCeti.ProjectiveLattice.IsModification`).

If `π` is invertible in `K`, the elementary modifications of `Λ` correspond to the quotients of
`Λ ⧸ π Λ` that are projective of rank `r` over `B ⧸ (π)`: every submodule `P` with `π Λ ⊆ P ⊆ Λ` for
which `Λ ⧸ P` is projective over `B ⧸ (π)` is a lattice.

For the Witt vectors `B = W(A)` of a perfect ring `A` of characteristic `p`, `π = p` and
`K = W(A)[1/p]`, chains of elementary modifications are the points of the Demazure resolutions of
the Witt vector affine Grassmannian. Elementary modifications are stable under base change along
`W(A) → W(A')`, although this map need not be flat.

## Main definitions

* `TauCeti.ProjectiveLattice.IsModification π r Λ Λ'`: the lattice `Λ'` is an elementary
  modification of `Λ` of rank `r`.

## Main results

* `TauCeti.ProjectiveLattice.isModification_zero_iff`: the only modification of rank `0` of `Λ` is
  `Λ` itself.
* `TauCeti.ProjectiveLattice.exists_isModification_toSubmodule_eq`: submodules between `π Λ` and `Λ`
  with projective quotient of rank `r` are modifications of `Λ`.
* `TauCeti.ProjectiveLattice.IsModification.awayNatCastBaseChange`: base change of modifications of
  lattices in `B[1/n]^ι`.

## References

* [BS17] B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent.
  Math. 209 (2017), Lemma 7.8 and the proof of Proposition 8.6.
-/

public section

open Module TauCeti.Module
open scoped TensorProduct

namespace TauCeti.ProjectiveLattice

variable {B K V : Type*} [CommRing B] [CommRing K] [Algebra B K]
variable [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower B K V]

/-- The lattice `Λ'` is an **elementary modification of `Λ` of rank `r`** for the element `π` of
`B`: it satisfies `π Λ ⊆ Λ' ⊆ Λ`, and `Λ ⧸ Λ'` is finite projective of rank `r` over `B ⧸ (π)`. As
`π` kills the quotient `Λ ⧸ Λ'`, it is equal to its base change to `B ⧸ (π)`, for which the last
condition is stated. -/
structure IsModification (π : B) (r : ℕ) (Λ Λ' : ProjectiveLattice B K V) : Prop where
  /-- A modification of `Λ` is contained in `Λ`. -/
  le : Λ' ≤ Λ
  /-- A modification of `Λ` contains `π Λ`. -/
  smul_mem : ∀ v ∈ Λ, π • v ∈ Λ'
  /-- The quotient is projective over `B ⧸ (π)`. -/
  projective : Module.Projective (B ⧸ Ideal.span {π}) ((B ⧸ Ideal.span {π}) ⊗[B] RelQuotient Λ Λ')
  /-- The quotient has rank `r` at every prime of `B ⧸ (π)`. -/
  rank : ∀ q, rankAtStalk (R := B ⧸ Ideal.span {π})
    ((B ⧸ Ideal.span {π}) ⊗[B] RelQuotient Λ Λ') q = r

variable {π : B} {r : ℕ} {Λ Λ' : ProjectiveLattice B K V}

/-- If `π Λ ⊆ P ⊆ Λ`, then `Λ ⧸ P` is equal to its base change to `B ⧸ (π)`. -/
private theorem mk_one_bijective {P : Submodule B V} (h : ∀ v ∈ Λ, π • v ∈ P) :
    Function.Bijective (TensorProduct.mk B (B ⧸ Ideal.span {π})
      (Λ.toSubmodule ⧸ P.comap Λ.toSubmodule.subtype) 1) :=
  Submodule.mk_one_subquotient_bijective <| by
    rw [Submodule.ideal_span_singleton_smul]
    rintro _ ⟨v, hv, rfl⟩
    exact h v hv

/-- **Modifications of rank zero are trivial.** -/
@[simp]
theorem isModification_zero_iff : IsModification π 0 Λ Λ' ↔ Λ' = Λ := by
  refine ⟨fun h ↦ le_antisymm h.le ?_, ?_⟩
  · have := h.projective
    have : Subsingleton ((B ⧸ Ideal.span {π}) ⊗[B] RelQuotient Λ Λ') :=
      rankAtStalk_eq_zero_iff_subsingleton.mp (funext h.rank)
    exact subsingleton_relQuotient_iff.mp (mk_one_bijective h.smul_mem).injective.subsingleton
  · rintro rfl
    have : Subsingleton (RelQuotient Λ' Λ') := subsingleton_relQuotient_iff.mpr le_rfl
    exact ⟨le_rfl, fun v hv ↦ SMulMemClass.smul_mem π hv, inferInstance, fun q ↦ by simp⟩

/-- **Submodules between `π Λ` and `Λ` are modifications.** Let `π` be invertible in `K`, let `Λ` be
a lattice in `V` and `P` a submodule with `π Λ ⊆ P ⊆ Λ`. If `Λ ⧸ P` is projective of rank `r` over
`B ⧸ (π)`, then `P` is a lattice, and a modification of `Λ` of rank `r`. For Witt vectors this is
the step in the proof of [BS17, Proposition 8.6] that uses Lemma 7.8 there: the kernel of a
projective quotient of `Λ ⧸ p Λ` is again a finite projective lattice. -/
theorem exists_isModification_toSubmodule_eq (hπ : IsUnit (algebraMap B K π)) {P : Submodule B V}
    (hP : P ≤ Λ.toSubmodule) (h : ∀ v ∈ Λ, π • v ∈ P)
    [hproj : Module.Projective (B ⧸ Ideal.span {π})
      ((B ⧸ Ideal.span {π}) ⊗[B] (Λ.toSubmodule ⧸ P.comap Λ.toSubmodule.subtype))]
    (hrank : ∀ q, rankAtStalk (R := B ⧸ Ideal.span {π})
      ((B ⧸ Ideal.span {π}) ⊗[B] (Λ.toSubmodule ⧸ P.comap Λ.toSubmodule.subtype)) q = r) :
    ∃ Λ' : ProjectiveLattice B K V, IsModification π r Λ Λ' ∧ Λ'.toSubmodule = P := by
  -- Multiplication by `π` is injective on `V`, so `Λ ⧸ P` has a resolution of length one.
  have hreg : IsSMulRegular Λ.toSubmodule π := fun x y hxy ↦ Subtype.ext <|
    hπ.smul_left_cancel.mp <| by simpa using congrArg Subtype.val hxy
  have hfpd := (IsFPD.of_projective (R := B) (M := Λ.toSubmodule)).quotient_span_singleton_tensor
    hreg (Submodule.mkQ_surjective (P.comap Λ.toSubmodule.subtype))
  replace hfpd := hfpd.of_equiv (.symm (.ofBijective _ (mk_one_bijective h)))
  rw [IsFPD.succ_iff_ker (Submodule.mkQ_surjective _), IsFPD.zero_iff, Submodule.ker_mkQ] at hfpd
  obtain ⟨_, _⟩ := hfpd
  let e := Submodule.comapSubtypeEquivOfLe hP
  refine ⟨⟨P, Module.Finite.iff_fg.mp (.equiv e), .of_equiv e, ?_⟩, ⟨hP, h, hproj, hrank⟩, rfl⟩
  -- The span of `P` contains `π Λ`, hence `Λ`.
  rw [eq_top_iff, ← Λ.span_eq_top, Submodule.span_le]
  intro v hv
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff_of_isUnit _ hπ, algebraMap_smul]
  exact Submodule.subset_span (h v hv)

section BaseChange

variable {B' : Type*} [CommRing B'] {n : ℕ} {ι : Type*} [Finite ι]
  [FaithfulSMul B' (Localization.Away (n : B'))]
  {Λ Λ' : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}

/-- **Modifications are stable under base change.** If `Λ'` is a modification of `Λ` of rank `r` for
`π`, its base change along `f : B →+* B'` is a modification of rank `r` for the image of `π`. No
flatness is needed. -/
theorem IsModification.awayNatCastBaseChange (h : IsModification π r Λ Λ') (f : B →+* B') {π' : B'}
    (hπ : f π = π') :
    IsModification π' r (Λ.awayNatCastBaseChange f) (Λ'.awayNatCastBaseChange f) := by
  subst hπ
  let := f.toAlgebra
  have := h.projective
  let : Algebra (B ⧸ Ideal.span {π}) (B' ⧸ Ideal.span {f π}) :=
    (Ideal.quotientMap _ f (by simp [Ideal.mem_comap])).toAlgebra
  have : IsScalarTower B (B ⧸ Ideal.span {π}) (B' ⧸ Ideal.span {f π}) :=
    .of_algebraMap_eq fun _ ↦ rfl
  -- The quotient of the base changes is the base change of the quotient.
  let e : (B' ⧸ Ideal.span {f π}) ⊗[B ⧸ Ideal.span {π}]
      ((B ⧸ Ideal.span {π}) ⊗[B] RelQuotient Λ Λ') ≃ₗ[B' ⧸ Ideal.span {f π}]
        (B' ⧸ Ideal.span {f π}) ⊗[B']
          RelQuotient (Λ.awayNatCastBaseChange f) (Λ'.awayNatCastBaseChange f) :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange _ _ _ _ _ ≪≫ₗ
      (TensorProduct.AlgebraTensorModule.cancelBaseChange B B' _ _ _).symm ≪≫ₗ
        (relQuotientAwayNatCastBaseChangeEquiv f h.le).baseChange B' _ _ _
  refine ⟨awayNatCastBaseChange_mono f h.le, fun v ↦ smul_mem_awayNatCastBaseChange f h.smul_mem,
    .of_equiv' e, fun q ↦ ?_⟩
  rw [← rankAtStalk_eq_of_equiv e, rankAtStalk_baseChange, h.rank]

end BaseChange

end TauCeti.ProjectiveLattice
