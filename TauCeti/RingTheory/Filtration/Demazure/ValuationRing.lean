/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.Filtration.Demazure.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Filtration.BaseChange.Detection
import TauCeti.RingTheory.Grassmannian.ProductRing

/-!
# Extending Demazure filtrations over products of valuation rings

Let `I` be a finitely generated ideal of a commutative ring `A` such that `A ⧸ I` is the product of
a family of valuation rings `V i`, possibly infinite. Let `B i` be `A`-algebras for which
`B i ⊗[A] I → B i ⊗[A] A` is injective and `B i ⧸ I B i` is the field of fractions of `V i`. For
instance, `A` is the ring of Witt vectors of a product of perfect valuation rings of characteristic
`p`, `I = (p)`, and `B i` is the ring of Witt vectors of the fraction field of the `i`-th factor.

Let `M` be a finite `A`-module for which `M → ∏ i, B i ⊗[A] M` is injective. This file shows that a
family of Demazure filtrations of the same type `μ` on the `B i ⊗[A] M` extends uniquely to a
Demazure filtration of type `μ` on `M`. This is the valuative criterion of properness for the
Demazure schemes of Bhatt and Scholze (Proposition 7.11), in the form for products of valuation
rings.

The filtration on `M` is built one step at a time. The first step is a point of a Grassmannian of
`M ⧸ I • M` over `A ⧸ I`, which extends by
`Module.Grassmannian.existsUnique_forall_baseChange_eq_of_valuationRing`. The other steps form a
filtration of a shorter type on the kernel of `M → M ⧸ N 1`, which inherits the hypotheses on `M`.

## Main results

* `Ideal.DemazureFiltration.existsUnique_forall_baseChange_eq`: Demazure filtrations over the `B i`
  extend uniquely to `A`.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), §7, especially 7.10–7.13.
-/

public section

open Finset Function Module TensorProduct
open scoped Module.Grassmannian

universe w

namespace Ideal.DemazureFiltration

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  [Module.Finite A M] {ι : Type*} [Fintype ι] {μ : ι → ℕ} {κ : Type*} {V B : κ → Type w}
  [∀ i, CommRing (V i)] [∀ i, IsDomain (V i)] [∀ i, ValuationRing (V i)] [∀ i, CommRing (B i)]
  [∀ i, Algebra A (B i)]

section Algebra

variable [∀ i, Algebra (A ⧸ I) (V i)]
  [∀ i, Algebra (V i) (B i ⧸ I.map (algebraMap A (B i)))]
  [∀ i, IsScalarTower (A ⧸ I) (V i) (B i ⧸ I.map (algebraMap A (B i)))]
  [∀ i, IsFractionRing (V i) (B i ⧸ I.map (algebraMap A (B i)))]

/-- The kernel of a point of the Grassmannian of `M ⧸ I • M` is finitely generated, if `I` is. -/
private theorem fg_comapMkQ {k : ℕ} (hfg : I.FG)
    (x : G(k, M ⧸ I • (⊤ : Submodule A M); A ⧸ I)) : x.comapMkQ.FG := by
  have : Module.Finite (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) := .of_restrictScalars_finite A _ _
  refine Submodule.fg_of_fg_map_of_fg_inf_ker (I • (⊤ : Submodule A M)).mkQ ?_ ?_
  · rw [x.map_mkQ_comapMkQ]
    exact x.fg_toSubmodule.restrictScalars_of_surjective Ideal.Quotient.mk_surjective
  · rw [Submodule.ker_mkQ, inf_eq_right.2 x.smul_top_le_comapMkQ]
    exact Submodule.FG.smul hfg Module.Finite.fg_top

/-- The first steps of Demazure filtrations over the `B i` extend to a point of the Grassmannian of
`M ⧸ I • M` over `A ⧸ I`. -/
private theorem exists_forall_reductionEquiv_eq
    (hV : Bijective (RingHom.pi fun i ↦ algebraMap (A ⧸ I) (V i)))
    (F : ∀ i, (I.map (algebraMap A (B i))).DemazureFiltration μ (B i ⊗[A] M)) :
    ∃ x : G(#{j | 0 < μ j}, M ⧸ I • (⊤ : Submodule A M); A ⧸ I),
      ∀ i, Grassmannian.reductionEquiv _ (F i).toGrassmannian = x.reductionBaseChange (B i) := by
  have : Module.Finite (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) := .of_restrictScalars_finite A _ _
  have h := I.isBaseChange_mkQ_smul_top M
  obtain ⟨x, hx, -⟩ := Grassmannian.existsUnique_forall_baseChange_eq_of_valuationRing hV fun i ↦
    (h.grassmannianEquiv _).symm (Grassmannian.reductionEquiv _ (F i).toGrassmannian)
  refine ⟨x, fun i ↦ (Grassmannian.eq_of_le ?_).symm⟩
  rw [Grassmannian.toSubmodule_reductionBaseChange, Submodule.span_le]
  rintro _ ⟨m, hm, rfl⟩
  rw [(Equiv.symm_apply_eq _).1 (hx i).symm, IsBaseChange.toSubmodule_grassmannianEquiv]
  exact ⟨1 ⊗ₜ Submodule.Quotient.mk m, by
    rw [Grassmannian.toSubmodule_baseChange]
    exact Submodule.tmul_mem_baseChange_of_mem 1 (Grassmannian.mem_comapMkQ.1 hm),
    h.cancelBaseChange_tmul _ 1 m⟩

/-- The existence part of `Ideal.DemazureFiltration.existsUnique_forall_baseChange_eq`, by induction
on a bound for the parts of `μ`. -/
private theorem exists_forall_baseChange_eq (hfg : I.FG)
    (hV : Bijective (RingHom.pi fun i ↦ algebraMap (A ⧸ I) (V i)))
    (hI : ∀ i, Injective (I.subtype.lTensor (B i)))
    (hM : ∀ x : M, (∀ i, (1 : B i) ⊗ₜ[A] x = 0) → x = 0)
    (F : ∀ i, (I.map (algebraMap A (B i))).DemazureFiltration μ (B i ⊗[A] M)) :
    ∃ G : I.DemazureFiltration μ M, ∀ i, G.baseChange (B i) (hI i) = F i := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ j, μ j ≤ n := ⟨univ.sup μ, fun j ↦ le_sup (mem_univ j)⟩
  induction n generalizing M μ with
  | zero =>
    have hμ (j : ι) : μ j = 0 := Nat.le_zero.1 (hn j)
    have (i : κ) : Subsingleton (B i ⊗[A] M) := (F i).subsingleton_of_forall_eq_zero hμ
    have : Subsingleton M := subsingleton_of_forall_eq 0 fun x ↦ hM x fun i ↦ Subsingleton.elim _ _
    obtain ⟨G⟩ : Nonempty (I.DemazureFiltration μ M) :=
      (nonempty_iff_of_forall_le_one fun j ↦ (hμ j).trans_le zero_le_one).2
        ⟨Subsingleton.elim _ _, inferInstance, inferInstance, fun 𝔭 ↦ by simp [hμ]⟩
    exact ⟨G, fun i ↦ ext fun j ↦ Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := exists_forall_reductionEquiv_eq hV F
    have : Module.Finite A x.comapMkQ := .of_fg (fg_comapMkQ hfg x)
    -- The steps after the first one extend by induction.
    obtain ⟨G, hG⟩ := ih (M := x.comapMkQ) (μ := μ - 1) (fun y hy ↦ Subtype.ext <|
        hM y fun i ↦ by simpa using congrArg (x.comapMkQ.subtype.lTensor (B i)) (hy i))
      (fun i ↦ fiberBaseChangeEquiv x (hI i) ⟨F i, hx i⟩) fun j ↦ by simpa using hn j
    refine ⟨cons x G, fun i ↦ ext fun j ↦ ?_⟩
    cases j with
    | zero => rw [N_zero, N_zero]
    | succ j =>
      rw [baseChange_N, cons_N_succ, Submodule.baseChange_map, ← baseChange_N G (hI i), hG,
        map_fiberBaseChangeEquiv_N]

/-- `Ideal.DemazureFiltration.existsUnique_forall_baseChange_eq`, with algebra structures in place
of isomorphisms. -/
private theorem existsUnique_forall_baseChange_eq_of_algebra (hfg : I.FG)
    (hV : Bijective (RingHom.pi fun i ↦ algebraMap (A ⧸ I) (V i)))
    (hI : ∀ i, Injective (I.subtype.lTensor (B i)))
    (hM : ∀ x : M, (∀ i, (1 : B i) ⊗ₜ[A] x = 0) → x = 0)
    (F : ∀ i, (I.map (algebraMap A (B i))).DemazureFiltration μ (B i ⊗[A] M)) :
    ∃! G : I.DemazureFiltration μ M, ∀ i, G.baseChange (B i) (hI i) = F i := by
  obtain ⟨G, hG⟩ := exists_forall_baseChange_eq hfg hV hI hM F
  refine ⟨G, hG, fun G' hG' ↦ ext fun j ↦ Submodule.ext fun x ↦ ?_⟩
  -- An element of `A` which lies in `I B i` for all `i` vanishes in `∏ i, V i`.
  have hB (a : A) (ha : ∀ i, algebraMap A (B i) a ∈ I.map (algebraMap A (B i))) : a ∈ I := by
    refine Ideal.Quotient.eq_zero_iff_mem.1 <|
      (injective_iff_map_eq_zero _).1 hV.1 _ (funext fun i ↦ (injective_iff_map_eq_zero _).1
        (IsFractionRing.injective (V i) (B i ⧸ I.map (algebraMap A (B i)))) _ ?_)
    rw [RingHom.pi_apply, ← IsScalarTower.algebraMap_apply, ← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A (B i),
      Ideal.Quotient.algebraMap_eq]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (ha i)
  have h (H : I.DemazureFiltration μ M) :=
    H.toFiltration.mem_N_iff_forall_one_tmul_mem_baseChange hI hB H.N_zero j
      (fun _ _ ↦ inferInstance) x
  rw [h, h]
  simp only [← baseChange_N _ (hI _), hG, hG']

end Algebra

/-- **Demazure filtrations extend uniquely over products of valuation rings.** Let `I` be a
finitely generated ideal of `A` such that `A ⧸ I` is the product of valuation rings `V i` with
fields of fractions `K i`, and let `B i` be `A`-algebras such that `B i ⊗[A] I → B i ⊗[A] A` is
injective and `B i ⧸ I B i` is `K i`, compatibly with `A ⧸ I → V i → K i`. Let `M` be a finite
`A`-module such that `x : M` is zero if `1 ⊗ x = 0` in `B i ⊗[A] M` for all `i`. Then every family
of Demazure filtrations of type `μ` on the `B i ⊗[A] M` comes from a unique Demazure filtration of
type `μ` on `M`. -/
theorem existsUnique_forall_baseChange_eq {K : κ → Type*} [∀ i, CommRing (K i)]
    [∀ i, Algebra (V i) (K i)] [∀ i, IsFractionRing (V i) (K i)] (hfg : I.FG)
    (e : A ⧸ I ≃+* ∀ i, V i) (e' : ∀ i, B i ⧸ I.map (algebraMap A (B i)) ≃+* K i)
    (he : ∀ i a, e' i (Ideal.Quotient.mk _ (algebraMap A (B i) a)) =
      algebraMap (V i) (K i) (e (Ideal.Quotient.mk I a) i))
    (hI : ∀ i, Injective (I.subtype.lTensor (B i)))
    (hM : ∀ x : M, (∀ i, (1 : B i) ⊗ₜ[A] x = 0) → x = 0)
    (F : ∀ i, (I.map (algebraMap A (B i))).DemazureFiltration μ (B i ⊗[A] M)) :
    ∃! G : I.DemazureFiltration μ M, ∀ i, G.baseChange (B i) (hI i) = F i := by
  let (i : κ) : Algebra (A ⧸ I) (V i) := ((Pi.evalRingHom V i).comp e.toRingHom).toAlgebra
  let (i : κ) : Algebra (V i) (B i ⧸ I.map (algebraMap A (B i))) :=
    ((e' i).symm.toRingHom.comp (algebraMap (V i) (K i))).toAlgebra
  have (i : κ) : IsScalarTower (A ⧸ I) (V i) (B i ⧸ I.map (algebraMap A (B i))) :=
    .of_algebraMap_eq fun a ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply A,
        IsScalarTower.algebraMap_apply A (B i), Ideal.Quotient.algebraMap_eq,
        RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra]
      exact (e' i).eq_symm_apply.2 (he i a)
  have (i : κ) : IsFractionRing (V i) (B i ⧸ I.map (algebraMap A (B i))) :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors (V i))
      (AlgEquiv.ofCommutes (e' i).symm fun _ ↦ by
        rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, RingEquiv.coe_toRingHom])
  -- By the choice of the algebra structures, `A ⧸ I → ∏ i, V i` is the map `e`.
  have hV : Bijective (RingHom.pi fun i ↦ algebraMap (A ⧸ I) (V i)) := e.bijective
  exact existsUnique_forall_baseChange_eq_of_algebra hfg hV hI hM F

end Ideal.DemazureFiltration
