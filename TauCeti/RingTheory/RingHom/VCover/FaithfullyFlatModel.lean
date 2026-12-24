/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.RingTheory.RingHom.VCover
import TauCeti.RingTheory.Valuation.FppfModel
import TauCeti.RingTheory.Valuation.ValuationSubring.Compact

/-!
# Faithfully flat models of a v-cover of finite type

Let `A → B` be a v-cover of finite type and `K` a field that is an `A`-algebra. Every valuation
subring `V` of `K` containing the image of `A` is a test ring of the v-cover, so it has a local
fppf model: a finitely generated `A`-subalgebra `D` of `V` and a faithfully flat `D`-algebra `C` of
finite presentation with a homomorphism `B → C` over `A`
(`ValuationSubring.exists_subalgebra_fg_faithfullyFlat_finitePresentation`). The condition
`D ⊆ V` on `V` is open in the Zariski–Riemann space of `K` over `A`, which is quasi-compact
(`ValuationSubring.exists_finset_subtype_forall_exists_subset`), so finitely many models `D j`,
`C j` suffice for all `V`.

## Main results

* `RingHom.IsVCover.exists_fin_subalgebra_fg_faithfullyFlat_finitePresentation`: a v-cover of
  finite type has finitely many local fppf models over finitely generated subalgebras of a field,
  such that every valuation subring of the field containing the base contains one of these
  subalgebras.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), Section 2.
* D. Rydh, *Submersions and effective descent of étale morphisms*, Bull. Soc. Math. France 138
  (2010), Section 3.
-/

public section

universe u

namespace RingHom.IsVCover

/-- **Finitely many local fppf models refine a v-cover of finite type.** Let `A → B` be a v-cover
of finite type and `K` a field that is an `A`-algebra. Then there are finitely many finitely
generated `A`-subalgebras `D j` of `K`, each with a faithfully flat `D j`-algebra `C j` of finite
presentation and a homomorphism `B → C j` over `A`, such that every valuation subring of `K`
containing the image of `A` contains some `D j`. -/
theorem exists_fin_subalgebra_fg_faithfullyFlat_finitePresentation
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
    (hAB : (algebraMap A B).IsVCover) (K : Type u) [Field K] [Algebra A K] :
    ∃ (n : ℕ) (D : Fin n → Subalgebra A K) (C : Fin n → Type u) (_ : ∀ j, CommRing (C j))
      (_ : ∀ j, Algebra (D j) (C j)),
      (∀ j, (D j).FG) ∧ (∀ j, Module.FaithfullyFlat (D j) (C j)) ∧
      (∀ j, Algebra.FinitePresentation (D j) (C j)) ∧
      (∀ j, ∃ f : B →+* C j,
        f.comp (algebraMap A B) = (algebraMap (D j) (C j)).comp (algebraMap A (D j))) ∧
      ∀ V : ValuationSubring K, Set.range (algebraMap A K) ⊆ V → ∃ j, (D j : Set K) ⊆ V := by
  classical
  have key (V : ValuationSubring K) (hV : Set.range (algebraMap A K) ⊆ V) :
      ∃ (D : Subalgebra A K) (C : Type u) (_ : CommRing C) (_ : Algebra D C), D.FG ∧
        (∀ x ∈ D, x ∈ V) ∧ Module.FaithfullyFlat D C ∧ Algebra.FinitePresentation D C ∧
        ∃ f : B →+* C, f.comp (algebraMap A B) = (algebraMap D C).comp (algebraMap A D) := by
    have hV' (a : A) : algebraMap A K a ∈ V := hV ⟨a, rfl⟩
    obtain ⟨W, _, _, _, e, ψ, he, _, hψ⟩ :=
      (isVCover_iff _).1 hAB V ((algebraMap A K).codRestrict V hV')
    exact V.exists_subalgebra_fg_faithfullyFlat_finitePresentation hV' e he ψ hψ
  choose D C instC instA hD hDV hff hfp hf using key
  choose T hT using hD
  obtain ⟨t, -, ht⟩ :=
    ValuationSubring.exists_finset_subtype_forall_exists_subset (Set.range (algebraMap A K)) T
      fun V hV x hx ↦ hDV V hV x (hT V hV ▸ Algebra.subset_adjoin hx)
  let e := t.equivFin
  refine ⟨t.card, fun k ↦ D (e.symm k).val.val (e.symm k).val.property,
    fun k ↦ C (e.symm k).val.val (e.symm k).val.property, fun k ↦ instC _ _, fun k ↦ instA _ _,
    fun k ↦ ⟨_, hT _ _⟩, fun k ↦ hff _ _, fun k ↦ hfp _ _, fun k ↦ hf _ _, fun V hV ↦ ?_⟩
  obtain ⟨W, hW, hTV⟩ := ht V hV
  refine ⟨e ⟨W, hW⟩, fun x hx ↦ ?_⟩
  simp only [Equiv.symm_apply_apply, SetLike.mem_coe] at hx
  rw [← hT W.val W.property] at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hTV hx
  | algebraMap a => exact hV ⟨a, rfl⟩
  | add x y _ _ hx hy => exact V.add_mem _ _ hx hy
  | mul x y _ _ hx hy => exact V.mul_mem _ _ hx hy

end RingHom.IsVCover
