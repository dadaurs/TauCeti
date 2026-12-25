import re
root='/home/user/TauCeti/TauCeti/'
# --- Detection of filtration steps
f=root+'RingTheory/Filtration/BaseChange/Detection.lean'
new='''/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.RingTheory.Filtration.AssociatedGraded
import TauCeti.Algebra.Module.Projective.Vanishing
import TauCeti.RingTheory.Filtration.BaseChange

/-!
# Detecting the steps of an `I`-filtration after base change

Let `I` be an ideal of a commutative ring `A`, and let `M = N 0 ⊇ N 1 ⊇ ⋯` be an `I`-filtration of
an `A`-module `M` whose graded pieces are projective over `A ⧸ I`. Let `B i` be a family of
`A`-algebras such that `B i ⊗[A] I → B i ⊗[A] A` is injective, that is, `Tor₁^A(B i, A ⧸ I) = 0`,
and such that the rings `B i ⧸ I B i` together detect the elements of `A ⧸ I`: an element of `A`
whose image lies in `I B i` for all `i` lies in `I`. This file shows that `x : M` lies in `N j` if
and only if `1 ⊗ x` lies in the `B i`-span `N j B i ⊆ B i ⊗[A] M` of `N j` for all `i`. For the
step `N j` only the graded pieces `N k / N (k + 1)` with `k < j` have to be projective.

So the steps of such a filtration are determined by their base changes to the `B i`. This compares
filtrations with different graded pieces: if a step of one filtration of `M` and a step of another
one have the same base change to every `B i`, they are equal. Neither the rings `B i` nor the
filtered module `M` are assumed to be flat.

## Main results

* `Ideal.Filtration.mem_N_iff_forall_one_tmul_mem_baseChange`: the steps are determined after base
  change to a family of algebras which detects the elements of `A ⧸ I`.
-/

public section

open Function TensorProduct

namespace Ideal.Filtration

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  (F : I.Filtration M)

/-- If `x ∈ N j` and `1 ⊗ x` lies in the `B`-span of `N (j + 1)`, the class of `x` in the `j`-th
graded piece vanishes after base change to `B`. -/
private theorem one_tmul_mk_eq_zero {B : Type*} [CommRing B] [Algebra A B]
    (hI : Injective (I.subtype.lTensor B)) (h₀ : F.N 0 = ⊤) {j : ℕ}
    (hgr : ∀ k < j, Module.Projective (A ⧸ I) ((A ⧸ I) ⊗[A] F.GradedPiece k)) {x : M}
    (hx : x ∈ F.N j) (hxB : (1 : B) ⊗ₜ[A] x ∈ (F.N (j + 1)).baseChange B) :
    (1 : B) ⊗ₜ[A] (Submodule.Quotient.mk ⟨x, hx⟩ : F.GradedPiece j) = 0 := by
  -- `1 ⊗ x` comes from `B ⊗ N (j + 1)`, first in `B ⊗ M` and then in `B ⊗ N j`.
  obtain ⟨z, hz⟩ := hxB
  have hz' : (Submodule.inclusion (F.mono j)).lTensor B z = 1 ⊗ₜ ⟨x, hx⟩ := by
    refine F.lTensor_subtype_N_injective hI h₀ j hgr ?_
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, Submodule.subtype_comp_inclusion,
      LinearMap.lTensor_tmul, Submodule.subtype_apply, ← hz, LinearMap.baseChange_eq_lTensor]
  have hcomp : Submodule.mkQ (Submodule.comap (F.N j).subtype (F.N (j + 1))) ∘ₗ
      Submodule.inclusion (F.mono j) = 0 :=
    LinearMap.ext fun y ↦ (F.gradedPiece_mk_eq_zero_iff _).2 y.property
  rw [← Submodule.mkQ_apply, ← LinearMap.lTensor_tmul, ← hz', ← LinearMap.comp_apply,
    ← LinearMap.lTensor_comp, hcomp, LinearMap.lTensor_zero, LinearMap.zero_apply]

/-- **The steps of a filtration are detected by base change.** Let `N` be an `I`-filtration with
`N 0 = M`, and let `j` be such that the graded pieces `N k / N (k + 1)` with `k < j` are projective
over `A ⧸ I`. Let `B i` be `A`-algebras for which `B i ⊗[A] I → B i ⊗[A] A` is injective. Suppose
that an element of `A` whose image lies in `I B i` for all `i` lies in `I`. Then `x ∈ N j` if and
only if `1 ⊗ x` lies in the `B i`-span of `N j` for all `i`. -/
theorem mem_N_iff_forall_one_tmul_mem_baseChange {ι : Type*} {B : ι → Type*} [∀ i, CommRing (B i)]
    [∀ i, Algebra A (B i)] (hI : ∀ i, Injective (I.subtype.lTensor (B i)))
    (hB : ∀ a : A, (∀ i, algebraMap A (B i) a ∈ I.map (algebraMap A (B i))) → a ∈ I)
    (h₀ : F.N 0 = ⊤) (j : ℕ)
    (hgr : ∀ k < j, Module.Projective (A ⧸ I) ((A ⧸ I) ⊗[A] F.GradedPiece k)) (x : M) :
    x ∈ F.N j ↔ ∀ i, (1 : B i) ⊗ₜ[A] x ∈ (F.N j).baseChange (B i) := by
  refine ⟨fun hx i ↦ Submodule.tmul_mem_baseChange_of_mem 1 hx, fun h ↦ ?_⟩
  induction j with
  | zero => simp [h₀]
  | succ j ih =>
    have hgr' (k) (hk : k < j) := hgr k (hk.trans j.lt_succ_self)
    have hx : x ∈ F.N j := ih hgr' fun i ↦ Submodule.baseChange_mono (B i) (F.mono j) (h i)
    have := hgr j j.lt_succ_self
    -- `I` kills the graded piece, so it is enough that the class of `x` vanishes over `A ⧸ I`.
    -- This can be tested over the rings `B i ⧸ I B i`.
    rw [← F.gradedPiece_mk_eq_zero_iff ⟨x, hx⟩, ← (quotTensorEquivQuotSMul _ I ≪≫ₗ
      Submodule.quotEquivOfEqBot _ (F.smul_top_gr_eq_bot j)).symm.map_eq_zero_iff]
    refine Module.Projective.eq_zero_of_forall_one_tmul_eq_zero (A := A ⧸ I)
      (L := fun i ↦ B i ⧸ I.map (algebraMap A (B i))) (fun a ha ↦ ?_) fun i ↦ ?_
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hB a fun i ↦ Ideal.Quotient.eq_zero_iff_mem.1 (ha i))
    · let q := Ideal.Quotient.mkₐ A (I.map (algebraMap A (B i)))
      have h0 := congrArg (q.toLinearMap.rTensor _) (F.one_tmul_mk_eq_zero (hI i) h₀ hgr' hx (h i))
      rw [map_zero, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at h0
      rw [← (AlgebraTensorModule.cancelBaseChange A (A ⧸ I) (A ⧸ I)
        (B i ⧸ I.map (algebraMap A (B i))) (F.GradedPiece j)).map_eq_zero_iff, ← h0]
      simp [← quotTensorEquivQuotSMul_symm_mk]

end Ideal.Filtration
'''
open(f,'w').write(new)
def sub(f,pairs):
    s=open(f).read()
    for a,b in pairs:
        assert s.count(a)==1,(f,a,s.count(a)); s=s.replace(a,b)
    open(f,'w').write(s)
f=root+'Algebra/Module/PseudoCoherent/IsogenyCokernel/Detection.lean'
s=open(f).read()
i=s.index("/-- If `s` is a nonzerodivisor of an `R`-algebra `S`"); j=s.index("/-- **Elements of isogeny")
open(f,'w').write(s[:i]+s[j:])
sub(f,[("For a single algebra `B`, the hypotheses on `s` say that `B` and the cokernel of `R → B` have no\n`s`-torsion.","For a single algebra `B` with `R → B` injective, the hypotheses on `s` say that `B` and the cokernel\nof `R → B` have no `s`-torsion."),
("import Mathlib.RingTheory.Flat.TorsionFree\n","import Mathlib.RingTheory.Regular.IsSMulRegular\n"),
("(isSMulRegular_pow_tensorProduct (hB i) n) ?_","(((hreg i).rTensor _).pow n) ?_"),
("(isSMulRegular_pow_tensorProduct (hB i) n ?_).symm","(((hreg i).rTensor _).pow n ?_).symm"),
("x = 0 := by\n","x = 0 := by\n  have hreg (i : ι) : IsSMulRegular (B i) s :=\n    (isSMulRegular_algebraMap_iff (B i)).1 (isSMulRegular_iff_mem_nonZeroDivisors.2 (hB i))\n")])
sub(root+'RingTheory/Filtration/Demazure/ValuationRing.lean',[
("H.N_zero j x","H.N_zero j\n      (fun _ _ ↦ inferInstance) x"),
("This is the valuative criterion of properness for the\nDemazure resolution of Bhatt and Scholze, in the form for products of valuation rings.",
"This is the valuative criterion of properness for the\nDemazure schemes of Bhatt and Scholze (Proposition 7.11), in the form for products of valuation\nrings.")])
sub(root+'RingTheory/WittVector/DemazureFiltration/ValuationRing.lean',[
("G.N_zero j x","G.N_zero j\n    (fun _ _ ↦ inferInstance) x"),
("(2017), §7, especially 7.10–7.13, and §3 for products of valuation rings.","(2017), §7, especially 7.10–7.13, and Lemma 6.2 for v-covers by products of valuation rings.")])
sub(root+'RingTheory/Grassmannian/ProductRing.lean',[
("(2017), §3 and §7, for the use of products of valuation rings.","(2017), Lemma 6.2, for v-covers by products of valuation rings.")])
