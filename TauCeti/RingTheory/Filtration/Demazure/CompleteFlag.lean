/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.ModularLattice.CovByChain
public import TauCeti.RingTheory.Filtration.Demazure
import Mathlib.Order.Grade
import TauCeti.RingTheory.Ideal.Colon

/-!
# Complete flags

Let `I` be a maximal ideal of a commutative ring `A` and `M` an `A`-module of finite length which is
killed by a power of `I`. A Demazure filtration of `M` whose type has the only part `d` is a
*complete flag* `M = N 0 ⊇ N 1 ⊇ ⋯ ⊇ N d = 0`: all `d` graded pieces have length one. So it is a
saturated chain of length `d` from `M` to `0` in the lattice of submodules. Conversely, every such
chain is a complete flag, since the condition `I • N i ≤ N (i + 1)` is automatic.

Every Demazure filtration of `M` can be refined to a complete flag. The number of the step at which
the `i`-th step occurs in the flag is the colength `∑ j, min i (μ j)`, which depends only on the
type `μ`. Any two complete flags of `M` are connected by complete flags, such that each of them
differs from the next one in at most one step. This is proved for families of modules over different
rings, with changes at the same step for all members of the family.

These facts at the points of a ring are used to compare different Demazure filtrations of a module
over this ring.

## Main results

* `Ideal.DemazureFiltration.isCovByChain`, `Ideal.DemazureFiltration.exists_of_isCovByChain`:
  complete flags and saturated chains of submodules.
* `Ideal.DemazureFiltration.exists_completeFlag_forall_N_eq`: refinement by a complete flag.
* `Ideal.DemazureFiltration.reflTransGen_completeFlag`: families of complete flags are connected by
  changes of one step.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), §7, for Demazure filtrations.
-/

public section

open Finset OrderDual TauCeti

namespace Ideal.DemazureFiltration

variable {A : Type*} [CommRing A] {I : Ideal A} [I.IsMaximal] {M : Type*} [AddCommGroup M]
  [Module A M] {ι : Type*} [Fintype ι] {μ : ι → ℕ} {n d : ℕ}

/-- For a maximal ideal `I`, the steps of a complete flag, that is, of a Demazure filtration whose
type has the only part `d`, are a saturated chain of submodules of length `d` from `M` to `0`. The
chain is decreasing, so it is a chain in the dual of the lattice of submodules. -/
theorem isCovByChain (F : I.DemazureFiltration (fun _ : Unit ↦ d) M) :
    IsCovByChain (fun k ↦ toDual (F.N k)) d (toDual ⊤) (toDual ⊥) where
  zero := by simp
  covBy k hk := toDual_covBy_toDual_iff.2 <| (covBy_iff_quot_is_simple (F.mono k)).2 <|
    Module.length_eq_one_iff.1 <| by simp [F.length_gr, hk]
  eq_of_le k hk := by rw [F.N_eq_bot_of_forall_le k fun _ ↦ hk]

/-- Let `I` be a maximal ideal and `M` a module killed by a power of `I`. Every decreasing saturated
chain of submodules of `M`, of length `d` from `M` to `0`, is a complete flag. -/
theorem exists_of_isCovByChain (hI : I ^ n • (⊤ : Submodule A M) = ⊥) {f : ℕ → (Submodule A M)ᵒᵈ}
    (hf : IsCovByChain f d (toDual ⊤) (toDual ⊥)) :
    ∃ F : I.DemazureFiltration (fun _ : Unit ↦ d) M, ∀ k, F.N k = ofDual (f k) := by
  have hbot (k : ℕ) (hk : d ≤ k) : ofDual (f k) = ⊥ := by rw [hf.eq_of_le k hk, ofDual_toDual]
  have hle (k : ℕ) : ofDual (f (k + 1)) ≤ ofDual (f k) := hf.monotone k.le_succ
  have hsimple (k : ℕ) (hk : k < d) := (covBy_iff_quot_is_simple (hle k)).1 (hf.covBy k hk).ofDual
  let F : I.Filtration M := ⟨fun k ↦ ofDual (f k), hle, fun k ↦ by
    obtain hk | hk := lt_or_ge k d
    · -- The annihilator of the simple graded piece is a prime ideal which contains `I ^ n`.
      have := hsimple k hk
      have h : I ≤ Module.annihilator A
          (↥(ofDual (f k)) ⧸ (ofDual (f (k + 1))).comap (ofDual (f k)).subtype) :=
        IsSimpleModule.annihilator_isMaximal.isPrime.le_of_pow_le (n := n) <|
          Submodule.le_annihilator_quotient_iff.2 <| Submodule.smul_le.2 fun r hr x _ ↦ by
            have hx : r • (x : M) = 0 := by
              simpa [hI] using Submodule.smul_mem_smul hr (Submodule.mem_top (x := (x : M)))
            simp [hx]
      exact Submodule.smul_le.2 fun r hr x hx ↦
        Submodule.mem_annihilator_quotient_iff.1 (h hr) ⟨x, hx⟩
    · simp [hbot k hk]⟩
  refine ⟨ofLength F (by simp [F, hf.zero]) (fun k hk ↦ hbot k (hk ())) fun k ↦ ?_,
    fun k ↦ by simp [F]⟩
  obtain hk | hk := lt_or_ge k d
  · have : Module.length A (↥(F.N k) ⧸ (F.N (k + 1)).comap (F.N k).subtype) = 1 :=
      Module.length_eq_one_iff.2 (hsimple k hk)
    simpa [hk] using this
  · have : Subsingleton (F.N k) := Submodule.subsingleton_iff_eq_bot.2 (hbot k hk)
    simp [hk.not_gt]

/-- **Refinement by complete flags.** Let `I` be a maximal ideal. For every Demazure filtration `F`
of type `μ` there is a complete flag which has the submodule `F.N i` as its step with the number
`∑ j, min i (μ j)`, the length of `M ⧸ F.N i`. -/
theorem exists_completeFlag_forall_N_eq (F : I.DemazureFiltration μ M) :
    ∃ G : I.DemazureFiltration (fun _ : Unit ↦ ∑ j, μ j) M,
      ∀ i, F.N i = G.N (∑ j, min i (μ j)) := by
  have hM : IsFiniteLength A M :=
    Module.length_ne_top_iff.1 (F.length_eq_sum.trans_ne (ENat.natCast_ne_top _))
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.1 hM
  -- A maximal chain of submodules which contains the steps of `F`.
  obtain ⟨s, hs⟩ := F.antitone.isChain_range.exists_subset_flag
  obtain ⟨a, h₀, n, hn, ha⟩ := exists_covBy_seq_of_wellFoundedLT_wellFoundedGT sᵒᵈ
  have hf : IsCovByChain (fun k ↦ toDual ((ofDual (a (min k n)) : s) : Submodule A M)) n
      (toDual ⊤) (toDual ⊥) := {
    zero := by simpa using (Flag.isMax_coe.2 h₀.ofDual).eq_top
    covBy k hk := by
      rw [min_eq_left hk.le, min_eq_left hk]
      exact (Flag.coe_covBy_coe.2 (ha k hk).ofDual).toDual
    eq_of_le k hk := by simpa [hk] using (Flag.isMin_coe.2 hn.ofDual).eq_bot }
  obtain ⟨G, hG⟩ := exists_of_isCovByChain
    (eq_bot_iff.2 ((F.pow_smul_top_le _).trans_eq F.N_sup_eq_bot)) hf
  obtain rfl : n = ∑ j, μ j := by
    simpa [← Nat.cast_sum] using G.length_eq_sum.symm.trans F.length_eq_sum
  refine ⟨G, fun i ↦ ?_⟩
  -- The two submodules belong to the maximal chain and have the same finite colength.
  have hlen : Order.coheight (F.N i) = Order.coheight (G.N (∑ j, min i (μ j))) := by
    rw [← Module.length_quotient, ← Module.length_quotient, F.length_quotient_N,
      G.length_quotient_N]
    simp [sum_le_sum fun j _ ↦ min_le_right i (μ j)]
  have hs' : G.N (∑ j, min i (μ j)) ∈ s := by
    rw [hG]
    exact (ofDual (a _) : s).property
  obtain h | h := s.le_or_le (hs ⟨i, rfl⟩) hs'
  · exact h.eq_of_not_lt fun h ↦ (Order.coheight_strictAnti h (Order.coheight_lt_top _)).ne' hlen
  · exact (h.eq_of_not_lt fun h ↦
      (Order.coheight_strictAnti h (Order.coheight_lt_top _)).ne hlen).symm

/-- **Families of complete flags are connected.** Let `I i` be maximal ideals of rings `A i`, and
let `F i` and `G i` be complete flags of modules `M i` over `A i`, all of the same length `d`. Then
the family `F` is connected with the family `G` by families of complete flags, each of which arises
from the previous one by a change of the `j`-th step, for some `j` which does not depend on `i`. -/
theorem reflTransGen_completeFlag {κ : Type*} {A : κ → Type*} [∀ i, CommRing (A i)]
    {I : ∀ i, Ideal (A i)} [∀ i, (I i).IsMaximal] {M : κ → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module (A i) (M i)]
    (F G : ∀ i, (I i).DemazureFiltration (fun _ : Unit ↦ d) (M i)) :
    Relation.ReflTransGen (fun F G ↦ ∃ j, ∀ i, ∀ k ≠ j, (F i).N k = (G i).N k) F G := by
  have hI (i : κ) : I i ^ d • (⊤ : Submodule (A i) (M i)) = ⊥ := eq_bot_iff.2 <|
    ((F i).pow_smul_top_le d).trans_eq ((F i).N_eq_bot_of_forall_le d fun _ ↦ le_rfl)
  choose φ hφ using fun i (f : {f : ℕ → (Submodule (A i) (M i))ᵒᵈ //
    IsCovByChain f d (toDual ⊤) (toDual ⊥)}) ↦ exists_of_isCovByChain (hI i) f.property
  have h (F : ∀ i, (I i).DemazureFiltration (fun _ : Unit ↦ d) (M i)) :
      (fun i ↦ φ i ⟨_, (F i).isCovByChain⟩) = F := funext fun i ↦ ext fun k ↦ hφ i _ k
  rw [← h F, ← h G]
  refine (IsCovByChain.reflTransGen _ _).lift (fun f i ↦ φ i (f i)) ?_
  rintro f g ⟨j, hj⟩
  exact ⟨j, fun i k hk ↦ by simp only [hφ, hj i k hk]⟩

end Ideal.DemazureFiltration
