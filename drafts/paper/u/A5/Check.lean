/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Pencils of subspaces in an incidence locus

Let `C i` be a chain of subspaces of a finite-dimensional vector space `V` over a field `K` and
`a i` a family of natural numbers. The subspaces `F` of a fixed dimension with `dim (F ∩ C i) ≥ a i`
for all `i` form an incidence locus in a Grassmannian of `V`, an intersection of Schubert varieties
for one partial flag. This file shows that two points of the locus are joined by a chain of lines
inside it.

The *pencil* spanned by a subspace `H` and two vectors `x`, `y`, with `x ∉ H` and `y ∉ H + ⟨x⟩`, is
the family of subspaces `H + ⟨s x + t y⟩`, one for each point `(s : t)` of the projective line. It
joins `H + ⟨x⟩` to `H + ⟨y⟩`. For two subspaces `F` and `F'` in the locus, neither contained in the
other, `Submodule.exists_pencil_le_finrank_inf_baseChange` finds a pencil that starts at `F`, all of
whose members lie in the locus, over every extension of `K`, and whose member `H + ⟨y⟩` meets `F'`
in a strictly larger subspace than `F` does. Iterating this for `F` and `F'` of the same dimension,
one joins `F` to `F'` by finitely many pencils in the locus; so a function on the locus that is
constant along pencils is constant. The statement itself needs no finiteness of `V`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 8, for the application to Witt vector Schubert varieties.
-/

public section

open Module
open scoped TensorProduct

namespace Submodule

section DivisionRing

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Let `z ∈ D` be a vector of `A + ⟨x⟩` outside `A`. Then `A + ⟨x⟩` meets `D` in the subspace
spanned by `A ∩ D` and `z`. -/
private theorem sup_span_singleton_inf_eq {A D : Submodule K V} {x z : V}
    (hz : z ∈ A ⊔ K ∙ x) (hzA : z ∉ A) (hzD : z ∈ D) :
    (A ⊔ K ∙ x) ⊓ D = (A ⊓ D) ⊔ K ∙ z := by
  have h : A ⊔ K ∙ x = K ∙ z ⊔ A := by
    rw [sup_comm]
    refine (((wcovBy_span_singleton_sup x A).eq_or_eq le_sup_right ?_).resolve_left fun h ↦
      hzA (h.le (mem_sup_left (mem_span_singleton_self z)))).symm
    exact sup_le ((span_singleton_le_iff_mem _ _).mpr (sup_comm A _ ▸ hz)) le_sup_right
  rw [h, sup_inf_assoc_of_le _ ((span_singleton_le_iff_mem z D).mpr hzD), sup_comm]

end DivisionRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A combination `s x + t y` with coefficients in an extension of `K`, not both zero, does not lie
in the extension of `H` when `x` and `y` are linearly independent modulo `H`. -/
private theorem tmul_add_tmul_notMem_baseChange {L : Type*} [DivisionRing L] [Algebra K L]
    {H : Submodule K V} {x y : V} (hx : x ∉ H) (hy : y ∉ H ⊔ K ∙ x) {s t : L}
    (hst : (s, t) ≠ 0) : s ⊗ₜ[K] x + t ⊗ₜ[K] y ∉ H.baseChange L := by
  intro h
  have key (f : V →ₗ[K] K) (hf : H ≤ LinearMap.ker f) : s ⊗ₜ[K] f x + t ⊗ₜ[K] f y = 0 := by
    have hmem := baseChange_mono L hf h
    rw [← LinearMap.ker_baseChange_of_flat] at hmem
    simpa using hmem
  obtain ⟨g, hgy, hg⟩ := exists_le_ker_of_notMem hy
  obtain ⟨f, hfx, hf⟩ := exists_le_ker_of_notMem hx
  have hgx : g x = 0 := hg (mem_sup_right (mem_span_singleton_self x))
  have ht : t = 0 := by
    have := key g (le_sup_left.trans hg)
    simpa [hgx, hgy] using congrArg (TensorProduct.rid K L) this
  refine hst (Prod.ext ?_ ht)
  simpa [ht, hfx] using congrArg (TensorProduct.rid K L) (key f hf)

/-- Over an extension of `K`, adjoining a vector to `H` does not lower the dimension of the
intersection with `D`. -/
private theorem finrank_inf_le_finrank_baseChange_sup_span_singleton_inf {L : Type*}
    [DivisionRing L] [Algebra K L] (H D : Submodule K V) (w : L ⊗[K] V) :
    finrank K ↥(H ⊓ D) ≤ finrank L ↥((H.baseChange L ⊔ L ∙ w) ⊓ D.baseChange L) := by
  by_cases hfin : FiniteDimensional K ↥(H ⊓ D)
  swap
  · simp [Module.finrank_of_not_finite hfin]
  have : FiniteDimensional L ↥((H ⊓ D).baseChange L) :=
    Module.Finite.equiv (toBaseChange.toLinearEquiv L (H ⊓ D))
  rw [← Module.finrank_baseChange (R := L), (toBaseChange.toLinearEquiv L (H ⊓ D)).finrank_eq]
  by_cases h : (H.baseChange L ⊔ L ∙ w) ⊓ D.baseChange L ≤ H.baseChange L
  · rw [baseChange_inf_of_flat,
      le_antisymm (le_inf h inf_le_right) (inf_le_inf_right (D.baseChange L) le_sup_left)]
  · obtain ⟨z, ⟨hz, hzD⟩, hzH⟩ := not_le_iff_exists_mem_notMem.mp h
    rw [sup_span_singleton_inf_eq hz hzH hzD, ← baseChange_inf_of_flat]
    exact finrank_mono le_sup_left

/-- If `y ∈ D`, then every member of the pencil through `H + ⟨x⟩` and `H + ⟨y⟩`, over every extension
of `K`, meets `D` in dimension at least that of `(H + ⟨x⟩) ∩ D`. -/
private theorem finrank_sup_span_singleton_inf_le_finrank_baseChange {L : Type*} [DivisionRing L]
    [Algebra K L] {H D : Submodule K V} {x y : V} (hx : x ∉ H) (hy : y ∉ H ⊔ K ∙ x) (hyD : y ∈ D)
    {s t : L} (hst : (s, t) ≠ 0) :
    finrank K ↥((H ⊔ K ∙ x) ⊓ D) ≤
      finrank L ↥((H.baseChange L ⊔ L ∙ (s ⊗ₜ[K] x + t ⊗ₜ[K] y)) ⊓ D.baseChange L) := by
  by_cases h : (H ⊔ K ∙ x) ⊓ D ≤ H
  · rw [le_antisymm (le_inf h inf_le_right) (inf_le_inf_right D le_sup_left)]
    exact finrank_inf_le_finrank_baseChange_sup_span_singleton_inf H D _
  obtain ⟨z, ⟨hz, hzD⟩, hzH⟩ := not_le_iff_exists_mem_notMem.mp h
  by_cases hfin : FiniteDimensional K ↥(H ⊓ D)
  swap
  · rw [Module.finrank_of_not_finite fun _ ↦
      hfin (finiteDimensional_of_le (inf_le_inf_right D (le_sup_left (b := K ∙ x))))]
    exact Nat.zero_le _
  obtain ⟨h, hh, c, rfl⟩ := mem_sup_span_singleton.mp hz
  -- The vector `s (h + c x) + c t y` of the member of the pencil lies in `D`, not in `H`.
  have hw : s ⊗ₜ[K] (h + c • x) + t ⊗ₜ[K] (c • y) =
      s ⊗ₜ[K] h + algebraMap K L c • (s ⊗ₜ[K] x + t ⊗ₜ[K] y) := by
    simp only [TensorProduct.tmul_add, TensorProduct.tmul_smul, algebraMap_smul, smul_add,
      add_assoc]
  have hwG : s ⊗ₜ[K] (h + c • x) + t ⊗ₜ[K] (c • y) ∈
      H.baseChange L ⊔ L ∙ (s ⊗ₜ[K] x + t ⊗ₜ[K] y) :=
    mem_sup_span_singleton.mpr ⟨_, tmul_mem_baseChange_of_mem s hh, _, hw.symm⟩
  have hwH : s ⊗ₜ[K] (h + c • x) + t ⊗ₜ[K] (c • y) ∉ H.baseChange L := by
    have hc : algebraMap K L c ≠ 0 := fun hc ↦
      hzH (by simpa [(map_eq_zero _).mp hc] using hh)
    rw [hw, Submodule.add_mem_iff_right _ (tmul_mem_baseChange_of_mem s hh), smul_mem_iff _ hc]
    exact tmul_add_tmul_notMem_baseChange hx hy hst
  have hwD : s ⊗ₜ[K] (h + c • x) + t ⊗ₜ[K] (c • y) ∈ D.baseChange L :=
    add_mem (tmul_mem_baseChange_of_mem s hzD) (tmul_mem_baseChange_of_mem t (D.smul_mem c hyD))
  have : FiniteDimensional L ↥((H ⊓ D).baseChange L) :=
    Module.Finite.equiv (toBaseChange.toLinearEquiv L (H ⊓ D))
  rw [sup_span_singleton_inf_eq hz hzH hzD, sup_span_singleton_inf_eq hwG hwH hwD,
    ← baseChange_inf_of_flat, TauCeti.finrank_sup_span_singleton_eq_add_one (mt And.left hzH),
    TauCeti.finrank_sup_span_singleton_eq_add_one fun hmem ↦
      hwH (baseChange_mono L inf_le_left hmem),
    ← (toBaseChange.toLinearEquiv L (H ⊓ D)).finrank_eq, Module.finrank_baseChange]

/-- Let `F'` be a subspace with `dim (F' ∩ C i) ≥ a i` for a chain of subspaces `C i`, not contained
in a subspace `F`. Then some vector `y` of `F'` outside `F` lies in every `C i` with `a i ≠ 0` for
which `F' ∩ C i` is not contained in `F`. -/
private theorem exists_mem_notMem_forall_mem_or_inf_le {ι : Type*} {C : ι → Submodule K V}
    (hC : IsChain (· ≤ ·) (Set.range C)) {a : ι → ℕ} {F F' : Submodule K V} (hne : ¬ F' ≤ F)
    (hF' : ∀ i, a i ≤ finrank K ↥(F' ⊓ C i)) :
    ∃ y ∈ F', y ∉ F ∧ ∀ i, a i ≠ 0 → y ∈ C i ∨ F' ⊓ C i ≤ F := by
  by_cases h : ∃ i, a i ≠ 0 ∧ ¬ F' ⊓ C i ≤ F
  · obtain ⟨i, ⟨hai, hi⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
      (fun i ↦ a i ≠ 0 ∧ ¬ F' ⊓ C i ≤ F) (fun i ↦ finrank K ↥(F' ⊓ C i)) h
    obtain ⟨y, ⟨hyF', hyi⟩, hyF⟩ := not_le_iff_exists_mem_notMem.mp hi
    refine ⟨y, hyF', hyF, fun j haj ↦ or_iff_not_imp_right.mpr fun hj ↦ ?_⟩
    obtain hij | hji := hC.total ⟨i, rfl⟩ ⟨j, rfl⟩
    · exact hij hyi
    · have : FiniteDimensional K ↥(F' ⊓ C i) :=
        Module.finite_of_finrank_pos ((Nat.pos_of_ne_zero hai).trans_le (hF' i))
      have hle : F' ⊓ C j ≤ F' ⊓ C i := inf_le_inf_left F' hji
      have heq := eq_of_le_of_finrank_le hle (hmin ⟨haj, hj⟩ (finrank_mono hle))
      exact (heq.ge ⟨hyF', hyi⟩).2
  · push Not at h
    obtain ⟨y, hyF', hyF⟩ := not_le_iff_exists_mem_notMem.mp hne
    exact ⟨y, hyF', hyF, fun i hi ↦ .inr (h i hi)⟩

/-- **Pencils in an incidence locus.** Let `C i` be a chain of subspaces of `V`, and let `F` and
`F'` be subspaces, neither contained in the other, with `dim (F ∩ C i) ≥ a i` and
`dim (F' ∩ C i) ≥ a i` for all `i`. Then there are a hyperplane `H` of `F`, a vector `x` with
`F = H + ⟨x⟩` and a vector `y ∉ F` such that `H + ⟨y⟩` meets `F'` in a strictly larger subspace than
`F` does, and such that every member `H + ⟨s x + t y⟩` of the pencil, over every extension `L` of
`K`, still meets each `C i` in dimension at least `a i`. -/
theorem exists_pencil_le_finrank_inf_baseChange {ι : Type*} {C : ι → Submodule K V}
    (hC : IsChain (· ≤ ·) (Set.range C)) {a : ι → ℕ} {F F' : Submodule K V} (hFF' : ¬ F ≤ F')
    (hF'F : ¬ F' ≤ F) (hF : ∀ i, a i ≤ finrank K ↥(F ⊓ C i))
    (hF' : ∀ i, a i ≤ finrank K ↥(F' ⊓ C i)) :
    ∃ (H : Submodule K V) (x y : V), F = H ⊔ K ∙ x ∧ x ∉ H ∧ y ∉ F ∧
      F ⊓ F' < (H ⊔ K ∙ y) ⊓ F' ∧
      ∀ (L : Type*) [DivisionRing L] [Algebra K L] (s t : L), (s, t) ≠ 0 → ∀ i,
        a i ≤ finrank L ↥((H.baseChange L ⊔ L ∙ (s ⊗ₜ[K] x + t ⊗ₜ[K] y)) ⊓ (C i).baseChange L) := by
  obtain ⟨x, hxF, hxF'⟩ := not_le_iff_exists_mem_notMem.mp hFF'
  obtain ⟨y, hyF', hyF, hy⟩ := exists_mem_notMem_forall_mem_or_inf_le hC hF'F hF'
  -- A hyperplane `H` of `F` that contains `F ⊓ F'` and not `x`.
  obtain ⟨H, hH, rfl, hxH⟩ : ∃ H, F ⊓ F' ≤ H ∧ F = H ⊔ K ∙ x ∧ x ∉ H := by
    obtain ⟨f, hfx, hf⟩ := exists_le_ker_of_notMem fun h : x ∈ F ⊓ F' ↦ hxF' h.2
    refine ⟨F ⊓ LinearMap.ker f, le_inf inf_le_left hf, ?_, fun h ↦ hfx h.2⟩
    rw [inf_comm, sup_comm, ← sup_inf_assoc_of_le _ ((span_singleton_le_iff_mem x F).mpr hxF),
      LinearMap.span_singleton_sup_ker_eq_top f hfx, top_inf_eq]
  have hyH : y ∈ H ⊔ K ∙ y := mem_sup_right (mem_span_singleton_self y)
  refine ⟨H, x, y, rfl, hxH, hyF, lt_of_le_not_ge
    (le_inf (hH.trans le_sup_left) inf_le_right) fun h ↦ hyF (h ⟨hyH, hyF'⟩).1, ?_⟩
  intro L _ _ s t hst i
  obtain hai | hai := eq_or_ne (a i) 0
  · simp [hai]
  obtain hyi | hi := hy i hai
  · exact (hF i).trans
      (finrank_sup_span_singleton_inf_le_finrank_baseChange hxH hyF hyi hst)
  · have : FiniteDimensional K ↥((H ⊔ K ∙ x) ⊓ C i) :=
      Module.finite_of_finrank_pos ((Nat.pos_of_ne_zero hai).trans_le (hF i))
    have : FiniteDimensional K ↥(H ⊓ C i) :=
      finiteDimensional_of_le (inf_le_inf_right _ (le_sup_left (b := K ∙ x)))
    have hle : F' ⊓ C i ≤ H ⊓ C i := le_inf ((le_inf hi inf_le_left).trans hH) inf_le_right
    exact (hF' i).trans ((finrank_mono hle).trans
      (finrank_inf_le_finrank_baseChange_sup_span_singleton_inf H (C i) _))

end Field

end Submodule

open Submodule in
/-- interface -/
example {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {C : ℕ → Submodule K V} (hC : Monotone C) (a : ℕ → ℕ)
    {F F' : Submodule K V}
    (hdim : Module.finrank K F = Module.finrank K F') (hne : F ≠ F')
    (hF : ∀ m, a m ≤ Module.finrank K ↥(F ⊓ C m)) (hF' : ∀ m, a m ≤ Module.finrank K ↥(F' ⊓ C m)) :
    ∃ (H : Submodule K V) (x y : V), F = H ⊔ K ∙ x ∧ x ∉ H ∧ y ∉ F ∧
      Module.finrank K ↥(F ⊓ F') < Module.finrank K ↥((H ⊔ K ∙ y) ⊓ F') ∧
      ∀ (L : Type*) [Field L] [Algebra K L] (s t : L), (s, t) ≠ 0 → ∀ m,
        a m ≤ Module.finrank L ↥((H.baseChange L ⊔ L ∙ (s ⊗ₜ[K] x + t ⊗ₜ[K] y)) ⊓
          (C m).baseChange L) := by
  obtain ⟨H, x, y, hx, hxH, hy, hlt, h⟩ := exists_pencil_le_finrank_inf_baseChange hC.isChain_range
    (fun h ↦ hne (eq_of_le_of_finrank_eq h hdim)) (fun h ↦ hne (eq_of_le_of_finrank_eq h hdim.symm).symm) hF hF'
  exact ⟨H, x, y, hx, hxH, hy, finrank_lt_finrank_of_lt hlt, fun L _ _ ↦ h L⟩
#print axioms Submodule.exists_pencil_le_finrank_inf_baseChange
