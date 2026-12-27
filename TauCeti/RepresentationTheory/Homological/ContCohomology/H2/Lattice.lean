/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.Lattice
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2.Alternating

/-!
# Coordinate two-classes on a finite free lattice

The upper triangular coefficients of the alternating part give a split
surjection from continuous degree two to the module of tuples indexed by
strictly increasing pairs. A section uses the continuous bilinear cocycles
sending a pair of vectors to the product of two coordinates times a coefficient.
-/

public noncomputable section

namespace TauCeti.ContCohomology

open Multiplicative

variable {R ι M : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [Module R M] [ContinuousSMul R M]
  [DistribMulAction (Multiplicative (ι → R)) M]
  (ht : ∀ (g : Multiplicative (ι → R)) (m : M), g • m = m)

/-- Elementary bilinear cocycle in coordinates indexed by a pair. -/
def latticeZ2Term (i j : ι) : M →+ Z2 (Multiplicative (ι → R)) M where
  toFun m := ⟨fun q ↦ (q.1.toAdd i * q.2.toAdd j) • m, mem_Z2_iff.mpr ⟨by
    exact (((continuous_apply i).comp (continuous_toAdd.comp continuous_fst)).mul
      ((continuous_apply j).comp (continuous_toAdd.comp continuous_snd))).smul continuous_const,
    by
      intro g h k
      simp only [ht, toAdd_mul, Pi.add_apply, add_mul, mul_add, add_smul]
      abel⟩⟩
  map_zero' := Subtype.ext (funext fun _ ↦ smul_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ smul_add _ _ _)

@[simp]
theorem latticeZ2Term_apply (i j : ι) (m : M) (g h : Multiplicative (ι → R)) :
    (latticeZ2Term ht i j m).val (g, h) = (g.toAdd i * h.toAdd j) • m := (rfl)

variable [ContinuousSMul (Multiplicative (ι → R)) M] [LinearOrder ι]

/-- Extract the alternating coefficients on increasing pairs. -/
def latticeH2Eval :
    H2 (Multiplicative (ι → R)) M →+ ({q : ι × ι // q.1 < q.2} → M) :=
  AddMonoidHom.pi fun q ↦ H2.alternate ht (ofAdd (Pi.single q.val.1 1))
    (ofAdd (Pi.single q.val.2 1))

omit [Module R M] [ContinuousSMul R M] in
theorem latticeH2Eval_apply (x : H2 (Multiplicative (ι → R)) M)
    (q : {q : ι × ι // q.1 < q.2}) :
    latticeH2Eval ht x q = H2.alternate ht (ofAdd (Pi.single q.val.1 1))
      (ofAdd (Pi.single q.val.2 1)) x := (rfl)

omit [Module R M] [ContinuousSMul R M] in
theorem latticeH2Eval_mk (z : Z2 (Multiplicative (ι → R)) M)
    (q : {q : ι × ι // q.1 < q.2}) :
    latticeH2Eval ht z q =
      z.val (ofAdd (Pi.single q.val.1 1), ofAdd (Pi.single q.val.2 1)) -
      z.val (ofAdd (Pi.single q.val.2 1), ofAdd (Pi.single q.val.1 1)) :=
  H2.alternate_mk ht z _ _

theorem latticeH2Eval_term (a b : {q : ι × ι // q.1 < q.2}) (m : M) :
    latticeH2Eval ht (latticeZ2Term ht a.val.1 a.val.2 m) b = if a = b then m else 0 := by
  rcases a with ⟨⟨i, j⟩, hij⟩
  rcases b with ⟨⟨k, l⟩, hkl⟩
  simp only [latticeH2Eval_mk, latticeZ2Term_apply, toAdd_ofAdd, Pi.single_apply,
    Subtype.mk.injEq, Prod.mk.injEq]
  split_ifs <;> simp_all only [mul_zero, zero_smul, mul_one, one_smul, zero_sub, neg_eq_zero,
    sub_zero, and_true, true_and, not_true_eq_false, and_self, not_false_eq_true] <;>
    order

variable [Fintype ι]

/-- Assemble a tuple of triangular coefficients into a continuous two-class. -/
def latticeH2Section :
    ({q : ι × ι // q.1 < q.2} → M) →+ H2 (Multiplicative (ι → R)) M :=
  AddMonoidHom.mk' (fun a ↦ ∑ q : {q : ι × ι // q.1 < q.2},
    H2pi _ _ (latticeZ2Term ht q.val.1 q.val.2 (a q))) (by
      intro a b
      simp only [Pi.add_apply, map_add, Finset.sum_add_distrib])

@[simp]
theorem latticeH2Eval_section (a : {q : ι × ι // q.1 < q.2} → M) :
    latticeH2Eval ht (latticeH2Section ht a) = a := by
  ext b
  change latticeH2Eval ht (∑ q : {q : ι × ι // q.1 < q.2},
    H2pi _ _ (latticeZ2Term ht q.val.1 q.val.2 (a q))) b = a b
  rw [map_sum, Finset.sum_apply]
  change ∑ q : {q : ι × ι // q.1 < q.2},
    latticeH2Eval ht (latticeZ2Term ht q.val.1 q.val.2 (a q)) b = a b
  simp [latticeH2Eval_term]

theorem latticeH2Section_injective : Function.Injective (latticeH2Section ht) :=
  Function.LeftInverse.injective (latticeH2Eval_section ht)

omit [Fintype ι] in
theorem latticeH2Eval_surjective [Finite ι] : Function.Surjective (latticeH2Eval ht) := by
  let := Fintype.ofFinite ι
  exact Function.RightInverse.surjective (latticeH2Eval_section ht)

end TauCeti.ContCohomology
