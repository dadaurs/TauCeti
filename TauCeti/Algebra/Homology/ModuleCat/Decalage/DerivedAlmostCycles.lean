/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.DerivedAlmostIntersection

/-!
# The complementary-factor intersection for cohomology

The integral part of Bhatt–Morrow–Scholze, Lemma 9.13. In degree n
only the following local assumptions are needed. Multiplication by f
is injective on the next term, the incoming differential has image in
the f-multiples, and the intersection criterion holds on the term in
degree n. The conclusion allows f-torsion in cohomology.
-/

public section

open CategoryTheory Submodule
open scoped Pointwise

namespace HomologicalComplex

variable {R : Type*} [CommRing R] {I : Ideal R} {f : R} {ι : Type*} {c : ComplexShape ι}
  (C : HomologicalComplex (ModuleCat R) c) (n : ι)

/-- Divisibility by f of a cycle in its ambient term can be tested in cycles
if the next term is f-torsion-free. -/
lemma exists_smul_eq_cycle_of_isSMulRegular
    (h : IsSMulRegular (C.X (c.next n)) f) (x : C.cycles n) (y : C.X n)
    (hy : f • y = C.iCycles n x) : ∃ z : C.cycles n, f • z = x := by
  have hd : C.d n (c.next n) y = 0 := by
    apply h
    change f • C.d n (c.next n) y = f • (0 : C.X (c.next n))
    rw [smul_zero, ← map_smul, hy, C.moduleCat_d_iCycles_apply]
  refine ⟨C.moduleCatCyclesMk y (c.next n) rfl hd, C.moduleCat_iCycles_injective n ?_⟩
  rw [map_smul, iCycles_moduleCatCyclesMk, hy]

/-- The intersection descends from a term to its cycles. -/
lemma complementaryFactorInf_eq_cycles
    (h : IsSMulRegular (C.X (c.next n)) f)
    (hX : complementaryFactorInf I f (C.X n) = f • (⊤ : Submodule R (C.X n))) :
    complementaryFactorInf I f (C.cycles n) = f • (⊤ : Submodule R (C.cycles n)) :=
  complementaryFactorInf_eq_of_reflects_smul (C.iCycles n).hom
    (C.exists_smul_eq_cycle_of_isSMulRegular n h) hX

/-- The intersection descends further to cohomology when all boundaries
are divisible by f in the ambient term. -/
lemma complementaryFactorInf_eq_homology
    (h : IsSMulRegular (C.X (c.next n)) f)
    (hd : ∀ y : C.X (c.prev n), ∃ z : C.X n, f • z = C.d (c.prev n) n y)
    (hX : complementaryFactorInf I f (C.X n) = f • (⊤ : Submodule R (C.X n))) :
    complementaryFactorInf I f (C.homology n) = f • (⊤ : Submodule R (C.homology n)) := by
  refine complementaryFactorInf_eq_of_surjective (C.homologyπ n).hom
    (C.moduleCat_homologyπ_surjective n) (dvd_refl f) ?_
    (C.complementaryFactorInf_eq_cycles n h hX) (Or.inl rfl)
  intro x hx
  obtain ⟨y, hy⟩ := (C.moduleCat_homologyπ_eq_zero_iff_exists_d_eq rfl x).mp hx
  obtain ⟨z, hz⟩ := hd y
  obtain ⟨w, hw⟩ := C.exists_smul_eq_cycle_of_isSMulRegular n h x z (hz.trans hy)
  exact (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨w, mem_top, hw⟩

end HomologicalComplex
