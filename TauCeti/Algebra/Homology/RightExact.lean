/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Right exact functors and the top cohomology of an augmentation

A right exact functor preserves the presentation given by the last two terms of a complex.
In particular, the degree-zero comparison of an augmented nonpositive complex survives
arbitrary extension of scalars.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]

/-- A right exact functor preserves a quasi-isomorphism from a short complex ending in
a zero differential to a short complex with both differentials zero. -/
lemma quasiIso_map_of_zeros {S T : ShortComplex C} (φ : S ⟶ T)
    (hS : S.g = 0) (hf : T.f = 0) (hg : T.g = 0) [hφ : QuasiIso φ] :
    QuasiIso (F.mapShortComplex.map φ) := by
  rw [quasiIso_iff_of_zeros' φ hS hf hg] at hφ
  rw [quasiIso_iff_of_zeros' _ (by simp [hS]) (by simp [hf]) (by simp [hg])]
  have : Epi φ.τ₂ := hφ.2
  exact ⟨hφ.1.map_of_epi_of_preservesCokernel F hφ.2 inferInstance, F.map_epi _⟩

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]

/-- If an augmentation into a complex with zero differentials induces an isomorphism in
degree `i` and the outgoing differential there is zero, the same holds after applying a
right exact functor. -/
lemma quasiIsoAt_map_of_zeros {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex C c} (φ : K ⟶ L) (i : ι)
    (hK : K.d i (c.next i) = 0) (hf : L.d (c.prev i) i = 0) (hg : L.d i (c.next i) = 0)
    [hφ : QuasiIsoAt φ i] :
    QuasiIsoAt ((F.mapHomologicalComplex c).map φ) i := by
  rw [quasiIsoAt_iff] at hφ ⊢
  exact ShortComplex.quasiIso_map_of_zeros F ((shortComplexFunctor C c i).map φ) hK hf hg

end HomologicalComplex
