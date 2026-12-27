/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologySequenceLemmas

/-!
# Comparing cohomology by dimension shifting

For a morphism of short exact sequences of complexes, suppose both middle
complexes are exact at the next index. A comparison on the right then
shifts to a comparison on the left, provided the middle comparison is
surjective at the current index. This includes the first connecting map
where one must take account of the preceding cokernel.
-/

public section

open CategoryTheory

namespace HomologicalComplex.HomologySequence

variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}
  {S T : ShortComplex (HomologicalComplex C c)} (φ : S ⟶ T)
  (hS : S.ShortExact) (hT : T.ShortExact)

include hS hT in
theorem quasiIsoAt_of_dimension_shift {i j : ι} (hij : c.Rel i j)
    (hs : S.X₂.ExactAt j) (ht : T.X₂.ExactAt j)
    (hm : Epi (homologyMap φ.τ₂ i)) (hr : QuasiIsoAt φ.τ₃ i) :
    QuasiIsoAt φ.τ₁ j := by
  rw [quasiIsoAt_iff_isIso_homologyMap] at hr ⊢
  have hmj : Mono (homologyMap φ.τ₂ j) := hs.isZero_homology.mono _
  have : Mono (homologyMap φ.τ₁ j) :=
    mono_homologyMap_τ₁ φ hS hT j
      (fun k hk ↦ by rwa [c.prev_eq hk hij])
      (fun k hk ↦ by rw [c.prev_eq hk hij]; infer_instance) hmj
  have := hT.epi_δ i j hij ht.isZero_homology
  have : Epi (homologyMap φ.τ₁ j) :=
    epi_of_epi_fac (δ_naturality φ hS hT i j hij)
  exact isIso_of_mono_of_epi _

end HomologicalComplex.HomologySequence
