/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Opposite
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.SpectrumCones
import TauCeti.AlgebraicTopology.Quasicategory.Stable.Opposite

/-!
# The sketch of spectrum objects is trivial for stable targets

The cones in `Δ[1] ⊗ staircase` which define spectrum objects are cocones in the opposite simplicial
set. We show that for a stable quasicategory `D` the continuous functors from this sketch to `D` are
determined by one value. In other words, the sketch presents the free stable quasicategory on one
object among stable quasicategories with colimits.

## Main results

* `SSet.small_of_nonempty_spectrumCones`: the cones have small shapes.
* `SSet.ColimitSketch.rlp_evalAt_ofCones_spectrumCones`: for `D` stable, evaluation at a vertex is a
  trivial fibration from the continuous functors to `D`.

## References

* J. Lurie, *Higher Algebra*, Corollaries 1.4.4.5 and 1.4.4.6.
-/

public section

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  MorphismProperty

namespace SSet

/-- The cones in `spectrumCones` have small shapes. -/
lemma small_of_nonempty_spectrumCones ⦃J : SSet.{w + 1}⦄ (q : J ⟶ Δ[1] ⊗ staircase.{w + 1})
    (h : (spectrumCones q).Nonempty) : Small.{w} (Σ n : ℕ, J _⦋n⦌) := by
  obtain ⟨e, ⟨i, t, -⟩ | ⟨i, t, -⟩⟩ := h
  · have : IsEmpty (Σ n : ℕ, J _⦋n⦌) := ⟨fun x ↦ PEmpty.elim (t.hom.app _ x.2)⟩
    infer_instance
  · have : Small.{w} (Σ n : ℕ, (Λ[2, 2] : SSet.{w + 1}) _⦋n⦌) := inferInstance
    exact small_of_injective (f := fun x : Σ n : ℕ, J _⦋n⦌ ↦
      (⟨x.1, t.hom.app _ x.2⟩ : Σ n : ℕ, (Λ[2, 2] : SSet.{w + 1}) _⦋n⦌)) (by
        rintro ⟨n, x⟩ ⟨m, y⟩ h
        obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
        have := (mono_iff_injective _).1 (inferInstanceAs (Mono (t.hom.app (op ⦋n⦌)))) (eq_of_heq h)
        exact congrArg (Sigma.mk n) this)

/-- The vertex of `Δ[1] ⊗ staircase` at which spectra with values in a stable quasicategory are
evaluated: the point `1` and the first corner of the first square of the staircase. -/
@[expose]
noncomputable def spectrumVertex : (Δ[1] ⊗ staircase.{w} : SSet.{w}) _⦋0⦌ :=
  (stdSimplex.obj₀Equiv.symm 1, (staircase.square 0).app _ (square.pt 0 0))

/-- **The sketch of spectrum objects is trivial for stable targets.** For `D` stable, evaluation at
`spectrumVertex` is a trivial fibration from the continuous functors to `D`. -/
theorem ColimitSketch.rlp_evalAt_ofCones_spectrumCones (D : SSet.{w + 1}) [D.Quasicategory]
    [D.IsStable] : (monomorphisms SSet.{w + 1}).rlp
      (((ofCones.{w} spectrumCones.{w + 1}).functors D).ι ≫
        evalAt (opObjEquiv.symm spectrumVertex) D) := by
  have h : opFunctor.map (((ofCones.{w} spectrumCones.{w + 1}).functors D).ι ≫
        evalAt (opObjEquiv.symm spectrumVertex) D) =
      (functorsOfConesIso D small_of_nonempty_spectrumCones.{w}).hom ≫
        (conePreserving spectrumCones.{w + 1} D.op).ι ≫ evalAt spectrumVertex D.op := by
    refine (Functor.map_comp _ _ _).trans (.trans ?_ (Category.assoc _ _ _))
    refine .trans ?_ (congrArg (· ≫ _)
      (functorsOfConesIso_hom_ι (hW := small_of_nonempty_spectrumCones)).symm)
    refine .trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
    exact (ihomOpTransposeIso_hom_comp_evalAt _).symm
  refine (rlp_monomorphisms_opFunctor_map_iff _).1 (h ▸ ?_)
  exact (monomorphisms SSet.{w + 1}).rlp.comp_mem _ _ (rlp_of_isIso _ _)
    (spectrumCones.rlp_evalAt D.op)

end SSet
