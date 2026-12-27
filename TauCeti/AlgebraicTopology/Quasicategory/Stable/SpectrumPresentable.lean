/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization.SmallLocalClass
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.SpectrumObjects
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SquareCone
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.ConePreservation
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FunctorCategory

/-!
# Presentability of the quasicategory of spectrum objects

Let `C` be a presentable quasicategory with a zero object. We show that the quasicategory `Sp(C)` of
spectrum objects of `C` is presentable, and that its inclusion in the quasicategory of diagrams on
the staircase has a left adjoint, which sends a diagram to its associated spectrum object.

A diagram on the staircase is a spectrum object exactly when it sends the off-diagonal corners of
each square to terminal objects and each square to a pullback square. These are countably many
conditions of the form that a cone with small shape is sent to a limit cone.

## Main results

* `SSet.spectrumObjects.isPresentable`: `Sp(C)` is presentable.
* `SSet.spectrumObjects.isAccessibleFunctor_ι` and `SSet.spectrumObjects.exists_adjunction`: the
  inclusion of `Sp(C)` in the diagrams on the staircase is accessible and has a left adjoint.

## References

* J. Lurie, *Higher Algebra*, Proposition 1.4.4.4.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial

universe w

namespace SSet.spectrumObjects

open QCat

variable {C : SSet.{w + 1}} [C.Quasicategory] [IsPresentable.{w, w + 1} C]

/-- The spectrum objects of a presentable quasicategory with a zero vertex form a small local class
of diagrams on the staircase. -/
theorem isSmallLocalClass (h₀ : C.HasZeroVertex) :
    IsSmallLocalClass.{w} fun F : ((ihom staircase.{w + 1}).obj C) _⦋0⦌ ↦
      ∀ n, IsLoopSq (staircase.square n ≫ ihomObj₀Equiv _ C F) := by
  have := small_sigma_stdSimplex.{w, w + 1} 2
  have := small_sigma_subcomplex.{w} (Λ[2, 2] : (Δ[2] : SSet.{w + 1}).Subcomplex)
  have hz (x : C _⦋0⦌) : C.IsZeroVertex x ↔ C.IsTerminalVertex x :=
    ⟨fun h ↦ h.isTerminalVertex, fun h ↦ h.isZeroVertex h₀⟩
  have h₁ (a b : Fin 2) := isSmallLocalClass_forall_isLimitCone (D := C)
    (fun _ : ℕ ↦ emptyShape.{w + 1}) fun n ↦
      pointCone (square.vertex (staircase.square.{w + 1} n) a b)
  have h₂ := isSmallLocalClass_forall_isLimitCone (D := C)
    (fun _ : ℕ ↦ (Λ[2, 2] : SSet.{w + 1})) fun n ↦
      square.coneIso.hom ≫ staircase.square.{w + 1} n
  refine Eq.mp (congrArg IsSmallLocalClass.{w} (funext fun F ↦ propext ?_))
    (((h₁ 0 1).and h₂).and (h₁ 1 0))
  simp only [isLimitCone_pointCone_comp_iff, Category.assoc, isLimitCone_coneIso_hom_comp_iff,
    ← hz, ← square.vertex_comp]
  exact ⟨fun h n ↦ ⟨⟨h.1.1 n, h.1.2 n⟩, h.2 n⟩, fun h ↦
    ⟨⟨fun n ↦ (h n).isZeroVertex, fun n ↦ (h n).isPullbackSquare⟩, fun n ↦ (h n).isZeroVertex'⟩⟩

/-- **The quasicategory of spectrum objects of a presentable quasicategory with a zero object is
presentable.** -/
theorem isPresentable (h₀ : C.HasZeroVertex) :
    IsPresentable.{w, w + 1} (spectrumObjects C : SSet) := by
  let E : QCat.{w + 1} := ⟨(ihom staircase.{w + 1}).obj C, inferInstance⟩
  have : IsPresentable.{w, w + 1} E.obj := isPresentable_ihom staircase C
  exact (isSmallLocalClass h₀).isPresentable (C := E)

/-- The inclusion of the spectrum objects in the diagrams on the staircase is accessible. -/
theorem isAccessibleFunctor_ι (h₀ : C.HasZeroVertex) :
    IsAccessibleFunctor.{w} (spectrumObjects C).ι := by
  let E : QCat.{w + 1} := ⟨(ihom staircase.{w + 1}).obj C, inferInstance⟩
  have : IsPresentable.{w, w + 1} E.obj := isPresentable_ihom staircase C
  exact (isSmallLocalClass h₀).isAccessibleFunctor_ι (C := E)

/-- The inclusion of the spectrum objects in the diagrams on the staircase has a left adjoint, which
is the identity on spectrum objects. -/
theorem exists_adjunction (h₀ : C.HasZeroVertex) :
    ∃ (L : (⟨(ihom staircase.{w + 1}).obj C, inferInstance⟩ : QCat.{w + 1}) ⟶
        ⟨spectrumObjects C, inferInstance⟩)
      (_ : Bicategory.Adjunction L (ObjectProperty.homMk (spectrumObjects C).ι)),
      (spectrumObjects C).ι ≫ L.hom = 𝟙 _ := by
  let E : QCat.{w + 1} := ⟨(ihom staircase.{w + 1}).obj C, inferInstance⟩
  have : IsPresentable.{w, w + 1} E.obj := isPresentable_ihom staircase C
  exact (isSmallLocalClass h₀).exists_adjunction (C := E)

end SSet.spectrumObjects
