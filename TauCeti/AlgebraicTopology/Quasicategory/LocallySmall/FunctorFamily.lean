/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
public import TauCeti.AlgebraicTopology.Quasicategory.MarkedFunctorFamily
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Fiber
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.FunctorCategory

/-!
# Local smallness of families of functors

Let `q : X ⟶ B` be an inner fibration of locally small quasicategories and `K` a small
quasicategory. The fibres over the parameters of the quasicategory `SSet.markedFamily q f M` of
functors `K ⟶ X` over `f (-, z)` which send the marked edges to coCartesian edges are locally small.

## Main results

* `SSet.markedFamily.isLocallySmall_fiber`
* `SSet.markedFamily.isLocallySmall_fiber_of_comp`: the fibres of an inner fibration between such
  families over the parameters are locally small.
-/

public section

universe w v u

open CategoryTheory Simplicial MonoidalCategory

namespace SSet.markedFamily

/-- The projection to the parameters is an inner fibration. -/
instance innerFibration_ι_π {X B K Z : SSet.{v}} (q : X ⟶ B) [InnerFibration q] (f : K ⊗ Z ⟶ B)
    (M : Set (K _⦋1⦌)) : InnerFibration (ι q f M ≫ ihomFamily.π q f) where
  mem := innerFibrations.comp_mem _ _ (mem_innerFibrations _) (mem_innerFibrations _)

variable {X B K K' Z : SSet.{max w u}} {q : X ⟶ B} [InnerFibration q] [B.Quasicategory]
  [IsLocallySmall.{w} X] [IsLocallySmall.{w} B]

/-- The quasicategory of functors from a small quasicategory `K` over `f (-, z)` which send the
marked edges to coCartesian edges is locally small. -/
theorem isLocallySmall_fiber [K.Quasicategory] [Small.{w} (Σ n : ℕ, K _⦋n⦌)] (f : K ⊗ Z ⟶ B)
    (M : Set (K _⦋1⦌)) (z : Z _⦋0⦌) :
    IsLocallySmall.{w} (fiber (ι q f M ≫ ihomFamily.π q f) z : SSet.{max w u}) := by
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have := isLocallySmall_ihom.{w, u} K X
  have := isLocallySmall_ihom.{w, u} K B
  have := IsLocallySmall.fiber.{w} ((ihom K).map q) ((MonoidalClosed.curry f).app _ z)
  have : IsLocallySmall.{w} (fiber (ihomFamily.π q f) z : SSet.{max w u}) :=
    (isLocallySmall_iff_of_iso (fiber.isoOfIsPullback (ihomFamily.isPullback q f) z)).2 this
  exact .fiber_of_isIso_map rfl (fun _ _ ↦ inferInstance) z

/-- Let `r` be an inner fibration over the parameters between two quasicategories of functors from
small quasicategories to `X`. Then the fibres of `r` are locally small. -/
theorem isLocallySmall_fiber_of_comp [Z.Quasicategory] [K.Quasicategory] [K'.Quasicategory]
    [Small.{w} (Σ n : ℕ, K _⦋n⦌)] [Small.{w} (Σ n : ℕ, K' _⦋n⦌)] {f : K ⊗ Z ⟶ B}
    {f' : K' ⊗ Z ⟶ B} {M : Set (K _⦋1⦌)} {M' : Set (K' _⦋1⦌)}
    (r : markedFamily q f M ⟶ markedFamily q f' M') [InnerFibration r]
    (hr : r ≫ ι q f' M' ≫ ihomFamily.π q f' = ι q f M ≫ ihomFamily.π q f)
    (A : (markedFamily q f' M') _⦋0⦌) : IsLocallySmall.{w} (fiber r A : SSet.{max w u}) := by
  let z := (ι q f' M' ≫ ihomFamily.π q f').app _ A
  have := isLocallySmall_fiber.{w, u} (q := q) f M z
  have := isLocallySmall_fiber.{w, u} (q := q) f' M' z
  have : InnerFibration (fiber.map r hr z) := .of_isPullback (fiber.isPullback_map r hr z)
  have := IsLocallySmall.fiber.{w} (fiber.map r hr z) (fiber.basePoint _ rfl)
  exact (isLocallySmall_iff_of_iso ((fiber.isPullback (fiber.map r hr z)
    (fiber.basePoint _ rfl)).isoIsPullback _ _
      (fiber.isPullback_map_const r _ hr A)).symm).2 this

end SSet.markedFamily
