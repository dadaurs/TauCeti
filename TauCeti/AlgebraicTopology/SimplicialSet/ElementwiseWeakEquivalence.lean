/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.Elementwise
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence

/-!
# Weak homotopy equivalences of elementwise products and coproducts

Products and coproducts of weak homotopy equivalences between Kan complexes are weak homotopy
equivalences.

## Main results

* `SSet.piObj.isWeakHomotopyEquivalence_map`
* `SSet.sigmaObj.isWeakHomotopyEquivalence_map`
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

namespace SSet

/-- The product of homotopies. -/
def piObj.homotopy {J : Type} {T : J → SSet.{u}} {X : J → SSet.{u}} {f g : ∀ j, T j ⟶ X j}
    (H : ∀ j, Homotopy (f j) (g j)) : Homotopy (piObj.map f) (piObj.map g) :=
  .mk' (piObj.lift fun j ↦ piObj.proj T j ▷ Δ[1] ≫ (H j).h)
    (piObj.hom_ext fun j ↦ by
      rw [Category.assoc, piObj.lift_proj, ι₀_comp_assoc, (H j).h₀]; rfl)
    (piObj.hom_ext fun j ↦ by
      rw [Category.assoc, piObj.lift_proj, ι₁_comp_assoc, (H j).h₁]; rfl)

/-- A product of weak homotopy equivalences between Kan complexes is a weak homotopy
equivalence. -/
theorem piObj.isWeakHomotopyEquivalence_map {J : Type} {X Y : J → SSet.{u}}
    [∀ j, KanComplex (X j)] [∀ j, KanComplex (Y j)] (f : ∀ j, X j ⟶ Y j)
    [∀ j, IsWeakHomotopyEquivalence (f j)] : IsWeakHomotopyEquivalence (piObj.map f) := by
  choose g H K using fun j ↦
    (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse (f j)).1 inferInstance
  exact .of_homotopy _ (g := piObj.map g) (piObj.homotopy fun j ↦ (H j).some)
    (piObj.homotopy fun j ↦ (K j).some)

namespace sigmaObj

variable {S : Type u} {X Y Z : S → SSet.{u}}

/-- The coproduct of a family of maps. -/
@[expose, simps]
def map (f : ∀ s, X s ⟶ Y s) : sigmaObj X ⟶ sigmaObj Y where
  app n := ↾fun x ↦ ⟨x.1, (f x.1).app n x.2⟩
  naturality m n φ := by
    ext x
    exact congrArg (Sigma.mk x.1) (NatTrans.naturality_apply (f x.1) φ x.2)

/-- The coproduct of homotopies. -/
def homotopy {f g : ∀ s, X s ⟶ Y s} (H : ∀ s, Homotopy (f s) (g s)) :
    Homotopy (map f) (map g) :=
  .mk' { app n := ↾fun x ↦ ⟨x.1.1, (H x.1.1).h.app n
          (show (X x.1.1 ⊗ Δ[1]).obj n from (x.1.2, x.2))⟩
         naturality m n φ := by
          ext x
          let y : (X x.1.1 ⊗ Δ[1]).obj m := (x.1.2, x.2)
          exact congrArg (Sigma.mk x.1.1) (NatTrans.naturality_apply (H x.1.1).h φ y) }
    (by
      ext n x
      exact congrArg (Sigma.mk x.1) (ConcreteCategory.congr_hom
        (NatTrans.congr_app (H x.1).h₀ n) x.2))
    (by
      ext n x
      exact congrArg (Sigma.mk x.1) (ConcreteCategory.congr_hom
        (NatTrans.congr_app (H x.1).h₁ n) x.2))

/-- A coproduct of weak homotopy equivalences between Kan complexes is a weak homotopy
equivalence. -/
theorem isWeakHomotopyEquivalence_map [∀ s, KanComplex (X s)] [∀ s, KanComplex (Y s)]
    (f : ∀ s, X s ⟶ Y s) [∀ s, IsWeakHomotopyEquivalence (f s)] :
    IsWeakHomotopyEquivalence (map f) := by
  choose g H K using fun s ↦
    (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse (f s)).1 inferInstance
  exact .of_homotopy _ (g := map g) (homotopy fun s ↦ (H s).some) (homotopy fun s ↦ (K s).some)

end sigmaObj

end SSet

end
