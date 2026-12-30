/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
public import TauCeti.AlgebraicTopology.Quasicategory.SymmetricMonoidal
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.CoCartesian
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.FunctorCategory
import TauCeti.CategoryTheory.Category.Pointed.Countable

/-!
# Local smallness of symmetric monoidal quasicategories

Let `q : X ⟶ N(Fin_*)` be a symmetric monoidal quasicategory. If its underlying quasicategory, the
fibre over `⟨1⟩`, is locally small, then `X` is locally small
(`SSet.SymmetricMonoidal.isLocallySmall`): the other fibres are finite powers of the fibre over
`⟨1⟩`.

## References

* J. Lurie, *Higher Topos Theory*, §5.4.1, and *Higher Algebra*, Definition 2.0.0.7.
-/

public section

universe w u

open CategoryTheory Simplicial TauCeti Opposite Limits MonoidalCategory
  CartesianMonoidalCategory

namespace SSet

/-- The discrete simplicial set with `n` vertices. -/
private abbrev discreteFin (n : ℕ) : SSet.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin n))

/-- The map from a power to functors with discrete source. -/
private noncomputable def powerMap (n : ℕ) (Y : SSet.{u}) :
    discreteFin.{u} n ⊗ (∏ᶜ fun _ : Fin n ↦ Y) ⟶ Y where
  app m := ↾fun p ↦ (Pi.π (fun _ : Fin n ↦ Y) p.1.down).app m p.2
  naturality m m' f := by
    ext p
    exact NatTrans.naturality_apply (Pi.π (fun _ : Fin n ↦ Y) p.1.down) f p.2

/-- A finite power of `Y` is a functor quasicategory with discrete source. -/
private noncomputable def powerIso (n : ℕ) (Y : SSet.{u}) :
    (ihom (discreteFin.{u} n)).obj Y ≅ ∏ᶜ fun _ : Fin n ↦ Y where
  hom := Pi.lift fun j ↦ evalAt (K := discreteFin.{u} n) ⟨j⟩ Y
  inv := MonoidalClosed.curry (powerMap n Y)
  hom_inv_id := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_id_eq_ev]
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨j⟩, F⟩ ↦ ?_)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (limit.lift_π (Fan.mk _
      (fun j : Fin n ↦ evalAt (K := discreteFin.{u} n) ⟨j⟩ Y)) ⟨j⟩) m) F).trans ?_
    rw [Fan.mk_π_app, evalAt_eq]
    rfl
  inv_hom_id := by
    refine Pi.hom_ext _ _ fun j ↦ ?_
    rw [Category.assoc, limit.lift_π, Fan.mk_π_app, Category.id_comp, evalAt_eq,
      comp_lift_assoc, comp_const, Category.comp_id, ← Category.id_comp (MonoidalClosed.curry _),
      ← lift_whiskerLeft_assoc]
    refine (congrArg (_ ≫ ·) ((MonoidalClosed.uncurry_eq _).symm.trans
      (MonoidalClosed.uncurry_curry _))).trans ?_
    rfl

/-- **A symmetric monoidal quasicategory is locally small if its underlying quasicategory is locally
small.** -/
theorem SymmetricMonoidal.isLocallySmall {X : SSet.{max w u}} (q : X ⟶ nerve FinPointed.{max w u})
    [SymmetricMonoidal q] [IsLocallySmall.{w} (fiber q (FinPointed.mk 1).vertex : SSet.{max w u})] :
    IsLocallySmall.{w} X := by
  refine .of_coCartesianFibration q fun b ↦ ?_
  obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨T, hT⟩ := (isSegal_iff q).1 SymmetricMonoidal.isSegal n
  have : Small.{w} (Σ m : ℕ, (discreteFin.{max w u} n.len) _⦋m⦌) :=
    have (m : ℕ) : Small.{w} ((discreteFin.{max w u} n.len) _⦋m⦌) :=
      inferInstanceAs (Small.{w} (ULift.{max w u} (Fin n.len)))
    inferInstance
  have := isLocallySmall_ihom.{w, u} (discreteFin.{max w u} n.len)
    (fiber q (FinPointed.mk 1).vertex)
  have := (isLocallySmall_iff_of_iso (powerIso n.len (fiber q (FinPointed.mk 1).vertex))).1 this
  exact hT.isLocallySmall

end SSet
