/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CosimplicialObject.AlgebraCup
public import TauCeti.RingTheory.Prismatic.Relative.Reduction

/-!
# Cup products in the prismatic Čech model

The structure and reduction presheaves take values in commutative algebras over the base.
Their multiplication gives cup products on both Čech complexes. Reduction preserves these
products already on cochains. The reduced product on cohomology is associative, unital,
and graded commutative.
-/

public noncomputable section

open CategoryTheory HomologicalComplex
open scoped Simplicial

universe u v

namespace TauCeti.Prism.Relative

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  (P : Prism p A) (R : Type v) [CommRing R] [Algebra A R]

/-- The structure presheaf with its base algebra structure. -/
@[expose] def structureAlgebra : Relative.{u, v, u} P R ⥤ CommAlgCat.{u} A where
  obj X :=
    let _ := X.base.toRingHom.toAlgebra
    CommAlgCat.of A X.D
  map {X Y} f :=
    let _ := X.base.toRingHom.toAlgebra
    let _ := Y.base.toRingHom.toAlgebra
    CommAlgCat.ofHom (R := A) (X := X.D) (Y := Y.D)
      { (hom f).toRingHom with commutes' := hom_base f }
  map_id X :=
    let _ := X.base.toRingHom.toAlgebra
    CommAlgCat.hom_ext (AlgHom.ext (Hom.id_apply X.D.prism))
  map_comp {X _ Z} f g :=
    let _ := X.base.toRingHom.toAlgebra
    let _ := Z.base.toRingHom.toAlgebra
    CommAlgCat.hom_ext (AlgHom.ext (Hom.comp_apply (hom g) (hom f)))

/-- The Hodge–Tate structure presheaf with its base algebra structure. -/
@[expose] def reductionAlgebra : Relative.{u, v, u} P R ⥤ CommAlgCat.{u} A where
  obj X :=
    let _ := ((Ideal.Quotient.mk X.D.prism.ideal).comp X.base.toRingHom).toAlgebra
    CommAlgCat.of A (X.D ⧸ X.D.prism.ideal)
  map {X Y} f :=
    let _ := ((Ideal.Quotient.mk X.D.prism.ideal).comp X.base.toRingHom).toAlgebra
    let _ := ((Ideal.Quotient.mk Y.D.prism.ideal).comp Y.base.toRingHom).toAlgebra
    CommAlgCat.ofHom (R := A) (X := X.D ⧸ X.D.prism.ideal) (Y := Y.D ⧸ Y.D.prism.ideal)
      { ((reductionPresheaf P R).map f).hom with
        commutes' := fun a ↦ congrArg (Ideal.Quotient.mk Y.D.prism.ideal) (hom_base f a) }
  map_id X :=
    let _ := ((Ideal.Quotient.mk X.D.prism.ideal).comp X.base.toRingHom).toAlgebra
    CommAlgCat.hom_ext (AlgHom.ext fun x ↦ DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom ((reductionPresheaf P R).map_id X)) x)
  map_comp {X _ Z} f g :=
    let _ := ((Ideal.Quotient.mk X.D.prism.ideal).comp X.base.toRingHom).toAlgebra
    let _ := ((Ideal.Quotient.mk Z.D.prism.ideal).comp Z.base.toRingHom).toAlgebra
    CommAlgCat.hom_ext (AlgHom.ext fun x ↦ DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom ((reductionPresheaf P R).map_comp f g)) x)

/-- Reduction as a morphism of algebra-valued presheaves. -/
@[expose] def reduceAlgebra : structureAlgebra P R ⟶ reductionAlgebra P R where
  app X :=
    let _ := X.base.toRingHom.toAlgebra
    let _ := ((Ideal.Quotient.mk X.D.prism.ideal).comp X.base.toRingHom).toAlgebra
    CommAlgCat.ofHom (R := A) (X := X.D) (Y := X.D ⧸ X.D.prism.ideal)
      { Ideal.Quotient.mk X.D.prism.ideal with commutes' := fun _ ↦ rfl }
  naturality _ _ _ := rfl

namespace CechDiagram

variable {P R} {σ : Type u} {s : σ → R} (X : CechDiagram P s)

/-- The cosimplicial structure algebra of a presentation. -/
abbrev algebra : CosimplicialObject (CommAlgCat.{u} A) :=
  X.nerve.cosimplicial ⋙ structureAlgebra P R

/-- The cosimplicial Hodge–Tate algebra. -/
abbrev reducedAlgebra : CosimplicialObject (CommAlgCat.{u} A) :=
  X.nerve.cosimplicial ⋙ reductionAlgebra P R

/-- The integral cochain product. -/
abbrev cupCochain (i j n : ℕ) (h : i + j = n) :
    X.complex.X i →ₗ[A] X.complex.X j →ₗ[A] X.complex.X n :=
  X.algebra.mulPairing.cupBilin i j n h

/-- The reduced cochain product. -/
abbrev reducedCupCochain (i j n : ℕ) (h : i + j = n) :
    X.reducedComplex.X i →ₗ[A] X.reducedComplex.X j →ₗ[A] X.reducedComplex.X n :=
  X.reducedAlgebra.mulPairing.cupBilin i j n h

/-- The integral cup product on Čech cohomology. -/
abbrev cup (i j n : ℕ) (h : i + j = n) :
    X.complex.homology i →ₗ[A] X.complex.homology j →ₗ[A] X.complex.homology n :=
  X.algebra.cupProduct i j n h

/-- The reduced cup product on Čech cohomology. -/
abbrev reducedCup (i j n : ℕ) (h : i + j = n) :
    X.reducedComplex.homology i →ₗ[A] X.reducedComplex.homology j →ₗ[A]
      X.reducedComplex.homology n :=
  X.reducedAlgebra.cupProduct i j n h

/-- The quotient map respects cup products of cochains. -/
theorem reductionMap_cupCochain (i j n : ℕ) (h : i + j = n) (x : X.complex.X i)
    (y : X.complex.X j) :
    (X.reductionMap.f n).hom (X.cupCochain i j n h x y) =
      X.reducedCupCochain i j n h ((X.reductionMap.f i).hom x) ((X.reductionMap.f j).hom y) :=
  CosimplicialObject.map_mulPairing_cupBilin
    (B := X.algebra) (D := X.reducedAlgebra)
    (Functor.whiskerLeft X.nerve.cosimplicial (reduceAlgebra P R)) i j n h x y

/-- Reduction is multiplicative on cohomology. -/
theorem reductionMap_cup (i j n : ℕ) (h : i + j = n) (x : X.complex.homology i)
    (y : X.complex.homology j) :
    (homologyMap X.reductionMap n).hom (X.cup i j n h x y) =
      X.reducedCup i j n h ((homologyMap X.reductionMap i).hom x)
        ((homologyMap X.reductionMap j).hom y) :=
  TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂
    X.cupCochain X.algebra.mulPairing.d_cupBilin
    X.reducedCupCochain X.reducedAlgebra.mulPairing.d_cupBilin
    X.reductionMap X.reductionMap X.reductionMap X.reductionMap_cupCochain i j n h x y

/-- The unit of the reduced cohomology product. -/
abbrev reducedUnit : X.reducedComplex.homology 0 := X.reducedAlgebra.cupUnit

theorem reducedCup_assoc {i j k m l n : ℕ} (h₁ : i + j = m) (h₂ : m + k = n)
    (h₃ : j + k = l) (h₄ : i + l = n) (x : X.reducedComplex.homology i)
    (y : X.reducedComplex.homology j) (z : X.reducedComplex.homology k) :
    X.reducedCup m k n h₂ (X.reducedCup i j m h₁ x y) z =
      X.reducedCup i l n h₄ x (X.reducedCup j k l h₃ y z) :=
  X.reducedAlgebra.cupProduct_assoc h₁ h₂ h₃ h₄ x y z

theorem reducedCup_comm {i j n : ℕ} (h : i + j = n) (x : X.reducedComplex.homology i)
    (y : X.reducedComplex.homology j) :
    X.reducedCup j i n ((add_comm j i).trans h) y x =
      ((-1 : ℤ) ^ (i * j)) • X.reducedCup i j n h x y :=
  X.reducedAlgebra.cupProduct_comm h x y

theorem reducedUnit_left (j : ℕ) (y : X.reducedComplex.homology j) :
    X.reducedCup 0 j j (zero_add j) X.reducedUnit y = y :=
  X.reducedAlgebra.cupUnit_left j y

theorem reducedUnit_right (i : ℕ) (x : X.reducedComplex.homology i) :
    X.reducedCup i 0 i (add_zero i) x X.reducedUnit = x :=
  X.reducedAlgebra.cupUnit_right i x

end CechDiagram

end TauCeti.Prism.Relative
