/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.CosimplicialObject.Basic
public import TauCeti.RingTheory.Flat.Amitsur.Indexed

import TauCeti.RingTheory.Flat.Amitsur.TensorPower

/-!
# The cosimplicial algebra of tensor powers

Let `S` be a commutative `R`-algebra. The tensor powers `S^{⊗ (n + 1)}` over `R` form a cosimplicial
commutative `R`-algebra `TauCeti.Amitsur.cosimplicialAlgebra R S`, functorially in `S`. Its cofaces
insert a unit into a slot and its codegeneracies multiply two adjacent factors. The associated
cochain complex with coefficients in an `R`-module `M` (`CommAlgCat.tensorComplex`) is the Amitsur
complex `TauCeti.Amitsur.complex S M`.

A functor `F` from `R`-algebras to `R'`-algebras gives a cosimplicial `R'`-algebra
`n ↦ F(S^{⊗ (n + 1)})` and hence an Amitsur complex of `F`, in which `F` is applied to the cofaces
and not to their alternating sum.

## Main definitions

* `TauCeti.Amitsur.cosimplicialAlgebra R`: the functor sending `S` to the cosimplicial algebra
  `n ↦ S^{⊗ (n + 1)}`.
* `TauCeti.Amitsur.complexIsoTensorComplex`: the identification of its complex with the Amitsur
  complex.
-/

public section

open CategoryTheory TensorProduct
open scoped Simplicial

namespace TauCeti.Amitsur

universe u v w

variable (R : Type u) [CommRing R]

-- The body is exposed so that the terms of the cosimplicial algebra are seen to be tensor powers.
/-- The functor sending a commutative `R`-algebra `S` to the cosimplicial commutative `R`-algebra
`n ↦ S^{⊗ (n + 1)}`. A map `θ` of simplices acts by multiplying the factors in the fibres of `θ`
and inserting units outside its image. -/
@[expose]
noncomputable def cosimplicialAlgebra :
    CommAlgCat.{v} R ⥤ CosimplicialObject (CommAlgCat.{max u v} R) where
  obj S :=
    { obj n := .of R (⨂[R] _ : Fin (n.len + 1), S)
      map θ := CommAlgCat.ofHom (PiTensorProduct.fiberwiseMul (A := fun _ ↦ S) θ.toOrderHom)
      map_id n := CommAlgCat.hom_ext (PiTensorProduct.fiberwiseMul_id R fun _ ↦ S)
      map_comp θ η := CommAlgCat.hom_ext
        (PiTensorProduct.fiberwiseMul_comp (A := fun _ ↦ S) η.toOrderHom θ.toOrderHom).symm }
  map φ :=
    { app n := CommAlgCat.ofHom (PiTensorProduct.mapAlgHom fun _ ↦ φ.hom)
      naturality n m θ := by
        ext1
        refine PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun a ↦ ?_
        simp [-PiTensorProduct.singleAlgHom_apply] }
  map_comp φ ψ := NatTrans.ext <| funext fun n ↦ CommAlgCat.hom_ext <|
    PiTensorProduct.mapAlgHom_comp (fun _ ↦ ψ.hom) fun _ ↦ φ.hom

variable {R} (S : CommAlgCat.{v} R)

/-- The coface `j` of the tensor powers inserts a unit into the slot `j`. -/
@[simp]
theorem cosimplicialAlgebra_obj_δ_hom {n : ℕ} (j : Fin (n + 2)) :
    (((cosimplicialAlgebra R).obj S).δ j).hom =
      PiTensorProduct.fiberwiseMul (A := fun _ ↦ S) j.succAbove :=
  (rfl)

/-- The alternating sum of the cofaces of the tensor powers is the differential of the tensor
powers. -/
@[simp]
theorem cofaceDifferential_cosimplicialAlgebra (n : ℕ) :
    CommAlgCat.cofaceDifferential ((cosimplicialAlgebra R).obj S) n =
      tensorPowerDifferential (R := R) S n :=
  LinearMap.ext fun x ↦ by
    rw [CommAlgCat.cofaceDifferential_apply]
    exact (tensorPowerDifferential_apply S n x).symm

/-- The complex of the tensor powers of `S` with coefficients in `M` has the differentials
`TauCeti.Amitsur.indexedDifferential S M`. -/
theorem tensorComplex_cosimplicialAlgebra_obj_d (M : ModuleCat.{w} R) (n : ℕ) :
    (((CommAlgCat.tensorComplex R).obj ((cosimplicialAlgebra R).obj S)).obj M).d n (n + 1) =
      ModuleCat.ofHom (indexedDifferential (R := R) S M n) :=
  (CommAlgCat.tensorComplex_obj_d _ M n).trans <| congrArg ModuleCat.ofHom <| by
    rw [cofaceDifferential_cosimplicialAlgebra]
    exact (indexedDifferential_eq_rTensor S M n).symm

/-- The Amitsur complex of `S` with coefficients in `M` is the cochain complex of the cosimplicial
algebra of the tensor powers of `S`, with coefficients in `M`. -/
noncomputable def complexIsoTensorComplex (M : ModuleCat.{max u v w} R) :
    complex (R := R) S M ≅
      ((CommAlgCat.tensorComplex R).obj ((cosimplicialAlgebra R).obj S)).obj M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (indexedTensorEquiv (R := R) S M n).toModuleIso) fun n k h ↦ by
      obtain rfl : n + 1 = k := h
      refine (congrArg (_ ≫ ·) (tensorComplex_cosimplicialAlgebra_obj_d S M n)).trans <|
        (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)).trans
          (congrArg (· ≫ _) (complex_d (R := R) S M n).symm)
      exact (indexedTensorEquiv_differential (R := R) S M n x).symm

/-- In each degree, the identification of the Amitsur complex with the complex of the tensor powers
is `TauCeti.Amitsur.indexedTensorEquiv`. -/
@[simp]
theorem complexIsoTensorComplex_hom_f (M : ModuleCat.{max u v w} R) (n : ℕ) :
    (complexIsoTensorComplex S M).hom.f n =
      ModuleCat.ofHom (indexedTensorEquiv (R := R) S M n).toLinearMap :=
  (rfl)

end TauCeti.Amitsur
