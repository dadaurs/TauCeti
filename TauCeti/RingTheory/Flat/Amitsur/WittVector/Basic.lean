/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.Algebra.Category.CommAlgCat.CosimplicialObject.WittVector.LengthOne
public import TauCeti.Algebra.Category.CommAlgCat.WittVector
public import TauCeti.RingTheory.Flat.Amitsur.Cosimplicial
public import TauCeti.RingTheory.RingHom.VCover

import TauCeti.Algebra.Category.CommAlgCat.CosimplicialObject.WittVector.Exact
import TauCeti.RingTheory.Flat.Amitsur.FrobeniusExact
import TauCeti.RingTheory.Perfect.VCoverDescent
import TauCeti.RingTheory.PiTensorProduct.Equiv
import TauCeti.RingTheory.RingHom.VCover.Equalizer

/-!
# The Amitsur complex of a v-cover with Witt vector coefficients

Let `p` be a prime, `A` a commutative ring and `B` a commutative `A`-algebra. The Witt vectors of
length `m` of the tensor powers `B^{⊗ (n + 1)}` over `A` form a cosimplicial `W_m(A)`-algebra. For a
`W_m(A)`-module `M` this file considers the complex with terms `W_m(B^{⊗ (n + 1)}) ⊗ M`, whose
differentials are the alternating sums of the maps `W_m(δ j) ⊗ M`, where `δ j` inserts a unit into
the slot `j`. The Witt vectors are applied to the insertions before the alternating sum is taken,
since `W_m` is not additive. The complex is augmented by `x ↦ 1 ⊗ x : M → W_m(B) ⊗ M`.

The main result is that the augmented complex is exact if `A →+* B` is a v-cover of perfect rings in
which `p = 0` and `M` is flat, for instance finite projective. No flatness is assumed for the cover.
The same is proved for the full Witt vectors `W` in place of `W_m`, without a completion of the
terms `W(B^{⊗ (n + 1)}) ⊗ M`.

For length one this is `TauCeti.Amitsur.exactAt_amitsur_succ_of_isVCover`. The module
documentation there gives examples which show that flatness of `M` cannot be omitted. The general
case follows from the exact sequences `0 → R → W_{m+1}(R) → W_m(R) → 0`
(`TruncatedWittVector.exact_sum_zsmul_map` and `WittVector.exact_sum_zsmul_map`).

The results apply to a finite family of `A`-algebras `B i` which is jointly a v-cover, with
`B = Π i, B i`: the homomorphism `A →+* B` is a v-cover by `RingHom.isVCover_pi_iff`, and `B` is
perfect if all `B i` are.

## Main definitions

* `TauCeti.Amitsur.truncatedWittComplex p m A`, `TauCeti.Amitsur.wittComplex p A`: the complexes, as
  functors of the algebra `B` and the coefficients `M`. In particular they are natural in the
  coefficients and in refinements `B → B'` of the cover.
* `TauCeti.Amitsur.complexIsoTruncatedWittComplexOne`: for length one the complex is the Amitsur
  complex `TauCeti.Amitsur.complex`.

## Main results

* `TauCeti.Amitsur.injective_mk_one_truncatedWittComplex_of_isVCover`,
  `TauCeti.Amitsur.exact_mk_one_truncatedWittComplex_of_isVCover` and
  `TauCeti.Amitsur.exactAt_succ_truncatedWittComplex_of_isVCover`: exactness in degrees `-1`, `0`
  and in positive degrees, for truncated Witt vectors.
* `TauCeti.Amitsur.injective_mk_one_wittComplex_of_isVCover`,
  `TauCeti.Amitsur.exact_mk_one_wittComplex_of_isVCover` and
  `TauCeti.Amitsur.exactAt_succ_wittComplex_of_isVCover`: the same for Witt vectors.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (i).
-/

public section

open TensorProduct CategoryTheory
open scoped Simplicial

namespace TauCeti.Amitsur

universe u v w

section Complex

variable (p : ℕ) [Fact p.Prime] (m : ℕ) (A : Type u) [CommRing A]

/-- The Amitsur complexes for the truncated Witt vectors of length `m`, as a functor of the algebra
and of the coefficients: for an `A`-algebra `B` and a `W_m(A)`-module `M` the terms are the
`W_m(A)`-modules `W_m(B^{⊗ (n + 1)}) ⊗ M`, and the differentials are the alternating sums of the
maps `W_m(δ j) ⊗ M`, where `δ j` inserts a unit into the slot `j`. -/
noncomputable abbrev truncatedWittComplex :
    CommAlgCat.{v} A ⥤ ModuleCat.{w} (TruncatedWittVector p m A) ⥤
      CochainComplex (ModuleCat.{max u v w} (TruncatedWittVector p m A)) ℕ :=
  cosimplicialAlgebra A ⋙
    (Functor.whiskeringRight _ _ _).obj (CommAlgCat.truncatedWittVector p m A) ⋙
      CommAlgCat.tensorComplex _

/-- The Amitsur complexes for the Witt vectors, as a functor of the algebra and of the
coefficients: for an `A`-algebra `B` and a `W(A)`-module `M` the terms are the `W(A)`-modules
`W(B^{⊗ (n + 1)}) ⊗ M`, and the differentials are the alternating sums of the maps `W(δ j) ⊗ M`,
where `δ j` inserts a unit into the slot `j`. -/
noncomputable abbrev wittComplex :
    CommAlgCat.{v} A ⥤ ModuleCat.{w} (WittVector p A) ⥤
      CochainComplex (ModuleCat.{max u v w} (WittVector p A)) ℕ :=
  cosimplicialAlgebra A ⋙ (Functor.whiskeringRight _ _ _).obj (CommAlgCat.wittVector p A) ⋙
    CommAlgCat.tensorComplex _

variable {A} in
/-- For Witt vectors of length one, the complex of `B` with coefficients in an `A`-module `M`,
regarded as a `W_1(A)`-module, is the Amitsur complex of `B` with coefficients in `M`. -/
noncomputable def complexIsoTruncatedWittComplexOne (B : CommAlgCat.{v} A)
    (M : ModuleCat.{max u v w} A) :
    ((ModuleCat.restrictScalarsWittOne p A).mapHomologicalComplex _).obj
        (complex (R := A) B M) ≅
      ((truncatedWittComplex p 1 A).obj B).obj ((ModuleCat.restrictScalarsWittOne p A).obj M) :=
  ((ModuleCat.restrictScalarsWittOne p A).mapHomologicalComplex _).mapIso
      (complexIsoTensorComplex B M) ≪≫
    CommAlgCat.tensorComplexTruncatedWittVectorOneIso p ((cosimplicialAlgebra A).obj B) M

variable {A} in
/-- In each degree, the identification of the Amitsur complex with the complex for Witt vectors of
length one is the composition of the isomorphism with `B^{⊗ (n + 1)} ⊗ M` and of the isomorphism
from there to `W_1(B^{⊗ (n + 1)}) ⊗ M`. -/
@[simp]
theorem complexIsoTruncatedWittComplexOne_hom_f (B : CommAlgCat.{v} A)
    (M : ModuleCat.{max u v w} A) (n : ℕ) :
    (complexIsoTruncatedWittComplexOne p B M).hom.f n =
      (ModuleCat.restrictScalarsWittOne p A).map ((complexIsoTensorComplex B M).hom.f n) ≫
        (CommAlgCat.tensorComplexTruncatedWittVectorOneIso p
          ((cosimplicialAlgebra A).obj B) M).hom.f n :=
  (rfl)

end Complex

section VCover

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {p : ℕ} [Fact p.Prime]

/-- For a v-cover `A →+* B` of a reduced ring, `A` maps injectively to the first tensor power
of `B`. -/
private theorem injective_algebraMap_tensorPower_one [IsReduced A]
    (h : (algebraMap A B).IsVCover) :
    Function.Injective (algebraMap A (⨂[A] _ : Fin 1, B)) :=
  fun a b hab ↦ h.injective <| by
    simpa using congrArg (PiTensorProduct.subsingletonAlgEquiv (R := A) 0 fun _ : Fin 1 ↦ B) hab

/-- For a v-cover `A →+* B` with `A` perfect, `p = 0` in `A` and `B` reduced, the complex of the
tensor powers of `B` over `A` is exact in degree zero. -/
private theorem exact_algebraMap_tensorPowerDifferential [PerfectRing A p] [IsReduced B]
    (h : (algebraMap A B).IsVCover) (hA : (p : A) = 0) :
    Function.Exact (algebraMap A (⨂[A] _ : Fin 1, B)) (tensorPowerDifferential (R := A) B 0) := by
  intro z
  obtain ⟨b, rfl⟩ :=
    (PiTensorProduct.subsingletonAlgEquiv (R := A) 0 fun _ : Fin 1 ↦ B).symm.surjective z
  rw [PiTensorProduct.subsingletonAlgEquiv_symm_apply]
  refine ⟨fun hz ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · -- The two inclusions of `b` into `B ⊗ B` agree.
    have hb : PiTensorProduct.singleAlgHom (R := A) (A := fun _ : Fin 2 ↦ B) 1 b =
        PiTensorProduct.singleAlgHom (R := A) (A := fun _ : Fin 2 ↦ B) 0 b := by
      have hδ (j : Fin 2) : PiTensorProduct.fiberwiseMul (R := A) (A := fun _ : Fin 2 ↦ B)
          j.succAbove (PiTensorProduct.singleAlgHom (A := fun _ : Fin 1 ↦ B) 0 b) =
            PiTensorProduct.singleAlgHom (A := fun _ : Fin 2 ↦ B) (j.succAbove 0) b :=
        PiTensorProduct.fiberwiseMul_singleAlgHom (A := fun _ : Fin 2 ↦ B) _ _ _
      rw [tensorPowerDifferential_apply, Fin.sum_univ_two, hδ, hδ] at hz
      simpa [-PiTensorProduct.singleAlgHom_apply, ← sub_eq_add_neg, sub_eq_zero] using hz
    have hb' := congrArg (PiTensorProduct.productMap (S := B ⊗[A] B)
      ![Algebra.TensorProduct.includeLeft, Algebra.TensorProduct.includeRight]) hb
    obtain ⟨a, rfl⟩ := h.exists_algebraMap_eq_of_tmul_one_eq_one_tmul p hA (b := b) (by
      simpa [-PiTensorProduct.singleAlgHom_apply] using hb'.symm)
    exact ⟨a, (AlgHom.commutes _ a).symm⟩
  · rw [← ha, ← cofaceDifferential_cosimplicialAlgebra (.of A B)]
    exact CommAlgCat.cofaceDifferential_zero_algebraMap _ a

section Truncated

/-- Let `A` be a reduced ring, `A →+* B` a v-cover and `M` a flat `W_m(A)`-module. Then the
augmentation `x ↦ 1 ⊗ x : M → W_m(B) ⊗ M` of the Amitsur complex for `W_m` is injective. Here `B` is
written as its first tensor power. -/
theorem injective_mk_one_truncatedWittComplex_of_isVCover [IsReduced A]
    (h : (algebraMap A B).IsVCover) (m : ℕ) (M : Type v) [AddCommGroup M]
    [Module (TruncatedWittVector p m A) M] [Module.Flat (TruncatedWittVector p m A) M] :
    Function.Injective (TensorProduct.mk (TruncatedWittVector p m A)
      ((CommAlgCat.truncatedWittVector p m A).obj (.of A (⨂[A] _ : Fin 1, B))) M 1) := by
  have : FaithfulSMul (TruncatedWittVector p m A)
      ((CommAlgCat.truncatedWittVector p m A).obj (.of A (⨂[A] _ : Fin 1, B))) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr <|
      TruncatedWittVector.map_injective m _ (injective_algebraMap_tensorPower_one h)
  exact Module.Flat.tensorProduct_mk_injective _ _ _

/-- Let `A` be a perfect ring in which `p = 0`, `A →+* B` a v-cover with `B` reduced, and `M` a flat
`W_m(A)`-module. Then the image of the augmentation `x ↦ 1 ⊗ x : M → W_m(B) ⊗ M` is the kernel of
the differential of degree zero of the Amitsur complex for `W_m`. Here `B` is written as its first
tensor power. -/
theorem exact_mk_one_truncatedWittComplex_of_isVCover [PerfectRing A p] [IsReduced B]
    (h : (algebraMap A B).IsVCover) (hA : (p : A) = 0) (m : ℕ)
    (M : ModuleCat.{v} (TruncatedWittVector p m A)) [Module.Flat (TruncatedWittVector p m A) M] :
    Function.Exact (TensorProduct.mk (TruncatedWittVector p m A)
      ((CommAlgCat.truncatedWittVector p m A).obj (.of A (⨂[A] _ : Fin 1, B))) M 1)
      ((((truncatedWittComplex p m A).obj (.of A B)).obj M).d 0 1).hom :=
  CommAlgCat.exact_mk_one_tensorComplex M <|
    CommAlgCat.exact_algebraMap_cofaceDifferential_truncatedWittVector m
      (X := (cosimplicialAlgebra A).obj (.of A B)) <| by
      rw [cofaceDifferential_cosimplicialAlgebra]
      exact exact_algebraMap_tensorPowerDifferential h hA

/-- **Exactness of the Amitsur complex of a v-cover for `W_m`.** Let `A →+* B` be a v-cover of
perfect rings in which `p = 0`, and `M` a flat `W_m(A)`-module, for instance a finite projective
one. Then the complex with terms `W_m(B^{⊗ (n + 1)}) ⊗ M` is exact in positive degrees. -/
theorem exactAt_succ_truncatedWittComplex_of_isVCover [PerfectRing A p] [PerfectRing B p]
    (h : (algebraMap A B).IsVCover) (hA : (p : A) = 0) (m : ℕ)
    (M : ModuleCat.{v} (TruncatedWittVector p m A)) [Module.Flat (TruncatedWittVector p m A) M]
    (n : ℕ) : (((truncatedWittComplex p m A).obj (.of A B)).obj M).ExactAt (n + 1) :=
  CommAlgCat.exactAt_succ_tensorComplex M <|
    CommAlgCat.exact_cofaceDifferential_truncatedWittVector m
      (X := (cosimplicialAlgebra A).obj (.of A B)) <| by
      rw [cofaceDifferential_cosimplicialAlgebra, cofaceDifferential_cosimplicialAlgebra]
      exact exact_tensorPowerDifferential_of_isVCover p h hA n

end Truncated

section Full

/-- Let `A` be a reduced ring, `A →+* B` a v-cover and `M` a flat `W(A)`-module. Then the
augmentation `x ↦ 1 ⊗ x : M → W(B) ⊗ M` of the Amitsur complex for `W` is injective. Here `B` is
written as its first tensor power. -/
theorem injective_mk_one_wittComplex_of_isVCover [IsReduced A]
    (h : (algebraMap A B).IsVCover) (M : Type v) [AddCommGroup M] [Module (WittVector p A) M]
    [Module.Flat (WittVector p A) M] :
    Function.Injective (TensorProduct.mk (WittVector p A)
      ((CommAlgCat.wittVector p A).obj (.of A (⨂[A] _ : Fin 1, B))) M 1) := by
  have : FaithfulSMul (WittVector p A)
      ((CommAlgCat.wittVector p A).obj (.of A (⨂[A] _ : Fin 1, B))) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr <|
      WittVector.map_injective _ (injective_algebraMap_tensorPower_one h)
  exact Module.Flat.tensorProduct_mk_injective _ _ _

/-- Let `A` be a perfect ring in which `p = 0`, `A →+* B` a v-cover with `B` reduced, and `M` a flat
`W(A)`-module. Then the image of the augmentation `x ↦ 1 ⊗ x : M → W(B) ⊗ M` is the kernel of the
differential of degree zero of the Amitsur complex for `W`. Here `B` is written as its first tensor
power. -/
theorem exact_mk_one_wittComplex_of_isVCover [PerfectRing A p] [IsReduced B]
    (h : (algebraMap A B).IsVCover) (hA : (p : A) = 0) (M : ModuleCat.{v} (WittVector p A))
    [Module.Flat (WittVector p A) M] :
    Function.Exact (TensorProduct.mk (WittVector p A)
      ((CommAlgCat.wittVector p A).obj (.of A (⨂[A] _ : Fin 1, B))) M 1)
      ((((wittComplex p A).obj (.of A B)).obj M).d 0 1).hom :=
  CommAlgCat.exact_mk_one_tensorComplex M <|
    CommAlgCat.exact_algebraMap_cofaceDifferential_wittVector
      (X := (cosimplicialAlgebra A).obj (.of A B)) <| by
      rw [cofaceDifferential_cosimplicialAlgebra]
      exact exact_algebraMap_tensorPowerDifferential h hA

/-- **Exactness of the Amitsur complex of a v-cover for `W`.** Let `A →+* B` be a v-cover of perfect
rings in which `p = 0`, and `M` a flat `W(A)`-module, for instance a finite projective one. Then the
complex with terms `W(B^{⊗ (n + 1)}) ⊗ M` is exact in positive degrees. -/
theorem exactAt_succ_wittComplex_of_isVCover [PerfectRing A p] [PerfectRing B p]
    (h : (algebraMap A B).IsVCover) (hA : (p : A) = 0) (M : ModuleCat.{v} (WittVector p A))
    [Module.Flat (WittVector p A) M] (n : ℕ) :
    (((wittComplex p A).obj (.of A B)).obj M).ExactAt (n + 1) :=
  CommAlgCat.exactAt_succ_tensorComplex M <|
    CommAlgCat.exact_cofaceDifferential_wittVector
      (X := (cosimplicialAlgebra A).obj (.of A B)) <| by
      rw [cofaceDifferential_cosimplicialAlgebra, cofaceDifferential_cosimplicialAlgebra]
      exact exact_tensorPowerDifferential_of_isVCover p h hA n

end Full

end VCover

end TauCeti.Amitsur
