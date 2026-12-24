/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.RingTheory.AlgComplex.Basic
public import TauCeti.Topology.Sheaves.Cech.Coordinates

import TauCeti.CategoryTheory.Thin

/-!
# The augmented Čech complex of a presheaf of rings as a complex of algebras

Let `P` be a presheaf of commutative rings on a topological space `X`, for instance the structure
sheaf of a scheme. Let `U` be a family of opens contained in an open `W`, and let `r : A →+* P(W)`
be a homomorphism of rings. Then the groups `∏ σ, P (⨅ k, U (σ k))` of Čech cochains are
`A`-algebras, and the Čech differential is an alternating sum of homomorphisms of `A`-algebras. So
the augmented Čech complex `0 → A → ∏ P(U i) → ∏ P(U i ⊓ U j) → ⋯` is a complex of algebras in the
sense of `TauCeti.AlgComplex`. This gives access to the results on such complexes, which use base
change along `A` and the Frobenius.

## Main definitions

* `TauCeti.Topology.CechCochain r U hU m`: the `A`-algebra of Čech cochains of degree `m`, whose
  coordinates are given by `TauCeti.Topology.CechCochain.equivPi`.
* `TauCeti.Topology.CechCochain.d`: the Čech differential on these algebras.
* `TauCeti.Topology.cechAlgComplex r U hU`: the augmented Čech complex. Its terms are the zero ring
  in degree `0`, the ring `A` in degree `1`, and the cochains of degree `m` in degree `m + 2`.
* `TauCeti.Topology.cechIdeal`: the ideals of the terms of this complex given by an ideal of `A` and
  by ideals of the rings of sections.

## Main results

* `TauCeti.Topology.CechCochain.equivPi_d`: in coordinates, the differential is
  `TauCeti.Topology.cechDifferential` of the presheaf of abelian groups underlying `P`.
* `TauCeti.Topology.exists_contraction_cechAlgComplex`: if `r` is bijective and `W` is contained in
  a member of the family, then the augmented complex has an `A`-linear contraction.

## References

* [The Stacks Project, Section 01ED](https://stacks.math.columbia.edu/tag/01ED), for the Čech
  complex of a presheaf.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe v u

namespace TauCeti.Topology

variable {X : TopCat.{v}} {P : X.Presheaf CommRingCat.{u}} {W : Opens X} {A : Type u} [CommRing A]
  (r : A →+* P.obj (op W)) {ι : Type u} (U : ι → Opens X) (hU : ∀ i, U i ≤ W)

/-- The `A`-algebra of Čech cochains of degree `m` of a presheaf of commutative rings `P` for a
family `U` of opens contained in `W`, where `A` acts through a homomorphism `r : A →+* P(W)`. A
cochain is a family of sections over the intersections `⨅ k, U (σ k)`, for `σ : Fin (m + 1) → ι`;
these are its coordinates `CechCochain.equivPi`. The arguments `r` and `hU` only serve to determine
the structure of an `A`-algebra. -/
def CechCochain (_ : A →+* P.obj (op W)) (U : ι → Opens X) (_ : ∀ i, U i ≤ W) (m : ℕ) : Type u :=
  ∀ σ : Fin (m + 1) → ι, P.obj (op (⨅ k, U (σ k)))

namespace CechCochain

instance (m : ℕ) : CommRing (CechCochain r U hU m) :=
  inferInstanceAs (CommRing (∀ σ : Fin (m + 1) → ι, P.obj (op (⨅ k, U (σ k)))))

/-- The coordinates of a Čech cochain, which are sections over the intersections
`⨅ k, U (σ k)`. -/
def equivPi (m : ℕ) :
    CechCochain r U hU m ≃+* ∀ σ : Fin (m + 1) → ι, P.obj (op (⨅ k, U (σ k))) :=
  RingEquiv.refl _

variable {r U hU} in
/-- Two Čech cochains are equal if their coordinates are equal. -/
@[ext]
theorem ext {m : ℕ} {x y : CechCochain r U hU m}
    (h : ∀ σ, equivPi r U hU m x σ = equivPi r U hU m y σ) : x = y :=
  (equivPi r U hU m).injective (funext h)

instance (m : ℕ) : Algebra A (CechCochain r U hU m) :=
  ((equivPi r U hU m).symm.toRingHom.comp <| RingHom.pi fun σ ↦
    (P.map (homOfLE ((iInf_le (fun k ↦ U (σ k)) 0).trans (hU _))).op).hom.comp r).toAlgebra

/-- The coordinates of the image of `a : A` are the restrictions of the section `r a`. -/
@[simp]
theorem equivPi_algebraMap (m : ℕ) (a : A) (σ : Fin (m + 1) → ι) :
    equivPi r U hU m (algebraMap A _ a) σ =
      P.map (homOfLE ((iInf_le (fun k ↦ U (σ k)) 0).trans (hU _))).op (r a) :=
  (rfl)

/-- The homomorphism of algebras `CechCochain r U hU m → CechCochain r U hU n` whose coordinate at
`τ` is the restriction of the coordinate at `φ τ`. -/
private def pullback {m n : ℕ} (φ : (Fin (n + 1) → ι) → Fin (m + 1) → ι)
    (hφ : ∀ τ, ⨅ k, U (τ k) ≤ ⨅ k, U (φ τ k)) :
    CechCochain r U hU m →ₐ[A] CechCochain r U hU n where
  __ := (equivPi r U hU n).symm.toRingHom.comp <| RingHom.pi fun τ ↦
    (P.map (homOfLE (hφ τ)).op).hom.comp <|
      (Pi.evalRingHom (fun σ : Fin (m + 1) → ι ↦ P.obj (op (⨅ k, U (σ k)))) (φ τ)).comp
        (equivPi r U hU m).toRingHom
  commutes' _ := ext fun _ ↦ P.map_map_apply _ _ _ _

private theorem equivPi_pullback {m n : ℕ} (φ : (Fin (n + 1) → ι) → Fin (m + 1) → ι)
    (hφ : ∀ τ, ⨅ k, U (τ k) ≤ ⨅ k, U (φ τ k)) (x : CechCochain r U hU m) (τ : Fin (n + 1) → ι) :
    equivPi r U hU n (pullback r U hU φ hφ x) τ =
      P.map (homOfLE (hφ τ)).op (equivPi r U hU m x (φ τ)) :=
  rfl

/-- The Čech differential, as a linear map between the algebras of Čech cochains: the coordinate of
`d x` at `τ : Fin (m + 2) → ι` is the alternating sum over `j` of the restrictions of the
coordinates of `x` at `τ` without its entry `τ j`. -/
def d (m : ℕ) : CechCochain r U hU m →ₗ[A] CechCochain r U hU (m + 1) :=
  ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) • (pullback r U hU (· ∘ j.succAbove)
    fun τ ↦ le_iInf_comp (fun k ↦ U (τ k)) j.succAbove).toLinearMap

/-- The coordinates of the Čech differential. -/
theorem equivPi_d_apply (m : ℕ) (x : CechCochain r U hU m) (τ : Fin (m + 2) → ι) :
    equivPi r U hU (m + 1) (d r U hU m x) τ = ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) •
      P.map (homOfLE (le_iInf_comp (fun k ↦ U (τ k)) j.succAbove)).op
        (equivPi r U hU m x (τ ∘ j.succAbove)) := by
  simp [d, map_sum, equivPi_pullback, -zsmul_eq_mul]

/-- In coordinates, the differential on the algebras of Čech cochains is the Čech differential of
the presheaf of abelian groups underlying `P`. -/
theorem equivPi_d (m : ℕ) (x : CechCochain r U hU m) :
    equivPi r U hU (m + 1) (d r U hU m x) =
      cechDifferential (P ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat) U m
        (equivPi r U hU m x) :=
  -- the forgetful functors change neither the sections of `P` nor the restriction maps
  funext fun τ ↦ (equivPi_d_apply r U hU m x τ).trans (cechDifferential_apply
    (P ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat) U m _ τ).symm

/-- The composition of two successive Čech differentials is zero. -/
@[simp]
theorem d_d (m : ℕ) (x : CechCochain r U hU m) : d r U hU (m + 1) (d r U hU m x) = 0 := by
  apply (equivPi r U hU (m + 2)).injective
  rw [equivPi_d, equivPi_d, map_zero]
  exact cechDifferential_cechDifferential ..

/-- The differential is an integral combination of homomorphisms of algebras. -/
theorem d_mem_intSpan (m : ℕ) : d r U hU m ∈ NonUnitalAlgHom.intSpan A _ _ :=
  sum_mem fun _ _ ↦ zsmul_mem (AlgHom.toLinearMap_mem_intSpan _) _

/-- The image of `A` in the cochains of degree `0` consists of cocycles. -/
@[simp]
theorem d_algebraMap (a : A) : d r U hU 0 (algebraMap A _ a) = 0 := by
  simp [d, Fin.sum_univ_two]

end CechCochain

/-! ### The augmented complex -/

/-- The terms `0, A, ∏ P(U i), ∏ P(U i ⊓ U j), …` of the augmented Čech complex. -/
abbrev CechAlgTerm : ℕ → Type u
  | 0 => PUnit
  | 1 => A
  | m + 2 => CechCochain r U hU m

instance : ∀ n, CommRing (CechAlgTerm r U hU n)
  | 0 => inferInstanceAs (CommRing PUnit)
  | 1 => inferInstanceAs (CommRing A)
  | m + 2 => inferInstanceAs (CommRing (CechCochain r U hU m))

instance : ∀ n, Algebra A (CechAlgTerm r U hU n)
  | 0 => inferInstanceAs (Algebra A PUnit)
  | 1 => inferInstanceAs (Algebra A A)
  | m + 2 => inferInstanceAs (Algebra A (CechCochain r U hU m))

/-- The augmented Čech complex `0 → A → ∏ P(U i) → ∏ P(U i ⊓ U j) → ⋯` of a presheaf of commutative
rings `P`, for a family `U` of opens contained in `W` and a homomorphism `r : A →+* P(W)`, as a
complex of `A`-algebras. The ring `A` is the term of degree `1`, and the Čech cochains of degree `m`
are the term of degree `m + 2`. The differential is `algebraMap` in degree `1` and `CechCochain.d`
in the degrees `m + 2`. -/
abbrev cechAlgComplex : AlgComplex.{u, u} A where
  K := CechAlgTerm r U hU
  d
    | 0 => 0
    | 1 => Algebra.linearMap A (CechCochain r U hU 0)
    | m + 2 => CechCochain.d r U hU m
  d_mem
    | 0 => zero_mem _
    | 1 => (Algebra.ofId A (CechCochain r U hU 0)).toLinearMap_mem_intSpan
    | m + 2 => CechCochain.d_mem_intSpan r U hU m
  d_d
    | 0, _ => map_zero _
    | 1, x => CechCochain.d_algebraMap r U hU x
    | m + 2, x => CechCochain.d_d r U hU m x

/-! ### The contraction for a cover which contains the whole open -/

section Contraction

variable {U} {i₀ : ι} (h : W ≤ U i₀)

include hU h in
/-- If `U i₀` contains `W`, then intersecting with `U i₀` does not change a nonempty finite
intersection of members of the family. -/
private theorem iInf_le_iInf_cons {m : ℕ} (σ : Fin (m + 1) → ι) :
    ⨅ k, U (σ k) ≤ ⨅ k, U ((Fin.cons i₀ σ : Fin (m + 2) → ι) k) :=
  le_iInf <| Fin.cases (((iInf_le (fun k ↦ U (σ k)) 0).trans (hU _)).trans h)
    (iInf_le fun k ↦ U (σ k))

/-- The contraction `CechCochain r U hU (m + 1) → CechCochain r U hU m`, for a member `U i₀` of the
family which contains `W`. The coordinate of the image of `x` at `σ` is the coordinate of `x` at
`(i₀, σ 0, …, σ m)`. -/
private def contract (m : ℕ) : CechCochain r U hU (m + 1) →ₐ[A] CechCochain r U hU m :=
  CechCochain.pullback r U hU (fun σ ↦ Fin.cons i₀ σ) (iInf_le_iInf_cons hU h)

/-- Restrictions of the coordinates of a cochain at equal indices agree. -/
private theorem map_equivPi_congr {m : ℕ} (x : CechCochain r U hU m) {V : Opens X}
    {σ σ' : Fin (m + 1) → ι} (hσ : σ = σ') (hV : V ≤ ⨅ k, U (σ k)) :
    P.map (homOfLE hV).op (CechCochain.equivPi r U hU m x σ) =
      P.map (homOfLE (hσ ▸ hV)).op (CechCochain.equivPi r U hU m x σ') := by
  subst hσ
  rfl

/-- The coordinates of the contraction of a coboundary `d x`. The summand of index `0` of `d x`
contributes the coordinate of `x`. -/
private theorem equivPi_contract_d (m : ℕ) (x : CechCochain r U hU m) (σ : Fin (m + 1) → ι) :
    CechCochain.equivPi r U hU m (contract r hU h m (CechCochain.d r U hU m x)) σ =
      CechCochain.equivPi r U hU m x σ - ∑ j : Fin (m + 1), (-1 : ℤ) ^ (j : ℕ) •
        P.map (homOfLE ((iInf_le_iInf_cons hU h σ).trans
          (le_iInf_comp (fun k ↦ U ((Fin.cons i₀ σ : Fin (m + 2) → ι) k)) j.succ.succAbove))).op
          (CechCochain.equivPi r U hU m x (Fin.cons i₀ σ ∘ j.succ.succAbove)) := by
  rw [contract, CechCochain.equivPi_pullback, CechCochain.equivPi_d_apply, Fin.sum_univ_succ,
    map_add, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul,
    map_neg, map_zsmul, ← Functor.map_comp_apply, ← op_comp, homOfLE_comp]
  congr 1
  exact (map_equivPi_congr r hU x (σ' := σ)
    (funext fun _ ↦ by simp) _).trans (P.map_apply_eq_self _ _)

/-- The contraction is a homotopy between the identity and zero in positive degrees. -/
private theorem d_contract_add_contract_d (m : ℕ) (x : CechCochain r U hU (m + 1)) :
    CechCochain.d r U hU m (contract r hU h m x) +
      contract r hU h (m + 1) (CechCochain.d r U hU (m + 1) x) = x := by
  ext σ
  rw [map_add, Pi.add_apply, equivPi_contract_d, CechCochain.equivPi_d_apply, add_sub_left_comm,
    sub_eq_zero.mpr, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [contract, CechCochain.equivPi_pullback, P.map_map_apply _ _ (homOfLE _).op,
    map_equivPi_congr r hU x (Fin.cons_comp_succ_succAbove i₀ σ j)]
  -- `j.removeNth σ` is `σ ∘ j.succAbove` by definition
  rfl

/-- The analogue of `d_contract_add_contract_d` in degree `0`. Here the first summand is the image
of the element `a : A` for which `r a` is the coordinate of `x` at `i₀`, restricted to `W`. -/
private theorem algebraMap_add_contract_d (x : CechCochain r U hU 0) {a : A}
    (ha : r a = P.map (homOfLE (le_iInf fun _ ↦ h)).op
      (CechCochain.equivPi r U hU 0 x fun _ ↦ i₀)) :
    algebraMap A (CechCochain r U hU 0) a + contract r hU h 0 (CechCochain.d r U hU 0 x) = x := by
  ext σ
  have hσ : (Fin.cons i₀ σ : Fin 2 → ι) ∘ (0 : Fin 1).succ.succAbove = fun _ ↦ i₀ :=
    funext fun k ↦ by obtain rfl := Fin.fin_one_eq_zero k; rfl
  rw [map_add, Pi.add_apply, equivPi_contract_d, CechCochain.equivPi_algebraMap, ha,
    ← Functor.map_comp_apply, ← op_comp, homOfLE_comp, Fin.sum_univ_one,
    map_equivPi_congr r hU x hσ]
  simp

end Contraction

/-- If `r` is bijective and some member of the family `U` contains `W`, then the augmented Čech
complex has an `A`-linear contraction. -/
theorem exists_contraction_cechAlgComplex (hr : Function.Bijective r) {i₀ : ι} (h : W ≤ U i₀) :
    ∃ s : ∀ n, (cechAlgComplex r U hU).K (n + 1) →ₗ[A] (cechAlgComplex r U hU).K n,
      ∀ (n : ℕ) (x : (cechAlgComplex r U hU).K (n + 1)),
        (cechAlgComplex r U hU).d n (s n x) +
          s (n + 1) ((cechAlgComplex r U hU).d (n + 1) x) = x := by
  let R := RingEquiv.ofBijective r hr
  let s₁ : CechCochain r U hU 0 →ₐ[A] A :=
    { (R.symm : _ →+* A).comp ((P.map (homOfLE (le_iInf fun _ ↦ h)).op).hom.comp
        ((Pi.evalRingHom _ fun _ ↦ i₀).comp (CechCochain.equivPi r U hU 0).toRingHom)) with
      commutes' := fun a ↦ R.injective <| (R.apply_symm_apply _).trans <|
        (P.map_map_apply _ _ (𝟙 _) _).trans (P.map_apply_eq_self _ _) }
  refine ⟨fun
    | 0 => 0
    | 1 => s₁.toLinearMap
    | m + 2 => (contract r hU h m).toLinearMap, fun n x ↦ ?_⟩
  match n with
  | 0 => exact (zero_add _).trans (s₁.commutes x)
  | 1 => exact algebraMap_add_contract_d r hU h x (R.apply_symm_apply _)
  | m + 2 => exact d_contract_add_contract_d r hU h m x

/-! ### Ideals -/

/-- The ideals of the terms of the augmented Čech complex given by an ideal `I` of `A` and by an
ideal `J V` of the ring `P(V)` for every open `V`: in degree `m + 2` it consists of the cochains
whose coordinates belong to the ideals `J (⨅ k, U (σ k))`. For a morphism of schemes `e : E ⟶ X` and
`J V = RingHom.ker (e.app V).hom`, these are the cochains which vanish on `E`. -/
def cechIdeal (I : Ideal A) (J : ∀ V : Opens X, Ideal (P.obj (op V))) :
    ∀ n, Ideal ((cechAlgComplex r U hU).K n)
  | 0 => (⊤ : Ideal PUnit)
  | 1 => I
  | m + 2 => Ideal.comap (CechCochain.equivPi r U hU m).toRingHom <|
      Ideal.pi fun σ : Fin (m + 1) → ι ↦ J (⨅ k, U (σ k))

variable (I : Ideal A) (J : ∀ V : Opens X, Ideal (P.obj (op V)))

@[simp]
theorem cechIdeal_zero : cechIdeal r U hU I J 0 = ⊤ := (rfl)

@[simp]
theorem cechIdeal_one : cechIdeal r U hU I J 1 = I := (rfl)

/-- A cochain belongs to `cechIdeal r U hU I J` if and only if its coordinates belong to the ideals
`J (⨅ k, U (σ k))`. -/
@[simp]
theorem mem_cechIdeal_add_two (m : ℕ) (x : CechCochain r U hU m) :
    x ∈ cechIdeal r U hU I J (m + 2) ↔
      ∀ σ : Fin (m + 1) → ι, CechCochain.equivPi r U hU m x σ ∈ J (⨅ k, U (σ k)) := by
  exact Ideal.mem_comap.trans (Ideal.mem_pi _ _)

end TauCeti.Topology
