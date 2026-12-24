/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.Topology.Sheaves.Presheaf
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic

import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import TauCeti.Algebra.Category.Grp.Preadditive
import TauCeti.CategoryTheory.Thin

/-!
# The Čech complex of a family of opens in coordinates

Let `P` be a presheaf of abelian groups on a topological space `X`, and let `U : ι → Opens X` be a
family of opens. The Čech complex of `P` for `U` is defined by categorical products, both of the
groups of sections and of the opens. This file writes it in coordinates: a cochain of degree `n` is
a function which assigns to every `σ : Fin (n + 1) → ι` a section of `P` over the intersection
`⨅ k, U (σ k)`, and the differential is the alternating sum of the restrictions. So the exactness of
the Čech complex is a statement about functions, in which the sections can be manipulated as
elements.

## Main definitions

* `TauCeti.Topology.cechDifferential`: the alternating sum of the restrictions, on functions
  `σ ↦ P (⨅ k, U (σ k))`.
* `TauCeti.Topology.cechXAddEquiv`: the coordinates of a Čech cochain.

## Main results

* `TauCeti.Topology.cechXAddEquiv_d`: in coordinates, the differential of the Čech complex is
  `cechDifferential`.
* `TauCeti.Topology.exactAt_cechComplexFunctor_iff`: the Čech complex is exact in degree `n + 1` if
  and only if `cechDifferential P U n` and `cechDifferential P U (n + 1)` are exact as functions.

## References

* [The Stacks Project, Section 01ED](https://stacks.math.columbia.edu/tag/01ED), for the Čech
  complex of a presheaf.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.CategoryTheory

universe v u

namespace TauCeti.Topology

variable {X : TopCat.{v}} (P : X.Presheaf AddCommGrpCat.{u}) {ι : Type u} (U : ι → Opens X)

/-- The Čech differential of a presheaf of abelian groups `P` for a family `U` of opens, on
cochains which are functions `σ ↦ P (⨅ k, U (σ k))`: the value of `d x` at `τ : Fin (n + 2) → ι` is
the alternating sum over `m` of the restrictions of the values of `x` at `τ` without its entry
`τ m`. -/
def cechDifferential (n : ℕ) : (∀ σ : Fin (n + 1) → ι, P.obj (op (⨅ k, U (σ k)))) →+
    ∀ τ : Fin (n + 2) → ι, P.obj (op (⨅ k, U (τ k))) :=
  AddMonoidHom.mk' (fun x τ ↦ ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) •
    P.map (homOfLE (le_iInf_comp (fun k ↦ U (τ k)) m.succAbove)).op (x (τ ∘ m.succAbove)))
    fun x y ↦ funext fun τ ↦ by simp [Finset.sum_add_distrib]

/-- The coordinates of the Čech differential. -/
theorem cechDifferential_apply (n : ℕ) (x : ∀ σ : Fin (n + 1) → ι, P.obj (op (⨅ k, U (σ k))))
    (τ : Fin (n + 2) → ι) :
    cechDifferential P U n x τ = ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) •
      P.map (homOfLE (le_iInf_comp (fun k ↦ U (τ k)) m.succAbove)).op (x (τ ∘ m.succAbove)) :=
  (rfl)

variable {P} in
/-- The Čech differential is natural in the presheaf. -/
theorem cechDifferential_naturality {Q : X.Presheaf AddCommGrpCat.{u}} (α : P ⟶ Q) (n : ℕ)
    (x : ∀ σ : Fin (n + 1) → ι, P.obj (op (⨅ k, U (σ k)))) :
    cechDifferential Q U n (fun σ ↦ α.app _ (x σ)) =
      fun τ ↦ α.app _ (cechDifferential P U n x τ) := by
  funext τ
  simp only [cechDifferential_apply, map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun m _ ↦ congrArg _ (NatTrans.naturality_apply α _ _).symm

/-- The coordinates of a Čech cochain of degree `n`: the family of its components, which are
sections of `P` over the intersections `⨅ k, U (σ k)`. -/
def cechXAddEquiv (n : ℕ) : ((cechComplexFunctor U).obj P).X n ≃+
    ∀ σ : Fin (n + 1) → ι, P.obj (op (⨅ k, U (σ k))) :=
  (cechXIso U P n).addCommGroupIsoToAddEquiv.trans <|
    AddEquiv.mk' ((Concrete.productEquiv _).trans <| Equiv.piCongrRight fun σ ↦
      (P.mapIso (Iso.op {
        hom := Pi.lift fun k ↦ homOfLE (iInf_le (fun k ↦ U (σ k)) k)
        inv := homOfLE (le_iInf fun k ↦ (Pi.π (fun k ↦ U (σ k)) k).le) })
        ).addCommGroupIsoToAddEquiv.toEquiv)
      fun x y ↦ funext fun σ ↦ by simp

/-- The coordinate of a Čech cochain at `σ` is its component in the group of sections over the
product `∏ᶜ fun k ↦ U (σ k)`, read as a section over the intersection. -/
theorem cechXAddEquiv_apply (n : ℕ) (x : ((cechComplexFunctor U).obj P).X n)
    (σ : Fin (n + 1) → ι) :
    cechXAddEquiv P U n x σ = P.map (Pi.lift fun k ↦ homOfLE (iInf_le (fun k ↦ U (σ k)) k)).op
      (Pi.π (fun σ : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun k ↦ U (σ k)))) σ
        ((cechXIso U P n).hom x)) :=
  congrArg _ (Concrete.productEquiv_apply_apply _ _ _)

/-- In coordinates, the differential of the Čech complex is `cechDifferential`. -/
theorem cechXAddEquiv_d (n : ℕ) (x : ((cechComplexFunctor U).obj P).X n) :
    cechXAddEquiv P U (n + 1) (((cechComplexFunctor U).obj P).d n (n + 1) x) =
      cechDifferential P U n (cechXAddEquiv P U n x) := by
  funext τ
  have h := ConcreteCategory.congr_hom (cechComplexFunctor_obj_d_comp_cechXIso_hom_π U P n τ) x
  rw [AddCommGrpCat.sum_apply] at h
  simp only [ConcreteCategory.comp_apply, AddCommGrpCat.hom_zsmul, AddMonoidHom.smul_apply] at h
  rw [cechXAddEquiv_apply, cechDifferential_apply, h, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_zsmul, cechXAddEquiv_apply]
  exact congrArg _ (P.map_map_apply_eq_map_map_apply _ _ _ _ _)

/-- The composition of two successive Čech differentials is zero. -/
@[simp]
theorem cechDifferential_cechDifferential (n : ℕ)
    (x : ∀ σ : Fin (n + 1) → ι, P.obj (op (⨅ k, U (σ k)))) :
    cechDifferential P U (n + 1) (cechDifferential P U n x) = 0 := by
  obtain ⟨x, rfl⟩ := (cechXAddEquiv P U n).surjective x
  rw [← cechXAddEquiv_d, ← cechXAddEquiv_d, ← ConcreteCategory.comp_apply,
    HomologicalComplex.d_comp_d]
  exact map_zero _

/-- The Čech complex of `P` for a family `U` of opens is exact in degree `n + 1` if and only if
every family of sections over the intersections `⨅ k, U (σ k)` whose alternating sum of restrictions
vanishes is itself an alternating sum of restrictions. -/
theorem exactAt_cechComplexFunctor_iff (n : ℕ) :
    ((cechComplexFunctor U).obj P).ExactAt (n + 1) ↔
      Function.Exact (cechDifferential P U n) (cechDifferential P U (n + 1)) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
    ShortComplex.ab_exact_iff_function_exact]
  exact (Function.Exact.iff_of_ladder_addEquiv (cechXAddEquiv P U n) (cechXAddEquiv P U (n + 1))
    (cechXAddEquiv P U (n + 2)) (AddMonoidHom.ext fun x ↦ (cechXAddEquiv_d P U n x).symm)
    (AddMonoidHom.ext fun x ↦ (cechXAddEquiv_d P U (n + 1) x).symm)).symm

end TauCeti.Topology
