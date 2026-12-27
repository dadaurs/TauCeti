/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.EtaleRealization
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv
public import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Bases of the étale specialization

The transition between the base changed basis and its Frobenius image comes from
the localized coefficients in both directions. A basis of the étale realization
gives a fixed basis of the same specialization.
-/

public section

noncomputable section

open CategoryTheory ModuleCat Module
open scoped ChangeOfRings

universe u

namespace TauCeti.BKFModule

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {A L B : Type u} [CommRing A] [CommRing L] [Algebra A L] [CommRing B]
  {φ : A →+* A} {ψ : B ≃+* B} {ϖ : A} (g : L →+* B)
  (hg : (g.comp (algebraMap A L)).comp φ = (ψ : B →+* B).comp (g.comp (algebraMap A L)))
  (M : BKFModule φ L ϖ) {ι : Type*} (b : Basis ι A M.carrier)

private theorem repr_mem_range_of_map_basis [Finite ι]
    {X Y : Type*} [AddCommGroup X] [Module L X] [AddCommGroup Y] [Module B Y]
    (a : Basis ι L X) (d : Basis ι B Y) (u : X →ₛₗ[g] Y) (hu : ∀ i, u (a i) = d i)
    (x : X) (j : ι) : d.repr (u x) j ∈ Set.range g := by
  let := Fintype.ofFinite ι
  refine ⟨a.repr x j, ?_⟩
  conv_rhs => rw [← a.sum_repr x]
  simp only [map_sum u, map_smulₛₗ u, hu]
  exact (congrFun (d.repr_sum_self fun i ↦ g (a.repr x i)) j).symm

/-- Both transition matrices between the specialized basis and its Frobenius image
have entries defined over the localized coefficient ring. -/
theorem etaleModule_basis_transition [Finite ι] :
    let d := ExtendScalars.basis (g.comp (algebraMap A L)) b
    let N := (ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M.carrier
    let F : N ≃ₛₗ[(ψ : B →+* B)] N := ((etaleModule g hg).obj M).frobeniusEquiv
    (∀ i j, d.repr (F (d i)) j ∈ Set.range g) ∧
      ∀ i j, (d.mapₛₗ F).repr (d i) j ∈ Set.range g := by
  intro d N F
  let a := ExtendScalars.basis (algebraMap A L) b
  let a' := (ExtendScalars.basis ((algebraMap A L).comp φ) b).map M.linearization.toLinearEquiv
  let e := (ModuleCat.extendScalarsComp (algebraMap A L) g).app M.carrier
  let u := e.inv.hom.comp (ExtendScalars.oneTmul g ((ModuleCat.extendScalars
    (algebraMap A L)).obj M.carrier))
  have hu (i : ι) : u (a i) = d i := by
    rw [show a i = _ from ExtendScalars.basis_apply _ b i,
      show d i = _ from ExtendScalars.basis_apply _ b i]
    have he := ModuleCat.extendScalarsComp_hom_app_one_tmul (algebraMap A L) g M.carrier (b i)
    unfold u
    erw [LinearMap.comp_apply, ExtendScalars.oneTmul_apply, ExtendScalars.oneTmul_apply,
      ExtendScalars.oneTmul_apply]
    exact (congrArg e.inv he.symm).trans (ConcreteCategory.congr_hom e.hom_inv_id _)
  have hu' (i : ι) : u (a' i) = (d.mapₛₗ F) i := by
    rw [Basis.mapₛₗ_apply, show F (d i) = _ from
      FrobeniusModuleCat.frobeniusEquiv_apply _ _, show d i = _ from ExtendScalars.basis_apply _ b i]
    have he := etaleModule_frobenius_one_tmul g hg M (b i)
    have ha' : a' i = M.frobenius (b i) := by
      unfold a'
      rw [Basis.map_apply, ExtendScalars.basis_apply]
      exact M.linearization_hom_oneTmul _
    rw [ha']
    unfold u
    erw [LinearMap.comp_apply, ExtendScalars.oneTmul_apply, ExtendScalars.oneTmul_apply]
    exact he.symm
  constructor
  · intro i j
    rw [← Basis.mapₛₗ_apply d F, ← hu']
    exact repr_mem_range_of_map_basis g a d u hu _ _
  · intro i j
    rw [← hu]
    exact repr_mem_range_of_map_basis g a' (d.mapₛₗ F) u hu' _ _

open TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [IsAlgClosed k]
  (j : L →+* WittVector p k)
  (hj : (j.comp (algebraMap A L)).comp φ =
    (_root_.WittVector.frobeniusEquiv p k).toRingHom.comp (j.comp (algebraMap A L)))
  {κ : Type*} (t : Basis κ ℤ_[p] ((etaleRealization j hj).obj M))

/-- The basis of the common specialization induced by an integral étale basis. -/
def etaleRealizationBasis :
    Basis κ (WittVector p k) ((ModuleCat.extendScalars (j.comp (algebraMap A L))).obj M.carrier) :=
  (ExtendScalars.basis (padicConstants p k) t).map
    (etaleRealizationComparison j hj M).toLinearEquiv

@[simp]
theorem etaleRealizationBasis_apply (i : κ) :
    etaleRealizationBasis M j hj t i = etaleRealizationι j hj M (t i) := by
  unfold etaleRealizationBasis
  rw [Basis.map_apply, ExtendScalars.basis_apply, ExtendScalars.oneTmul_apply]
  exact (etaleRealizationComparison_hom_tmul j hj M 1 (t i)).trans (one_smul _ _)

theorem frobenius_etaleRealizationBasis (i : κ) :
    ((etaleModule j hj).obj M).frobenius (etaleRealizationBasis M j hj t i) =
      etaleRealizationBasis M j hj t i := by
  erw [etaleRealizationBasis_apply]
  exact ((etaleModule j hj).obj M).frobenius_fixedVectorsι _ frobenius_padicConstants (t i)

end TauCeti.BKFModule
