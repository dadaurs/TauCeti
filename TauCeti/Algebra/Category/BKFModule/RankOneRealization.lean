/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.EtaleRealization
public import TauCeti.Algebra.Category.BKFModule.RankOne

/-!
# Étale realization in rank one

In the basis induced by the standard generator of a rank-one BKF module, the
specialized Frobenius acts by the target Frobenius times the image of the multiplier.
This identifies the integral étale realization with the solutions of a scalar equation.
-/

public section

noncomputable section

open CategoryTheory ModuleCat
open scoped ChangeOfRings

universe u

namespace TauCeti.BKFModule

variable {A L B : Type u} [CommRing A] [CommRing L] [Algebra A L] [CommRing B]
  {φ : A →+* A} {ψ : B →+* B} {ϖ : A} (g : L →+* B)
  (hg : (g.comp (algebraMap A L)).comp φ = ψ.comp (g.comp (algebraMap A L)))

/-- The standard basis identifies the specialized rank-one module with the target ring. -/
def rankOneSpecialization (c : A →+* B) :
    B ≃ₗ[B] (ModuleCat.extendScalars c).obj (ModuleCat.of A A) :=
  (Module.Basis.singleton Unit B).equiv
    (ExtendScalars.basis c (M := ModuleCat.of A A) (Module.Basis.singleton Unit A))
    (Equiv.refl Unit)

theorem rankOneSpecialization_one (c : A →+* B) :
    rankOneSpecialization c 1 = ExtendScalars.oneTmul c (ModuleCat.of A A) (1 : A) := by
  unfold rankOneSpecialization
  rw [← Module.Basis.singleton_apply Unit B (), Module.Basis.equiv_apply,
    ExtendScalars.basis_apply, Module.Basis.singleton_apply]

variable (ϖ) (u : Lˣ)

/-- Frobenius on the distinguished generator multiplies it by the specialized unit. -/
theorem etaleModule_rankOne_frobenius_one :
    ((etaleModule g hg).obj (rankOne φ ϖ u)).frobenius
        (rankOneSpecialization (g.comp (algebraMap A L)) 1) =
      g u • rankOneSpecialization (g.comp (algebraMap A L)) 1 := by
  rw [rankOneSpecialization_one, ExtendScalars.oneTmul_apply]
  refine (etaleModule_frobenius_one_tmul g hg (rankOne φ ϖ u) (1 : A)).trans ?_
  let a := algebraMap A L
  let e := (extendScalarsComp a g).app (ModuleCat.of A A)
  let t := ExtendScalars.oneTmul a (ModuleCat.of A A) (1 : A)
  have ht : (rankOne φ ϖ u).frobenius (1 : A) = (u : L) • t := by
    rw [rankOne_frobenius_apply, map_one]
  refine (congrArg e.inv.hom (ExtendScalars.oneTmul_apply g _ _).symm).trans ?_
  erw [ht, (ExtendScalars.oneTmul g _).map_smulₛₗ (u : L) t, map_smul e.inv.hom]
  refine congrArg (g u • ·) ?_
  refine (congrArg e.inv.hom (extendScalarsComp_hom_app_oneTmul a g (ModuleCat.of A A)
    (1 : A)).symm).trans ?_
  exact (e.hom_inv_id_apply _).trans (ExtendScalars.oneTmul_apply _ _ _)

/-- In the distinguished basis the specialized Frobenius is the target Frobenius
followed by multiplication by the image of the rank-one parameter. -/
theorem etaleModule_rankOne_frobenius (b : B) :
    ((etaleModule g hg).obj (rankOne φ ϖ u)).frobenius
        (rankOneSpecialization (g.comp (algebraMap A L)) b) =
      rankOneSpecialization (g.comp (algebraMap A L)) (ψ b * g u) := by
  let e := rankOneSpecialization (g.comp (algebraMap A L))
  have he (b : B) : e b = b • e 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  erw [he b, map_smulₛₗ, etaleModule_rankOne_frobenius_one, he (ψ b * g u), mul_smul]
  rfl

open TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [IsAlgClosed k]
  (j : L →+* WittVector p k)
  (hj : (j.comp (algebraMap A L)).comp φ =
    (_root_.WittVector.frobeniusEquiv p k).toRingHom.comp (j.comp (algebraMap A L)))

/-- A unit solution to the scalar Frobenius equation gives a basis of the entire
integral étale realization, with the indicated image inside the Witt extension. -/
theorem exists_etaleRealization_rankOne_equiv (b : (WittVector p k)ˣ)
    (hb : _root_.WittVector.frobenius (b : WittVector p k) * j u = b) :
    ∃ e : ℤ_[p] ≃ₗ[ℤ_[p]] (etaleRealization j hj).obj (rankOne φ ϖ u),
      ∀ z, etaleRealizationι j hj _ (e z) =
        rankOneSpecialization (j.comp (algebraMap A L))
          (padicConstants p k z * (b : WittVector p k)) := by
  let X := (etaleModule j hj).obj (rankOne φ ϖ u)
  let t := rankOneSpecialization (j.comp (algebraMap A L))
  have ht (w : WittVector p k) :
      X.frobenius (t w) = t (_root_.WittVector.frobenius w * j u) :=
    etaleModule_rankOne_frobenius ϖ j hj u w
  let i : ℤ_[p] →ₛₗ[padicConstants p k] X.carrier :=
    { toFun := fun z ↦ t (padicConstants p k z * (b : WittVector p k))
      map_add' := fun x y ↦ by rw [map_add (padicConstants p k), add_mul, map_add t]; rfl
      map_smul' := fun x y ↦ by
        change t (padicConstants p k (x * y) * (b : WittVector p k)) = padicConstants p k x • t _
        rw [map_mul (padicConstants p k), mul_assoc, ← map_smul t, smul_eq_mul] }
  have hi (z : ℤ_[p]) : X.frobenius (i z) = i z := by
    refine (ht (padicConstants p k z * (b : WittVector p k))).trans ?_
    change t (_root_.WittVector.frobenius (padicConstants p k z * (b : WittVector p k))
      * j u) = t _
    rw [map_mul _root_.WittVector.frobenius, frobenius_padicConstants, mul_assoc, hb]
  let l := FrobeniusModuleCat.fixedVectorsLift (M := X) frobenius_padicConstants i hi
  have hl (z : ℤ_[p]) : X.fixedVectorsι _ frobenius_padicConstants (l z) =
      t (padicConstants p k z * (b : WittVector p k)) :=
    FrobeniusModuleCat.fixedVectorsι_fixedVectorsLift _ i hi z
  refine ⟨LinearEquiv.ofBijective l ⟨?_, ?_⟩, hl⟩
  · intro x y h
    have he := (hl x).symm.trans ((congrArg (X.fixedVectorsι _ frobenius_padicConstants) h).trans
      (hl y))
    exact padicConstants_injective (b.mul_left_inj.mp (t.injective he))
  · intro y
    let w := X.fixedVectorsι _ frobenius_padicConstants y
    obtain ⟨a, ha⟩ := t.surjective w
    obtain ⟨r, rfl⟩ := (IsUnit.isUnit_iff_mulRight_bijective.mp b.isUnit).2 a
    have he : _root_.WittVector.frobenius (r * (b : WittVector p k)) * j u =
        r * (b : WittVector p k) := by
      apply t.injective
      rw [← ht, ha]
      exact X.frobenius_fixedVectorsι _ frobenius_padicConstants y
    rw [map_mul, mul_assoc, hb, b.mul_left_inj] at he
    obtain ⟨z, rfl⟩ := frobenius_eq_self_iff.mp he
    exact ⟨z, X.fixedVectorsι_injective _ frobenius_padicConstants ((hl z).trans ha)⟩

end TauCeti.BKFModule
