/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.EtaleBasis

/-!
# Étale bases for diagonal Breuil–Kisin–Fargues modules

A unit solution of the Frobenius equation in each coordinate gives an integral
basis of the étale realization, with explicit image in the Witt specialization.
-/

public section

noncomputable section

open CategoryTheory ModuleCat Module

universe u

namespace TauCeti.BKFModule

variable {A L B : Type u} [CommRing A] [CommRing L] [Algebra A L] [CommRing B]
  {φ : A →+* A} {ψ : B →+* B} {ϖ : A} (g : L →+* B)
  (hg : (g.comp (algebraMap A L)).comp φ = ψ.comp (g.comp (algebraMap A L)))
  (M : BKFModule φ L ϖ)

/-- Specialization carries a Frobenius eigenvector to an eigenvector with the
specialized eigenvalue, possibly zero. -/
theorem etaleModule_frobenius_of_eigenvector (x : M.carrier) (d : L)
    (hx : M.frobenius x = d • ExtendScalars.oneTmul (algebraMap A L) M.carrier x) :
    ((etaleModule g hg).obj M).frobenius
        (ExtendScalars.oneTmul (g.comp (algebraMap A L)) M.carrier x) =
      g d • ExtendScalars.oneTmul (g.comp (algebraMap A L)) M.carrier x := by
  rw [ExtendScalars.oneTmul_apply]
  refine (etaleModule_frobenius_one_tmul g hg M x).trans ?_
  let a := algebraMap A L
  let e := (extendScalarsComp a g).app M.carrier
  let t := ExtendScalars.oneTmul a M.carrier x
  refine (congrArg e.inv.hom (ExtendScalars.oneTmul_apply g _ _).symm).trans ?_
  erw [hx, (ExtendScalars.oneTmul g _).map_smulₛₗ d t, map_smul e.inv.hom]
  refine congrArg (g d • ·) ?_
  refine (congrArg e.inv.hom (extendScalarsComp_hom_app_oneTmul a g M.carrier x).symm).trans ?_
  exact (e.hom_inv_id_apply _).trans (ExtendScalars.oneTmul_apply _ _ _)

open TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [IsAlgClosed k]
  (j : L →+* WittVector p k)
  (hj : (j.comp (algebraMap A L)).comp φ =
    (_root_.WittVector.frobeniusEquiv p k).toRingHom.comp (j.comp (algebraMap A L)))

/-- A diagonal basis becomes a basis of invariant vectors after rescaling by
unit solutions of the scalar Frobenius equations. -/
theorem exists_etaleRealization_basis_of_diagonal {ι : Type*} (b : Basis ι A M.carrier)
    (d : ι → L) (hd : ∀ i, M.frobenius (b i) =
      d i • ExtendScalars.oneTmul (algebraMap A L) M.carrier (b i))
    (u : ι → (WittVector p k)ˣ)
    (hu : ∀ i, _root_.WittVector.frobenius (u i : WittVector p k) * j (d i) = u i) :
    ∃ t : Basis ι ℤ_[p] ((etaleRealization j hj).obj M), ∀ i,
      etaleRealizationι j hj M (t i) = (u i : WittVector p k) •
        ExtendScalars.oneTmul (j.comp (algebraMap A L)) M.carrier (b i) := by
  let c := j.comp (algebraMap A L)
  let a := (ExtendScalars.basis c b).unitsSMul u
  have ha (i : ι) : a i =
      (u i : WittVector p k) • ExtendScalars.oneTmul c M.carrier (b i) := by
    unfold a
    rw [Basis.unitsSMul_apply, ExtendScalars.basis_apply, Units.smul_def]
  have hf (i : ι) : ((etaleModule j hj).obj M).frobenius (a i) = a i := by
    rw [ha]
    erw [map_smulₛₗ, etaleModule_frobenius_of_eigenvector j hj M (b i) (d i) (hd i),
      ← mul_smul, hu]
    rfl
  obtain ⟨t, ht⟩ := FrobeniusModuleCat.exists_basis_fixedVectors (M := (etaleModule j hj).obj M)
    frobenius_padicConstants a padicConstants_injective
    (fun _ h ↦ frobenius_eq_self_iff.mp h) hf
  exact ⟨t, fun i ↦ (ht i).trans (ha i)⟩

end TauCeti.BKFModule
