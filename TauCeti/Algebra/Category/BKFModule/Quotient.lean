/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.Basic
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Quotient

/-!
# Torsion Breuil–Kisin–Fargues modules

Let `I` be a finitely generated ideal of `A` which contains a power of `ϖ` and whose images under
`A → L` and under `a ↦ φ(a)`, `A → L`, generate the same ideal of `L`; this holds for instance when
`φ(I) A = I`. Then `A ⧸ I`, with the Frobenius `a ↦ 1 ⊗ φ(a)`, is a Breuil–Kisin–Fargues module
(`TauCeti.BKFModule.quotient`): its linearization is the composite
`L ⊗_{A,φ} A ⧸ I ≅ L ⧸ φ(I) L = L ⧸ I L ≅ L ⊗_A A ⧸ I`, and `(A ⧸ I)[1/ϖ] = 0` is free. It is not
finite free when `I` is a proper nonzero ideal (`TauCeti.BKFModule.not_isFree_quotient`).

When `φ` fixes `ϖ`, this applies to `I = (ϖ ^ n)`. For `A = A_inf` and `ϖ = p` this gives the
torsion modules `A_inf/p ^ n`, and in particular `A_inf/p`, which are allowed by Definition 4.22 of
Bhatt, Morrow and Scholze but are not F-crystals.

## Main definitions

* `ModuleCat.extendScalarsQuotientRingHomIso f J`: the isomorphism `S ⊗_{R,f} R ⧸ J ≅ S ⧸ f(J) S`.
* `TauCeti.BKFModule.quotient`: the Breuil–Kisin–Fargues module `A ⧸ I`.

## Main results

* `TauCeti.BKFModule.quotient_frobenius_mk`: its Frobenius is `a ↦ 1 ⊗ φ(a)`.
* `TauCeti.BKFModule.subsingleton_localizedModule_quotient`: it vanishes after inverting `ϖ`.
* `TauCeti.BKFModule.not_isFree_quotient`: it is not finite free, for `I ≠ 0` and `I ≠ A`.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*, arXiv:1602.03148v3,
  Definition 4.22.
-/

public section

noncomputable section

open CategoryTheory
open scoped ChangeOfRings

universe u

namespace ModuleCat

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (J : Ideal R)

/-- Extension of scalars along any ring homomorphism `f : R → S` sends `R ⧸ J` to `S ⧸ f(J) S`.
This is `ModuleCat.extendScalarsQuotientIso` for the `R`-algebra structure on `S` given by `f`. -/
def extendScalarsQuotientRingHomIso :
    (extendScalars.{u, u, u} f).obj (of R (R ⧸ J)) ≅ of S (S ⧸ J.map f) :=
  letI := f.toAlgebra
  extendScalarsQuotientIso (S := S) J

@[simp]
theorem extendScalarsQuotientRingHomIso_hom_tmul (s : S) (r : R) :
    (extendScalarsQuotientRingHomIso f J).hom (s ⊗ₜ[R, f] Ideal.Quotient.mk J r) =
      Ideal.Quotient.mk _ (f r * s) :=
  letI := f.toAlgebra
  extendScalarsQuotientIso_hom_tmul (S := S) J s r

end ModuleCat

namespace TauCeti.BKFModule

variable {A : Type u} [CommRing A] {φ : A →+* A} {L : Type u} [CommRing L] [Algebra A L] {ϖ : A}
  {I : Ideal A}

variable (I) in
/-- The linearized Frobenius `L ⊗_{A,φ} A ⧸ I ≅ L ⧸ φ(I) L = L ⧸ I L ≅ L ⊗_A A ⧸ I`. -/
def quotientLinearization
    (hφ : I.map ((algebraMap A L).comp φ) = I.map (algebraMap A L)) :
    (ModuleCat.extendScalars ((algebraMap A L).comp φ)).obj (ModuleCat.of A (A ⧸ I)) ≅
      (ModuleCat.extendScalars (algebraMap A L)).obj (ModuleCat.of A (A ⧸ I)) :=
  ModuleCat.extendScalarsQuotientRingHomIso _ I ≪≫
    (Submodule.quotEquivOfEq _ _ hφ).toModuleIso ≪≫
      (ModuleCat.extendScalarsQuotientRingHomIso _ I).symm

/-- The linearized Frobenius of `A ⧸ I` sends `1 ⊗ a` to `1 ⊗ φ(a)`. -/
@[simp]
theorem quotientLinearization_hom_oneTmul
    (hφ : I.map ((algebraMap A L).comp φ) = I.map (algebraMap A L)) (a : A) :
    (quotientLinearization I hφ).hom
        (ModuleCat.ExtendScalars.oneTmul _ (ModuleCat.of A (A ⧸ I)) (Ideal.Quotient.mk I a)) =
      ModuleCat.ExtendScalars.oneTmul _ (ModuleCat.of A (A ⧸ I)) (Ideal.Quotient.mk I (φ a)) := by
  let i := ModuleCat.extendScalarsQuotientRingHomIso (algebraMap A L) I
  have h₁ := ModuleCat.extendScalarsQuotientRingHomIso_hom_tmul ((algebraMap A L).comp φ) I 1 a
  have h₂ := ModuleCat.extendScalarsQuotientRingHomIso_hom_tmul (algebraMap A L) I 1 (φ a)
  rw [ModuleCat.ExtendScalars.oneTmul_apply, ModuleCat.ExtendScalars.oneTmul_apply]
  -- Both sides have the class of `φ a` as their image in `L ⧸ I L`.
  refine (congrArg (fun x ↦ i.inv (Submodule.quotEquivOfEq _ _ hφ x)) h₁).trans ?_
  refine .trans ?_ ((congrArg i.inv h₂).symm.trans (i.hom_inv_id_apply _))
  exact congrArg i.inv (Submodule.quotEquivOfEq_mk _ _ hφ _)

/-- If `I` contains a power of `ϖ`, then `(A ⧸ I)[1/ϖ] = 0`. -/
theorem subsingleton_localizedModule_quotient (hϖ : ϖ ∈ I.radical) :
    Subsingleton (LocalizedModule (Submonoid.powers ϖ) (A ⧸ I)) := by
  obtain ⟨n, hn⟩ := hϖ
  refine LocalizedModule.subsingleton_iff.mpr fun m ↦ ⟨ϖ ^ n, ⟨n, rfl⟩, ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective m
  rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact I.mul_mem_right a hn

variable (hI : I.FG) (hφ : I.map ((algebraMap A L).comp φ) = I.map (algebraMap A L))
  (hϖ : ϖ ∈ I.radical)

/-- The **torsion Breuil–Kisin–Fargues module** `A ⧸ I`, with Frobenius `a ↦ 1 ⊗ φ(a)`, for a
finitely generated ideal `I` containing a power of `ϖ` with `φ(I) L = I L`. For `A = A_inf` and
`I = (p)` this is `A_inf/p`. -/
@[expose] def quotient : BKFModule φ L ϖ :=
  haveI : Module.FinitePresentation A (ModuleCat.of A (A ⧸ I)) :=
    Module.finitePresentation_of_surjective I.mkQ I.mkQ_surjective (by rwa [I.ker_mkQ])
  of (ModuleCat.of A (A ⧸ I))
    (haveI := subsingleton_localizedModule_quotient hϖ; Module.Free.of_subsingleton _ _)
    (quotientLinearization I hφ)

@[simp] theorem quotient_carrier :
    (quotient hI hφ hϖ).carrier = ModuleCat.of A (A ⧸ I) := (rfl)

theorem quotient_linearization :
    (quotient hI hφ hϖ).linearization = quotientLinearization I hφ :=
  haveI : Module.FinitePresentation A (ModuleCat.of A (A ⧸ I)) :=
    Module.finitePresentation_of_surjective I.mkQ I.mkQ_surjective (by rwa [I.ker_mkQ])
  of_linearization _ _ _

/-- The Frobenius of `A ⧸ I` is `a ↦ 1 ⊗ φ(a)`. -/
@[simp]
theorem quotient_frobenius_mk (a : A) :
    (quotient hI hφ hϖ).frobenius (Ideal.Quotient.mk I a) =
      ModuleCat.ExtendScalars.oneTmul (algebraMap A L) (ModuleCat.of A (A ⧸ I))
        (Ideal.Quotient.mk I (φ a)) :=
  ((quotient hI hφ hϖ).linearization_hom_oneTmul _).symm.trans <|
    (congrArg (fun e : (ModuleCat.extendScalars ((algebraMap A L).comp φ)).obj
        (ModuleCat.of A (A ⧸ I)) ≅ _ ↦
        e.hom (ModuleCat.ExtendScalars.oneTmul _ _ (Ideal.Quotient.mk I a)))
      (quotient_linearization hI hφ hϖ)).trans (quotientLinearization_hom_oneTmul hφ a)

/-- The torsion Breuil–Kisin–Fargues module `A ⧸ I` is not finite free, when `I` is a proper nonzero
ideal. -/
theorem not_isFree_quotient (h₀ : I ≠ ⊥) (h₁ : I ≠ ⊤) :
    ¬ isFree φ L ϖ (quotient hI hφ hϖ) := by
  intro (h : Module.Free A (A ⧸ I))
  have := Ideal.Quotient.nontrivial_iff.mpr h₁
  exact h₀ (I.annihilator_quotient.symm.trans (Module.annihilator_eq_bot.mpr inferInstance))

end TauCeti.BKFModule
