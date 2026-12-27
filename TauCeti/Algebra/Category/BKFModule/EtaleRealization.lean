/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.Etale
public import TauCeti.Algebra.Category.FrobeniusModuleCat.FixedVectors.WittVector
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Integral étale realization of Breuil–Kisin–Fargues modules

For a Frobenius-compatible specialization to the Witt vectors of an algebraically closed
field, the fixed vectors in the specialized module form a finite module over the
`p`-adic integers. The comparison recovers the specialized module, including torsion.

## References

* Bhatt, Morrow and Scholze, _Integral p-adic Hodge theory_, Lemma 4.26.
-/

public section

noncomputable section

open CategoryTheory
open scoped ChangeOfRings

universe u

namespace TauCeti.BKFModule

open TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {A L k : Type u} [CommRing A] [CommRing L] [Algebra A L]
  [Field k] [CharP k p] [IsAlgClosed k] {φ : A →+* A} {ϖ : A}
  (g : L →+* WittVector p k)
  (hg : (g.comp (algebraMap A L)).comp φ =
    (_root_.WittVector.frobeniusEquiv p k).toRingHom.comp (g.comp (algebraMap A L)))

/-- Étale realization takes invariants of Witt Frobenius after extension of scalars. -/
@[expose] def etaleRealization : BKFModule φ L ϖ ⥤ ModuleCat.{u} ℤ_[p] :=
  etaleModule g hg ⋙
    FrobeniusModuleCat.fixedVectors (padicConstants p k) frobenius_padicConstants

variable (M : BKFModule φ L ϖ)

instance finite_etaleRealization : Module.Finite ℤ_[p] ((etaleRealization g hg).obj M) := by
  let X := (etaleModule g hg).obj M
  let Y := (FrobeniusModuleCat.wittVectorDescent p k).inverse.obj
    ⟨X, FrobeniusModuleCat.isFG_iff.mpr inferInstance⟩
  exact (ModuleCat.isFG_iff _).mp Y.property

/-- The realization is free precisely when the Witt specialization is free. -/
theorem free_etaleRealization_iff :
    Module.Free ℤ_[p] ((etaleRealization g hg).obj M) ↔
      Module.Free (WittVector p k)
        ((ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M.carrier) :=
  FrobeniusModuleCat.free_wittFixedVectors_iff p k ((etaleModule g hg).obj M)

instance free_etaleRealization [Module.Free A M.carrier] :
    Module.Free ℤ_[p] ((etaleRealization g hg).obj M) :=
  (free_etaleRealization_iff g hg M).mpr inferInstance

/-- The inclusion of the invariant vectors into the Witt specialization. -/
@[expose] def etaleRealizationι :
    (etaleRealization g hg).obj M →ₛₗ[padicConstants p k]
      (ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M.carrier :=
  ((etaleModule g hg).obj M).fixedVectorsι _ frobenius_padicConstants

/-- The canonical integral reconstruction, natural in the Breuil–Kisin–Fargues module. -/
def etaleRealizationComparison :
    (ModuleCat.extendScalars.{0, u, u} (padicConstants p k)).obj ((etaleRealization g hg).obj M) ≅
      (ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M.carrier :=
  @asIso _ _ _ _ (((etaleModule g hg).obj M).fixedVectorsComparison (padicConstants p k)
    frobenius_padicConstants)
    (FrobeniusModuleCat.isIso_wittFixedVectorsComparison p k ((etaleModule g hg).obj M))

@[simp]
theorem etaleRealizationComparison_hom_tmul (w : WittVector p k)
    (x : (etaleRealization g hg).obj M) :
    (etaleRealizationComparison g hg M).hom (w ⊗ₜ[ℤ_[p],padicConstants p k] x) =
      w • etaleRealizationι g hg M x := by
  exact FrobeniusModuleCat.fixedVectorsComparison_tmul _ _ ((etaleModule g hg).obj M) w x

variable {M} {N : BKFModule φ L ϖ}

theorem etaleRealizationComparison_naturality (f : M ⟶ N) :
    (ModuleCat.extendScalars (padicConstants p k)).map ((etaleRealization g hg).map f) ≫
        (etaleRealizationComparison g hg N).hom =
      (etaleRealizationComparison g hg M).hom ≫
        (ModuleCat.extendScalars (g.comp (algebraMap A L))).map f.hom.hom := by
  exact (FrobeniusModuleCat.fixedVectorsComparison_naturality _ frobenius_padicConstants
    ((etaleModule g hg).map f)).trans (congrArg (_ ≫ ·) (etaleModule_map_hom_f g hg f))

/-- A free BKF module and its étale realization have the same rank. -/
theorem finrank_etaleRealization (M : BKFModule φ L ϖ) [Module.Free A M.carrier] :
    Module.finrank ℤ_[p] ((etaleRealization g hg).obj M) = Module.finrank A M.carrier := by
  have := (g.comp (algebraMap A L)).domain_nontrivial
  let := (padicConstants p k).toAlgebra
  let := (g.comp (algebraMap A L)).toAlgebra
  refine (Module.finrank_baseChange (R := WittVector p k) (S := ℤ_[p])
    (M' := (etaleRealization g hg).obj M)).symm.trans ?_
  refine (etaleRealizationComparison g hg M).toLinearEquiv.finrank_eq.trans ?_
  exact Module.finrank_baseChange (R := WittVector p k) (S := A) (M' := M.carrier)

/-- When the coefficient map is injective, étale realization separates morphisms
into free BKF modules. The source need not be free. -/
theorem etaleRealization_map_injective [Module.Free A N.carrier]
    (hinj : Function.Injective (g.comp (algebraMap A L))) :
    Function.Injective (fun f : M ⟶ N ↦ (etaleRealization g hg).map f) := by
  intro α β h
  have he : (ModuleCat.extendScalars (g.comp (algebraMap A L))).map α.hom.hom =
      (ModuleCat.extendScalars (g.comp (algebraMap A L))).map β.hom.hom := by
    rw [← cancel_epi (etaleRealizationComparison g hg M).hom,
      ← etaleRealizationComparison_naturality, ← etaleRealizationComparison_naturality]
    exact congrArg (fun u ↦ (ModuleCat.extendScalars (padicConstants p k)).map u ≫ _) h
  let := (g.comp (algebraMap A L)).toAlgebra
  have : FaithfulSMul A (WittVector p k) := (faithfulSMul_iff_algebraMap_injective A _).2 hinj
  exact hom_ext <| ModuleCat.hom_ext <|
    (LinearMap.baseChange_inj (S := WittVector p k) (f := α.hom.hom.hom)
      (g := β.hom.hom.hom)).mp <| congrArg ModuleCat.Hom.hom he

/-- Surjections induce surjections on the integral étale realizations. -/
theorem etaleRealization_map_surjective {f : M ⟶ N} (hf : Function.Surjective f.hom.hom) :
    Function.Surjective ((etaleRealization g hg).map f) := by
  apply FrobeniusModuleCat.fixedVectors_map_surjective (g := (etaleModule g hg).map f)
    (IsLocalRing.maximalIdeal _).fg_of_isNoetherianRing (p := p) (f := 1)
    one_ne_zero (fun x ↦ by rw [pow_one]; exact _root_.WittVector.residue_frobenius x)
    frobenius_padicConstants
  rw [etaleModule_map_hom_f]
  let := (g.comp (algebraMap A L)).toAlgebra
  exact LinearMap.lTensor_surjective (WittVector p k) hf

end TauCeti.BKFModule
