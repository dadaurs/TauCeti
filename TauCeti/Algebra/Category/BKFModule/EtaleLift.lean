/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.EtaleRealization

/-!
# Lifting maps on the étale realization to the Witt specialization

A linear map over the p-adic integers on the étale realizations extends uniquely
to a Frobenius-equivariant map on the integral Witt specializations. This step
does not require freeness or injectivity of the coefficient map.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti.BKFModule

open TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {A L k : Type u} [CommRing A] [CommRing L] [Algebra A L]
  [Field k] [CharP k p] [IsAlgClosed k] {φ : A →+* A} {ϖ : A}
  (g : L →+* WittVector p k)
  (hg : (g.comp (algebraMap A L)).comp φ =
    (_root_.WittVector.frobeniusEquiv p k).toRingHom.comp (g.comp (algebraMap A L)))
  {M N P : BKFModule φ L ϖ}

private theorem etaleModule_map_fixedVectors_bijective :
    Function.Bijective (fun u : (etaleModule g hg).obj M ⟶ (etaleModule g hg).obj N ↦
      (FrobeniusModuleCat.fixedVectors (padicConstants p k) frobenius_padicConstants).map u) :=
  ((etaleModule g hg).obj M).fixedVectors_map_bijective_of_finite
    (IsNoetherian.noetherian _) (p := p) (f := 1) one_ne_zero
    (fun x ↦ by rw [pow_one]; exact _root_.WittVector.residue_frobenius x)
    frobenius_padicConstants padicConstants_injective (fun _ h ↦ frobenius_eq_self_iff.mp h)
    ((etaleModule g hg).obj N)

/-- Any map of étale realizations is induced by a map of the specialized Frobenius modules. -/
theorem exists_etaleModule_map_fixedVectors
    (w : (etaleRealization g hg).obj M ⟶ (etaleRealization g hg).obj N) :
    ∃ u : (etaleModule g hg).obj M ⟶ (etaleModule g hg).obj N,
      (FrobeniusModuleCat.fixedVectors (padicConstants p k) frobenius_padicConstants).map u = w :=
  (etaleModule_map_fixedVectors_bijective g hg (M := M) (N := N)).surjective w

/-- The canonical lift of a map of étale realizations to the Witt specializations. -/
def etaleLift (w : (etaleRealization g hg).obj M ⟶ (etaleRealization g hg).obj N) :
    (etaleModule g hg).obj M ⟶ (etaleModule g hg).obj N :=
  (exists_etaleModule_map_fixedVectors g hg w).choose

@[simp]
theorem fixedVectors_map_etaleLift
    (w : (etaleRealization g hg).obj M ⟶ (etaleRealization g hg).obj N) :
    (FrobeniusModuleCat.fixedVectors (padicConstants p k) frobenius_padicConstants).map
      (etaleLift g hg w) = w :=
  (exists_etaleModule_map_fixedVectors g hg w).choose_spec

/-- A lift is determined by its restriction to invariant vectors. -/
theorem etaleLift_unique (w : (etaleRealization g hg).obj M ⟶ (etaleRealization g hg).obj N)
    (u : (etaleModule g hg).obj M ⟶ (etaleModule g hg).obj N)
    (h : (FrobeniusModuleCat.fixedVectors (padicConstants p k) frobenius_padicConstants).map u =
      w) :
    u = etaleLift g hg w :=
  (etaleModule_map_fixedVectors_bijective g hg (M := M) (N := N)).injective
    (h.trans (fixedVectors_map_etaleLift g hg w).symm)

@[simp]
theorem etaleLift_id (M : BKFModule φ L ϖ) :
    etaleLift g hg (𝟙 ((etaleRealization g hg).obj M)) = 𝟙 _ :=
  (etaleLift_unique g hg _ _ (CategoryTheory.Functor.map_id _ _)).symm

@[simp]
theorem etaleLift_comp (w : (etaleRealization g hg).obj M ⟶ (etaleRealization g hg).obj N)
    (v : (etaleRealization g hg).obj N ⟶ (etaleRealization g hg).obj P) :
    etaleLift g hg (w ≫ v) = etaleLift g hg w ≫ etaleLift g hg v := by
  symm
  apply etaleLift_unique
  erw [CategoryTheory.Functor.map_comp, fixedVectors_map_etaleLift, fixedVectors_map_etaleLift]
  rfl

@[simp]
theorem etaleLift_map (f : M ⟶ N) :
    etaleLift g hg ((etaleRealization g hg).map f) = (etaleModule g hg).map f :=
  (etaleLift_unique g hg _ _ rfl).symm

@[simp]
theorem etaleLift_apply_ι
    (w : (etaleRealization g hg).obj M ⟶ (etaleRealization g hg).obj N)
    (x : (etaleRealization g hg).obj M) :
    (etaleLift g hg w).hom.f (etaleRealizationι g hg M x) = etaleRealizationι g hg N (w x) := by
  have h := FrobeniusModuleCat.fixedVectorsι_map (padicConstants p k)
    frobenius_padicConstants (etaleLift g hg w) x
  rw [fixedVectors_map_etaleLift] at h
  exact h.symm

/-- The lift is scalar extension of the given map under the integral reconstruction. -/
theorem etaleRealizationComparison_naturality_etaleLift
    (w : (etaleRealization g hg).obj M ⟶ (etaleRealization g hg).obj N) :
    (ModuleCat.extendScalars (padicConstants p k)).map w ≫
        (etaleRealizationComparison g hg N).hom =
      (etaleRealizationComparison g hg M).hom ≫ (etaleLift g hg w).hom.f := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext_on_range
    (ModuleCat.ExtendScalars.span_range_oneTmul (padicConstants p k) _) fun x ↦ ?_
  change (etaleRealizationComparison g hg N).hom
    ((ModuleCat.extendScalars (padicConstants p k)).map w
      (ModuleCat.ExtendScalars.oneTmul _ _ x)) =
    (etaleLift g hg w).hom.f ((etaleRealizationComparison g hg M).hom
      (ModuleCat.ExtendScalars.oneTmul _ _ x))
  erw [ModuleCat.ExtendScalars.map_oneTmul, ModuleCat.ExtendScalars.oneTmul_apply,
    ModuleCat.ExtendScalars.oneTmul_apply, etaleRealizationComparison_hom_tmul,
    etaleRealizationComparison_hom_tmul, one_smul, one_smul, etaleLift_apply_ι]

end TauCeti.BKFModule
