/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.EtaleTensor

/-!
# Monoidal coherence of integral étale realization

The inclusion of invariant vectors in their Witt specialization detects
naturality and coherence of the tensor comparison.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct

universe u

namespace TauCeti.BKFModule

open TauCeti.WittVector

variable {A L : Type u} [CommRing A] [CommRing L] [Algebra A L] {φ : A →+* A} {ϖ : A}
  {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [IsAlgClosed k]
  (g : L →+* WittVector p k)
  (hg : (g.comp (algebraMap A L)).comp φ =
    (_root_.WittVector.frobeniusEquiv p k).toRingHom.comp (g.comp (algebraMap A L)))
  {M N P Q : BKFModule φ L ϖ}

/-- Applying a morphism to an invariant vector applies its Witt specialization. -/
theorem etaleRealizationι_map (f : M ⟶ N) (x : (etaleRealization g hg).obj M) :
    etaleRealizationι g hg N ((etaleRealization g hg).map f x) =
      (ModuleCat.extendScalars (g.comp (algebraMap A L))).map f.hom.hom
        (etaleRealizationι g hg M x) := by
  have h := FrobeniusModuleCat.fixedVectorsι_map (padicConstants p k) frobenius_padicConstants
    ((etaleModule g hg).map f) x
  rw [etaleModule_map_hom_f] at h
  exact h

private theorem tensor_apply (x : (etaleRealization g hg).obj M)
    (y : (etaleRealization g hg).obj N) :
    etaleRealizationι g hg (M ⊗ N) ((etaleRealizationTensorIso g hg M N).hom (x ⊗ₜ[ℤ_[p]] y)) =
      μ (ModuleCat.extendScalars (g.comp (algebraMap A L))) M.carrier N.carrier
        ((etaleRealizationι g hg M x) ⊗ₜ[WittVector p k] (etaleRealizationι g hg N y)) :=
  fixedVectorsι_etaleRealizationTensorIso_hom g hg M N x y

/-- Naturality in both BKF modules, with no freeness hypothesis. -/
theorem etaleRealizationTensorIso_naturality (f : M ⟶ P) (l : N ⟶ Q) :
    ModuleCat.ofHom (TensorProduct.map ((etaleRealization g hg).map f).hom
      ((etaleRealization g hg).map l).hom) ≫ (etaleRealizationTensorIso g hg P Q).hom =
    (etaleRealizationTensorIso g hg M N).hom ≫ (etaleRealization g hg).map (f ⊗ₘ l) := by
  refine ModuleCat.hom_ext <| TensorProduct.ext' fun x y ↦ ?_
  apply ((etaleModule g hg).obj (P ⊗ Q)).fixedVectorsι_injective (padicConstants p k)
    frobenius_padicConstants
  change etaleRealizationι g hg (P ⊗ Q) ((etaleRealizationTensorIso g hg P Q).hom
    (((etaleRealization g hg).map f x) ⊗ₜ[ℤ_[p]] ((etaleRealization g hg).map l y))) =
    etaleRealizationι g hg (P ⊗ Q) ((etaleRealization g hg).map (f ⊗ₘ l)
      ((etaleRealizationTensorIso g hg M N).hom (x ⊗ₜ[ℤ_[p]] y)))
  rw [tensor_apply, etaleRealizationι_map, etaleRealizationι_map, etaleRealizationι_map,
    tensor_apply]
  have h := ConcreteCategory.congr_hom
    (μ_natural (ModuleCat.extendScalars (g.comp (algebraMap A L))) f.hom.hom l.hom.hom)
    ((etaleRealizationι g hg M x) ⊗ₜ[WittVector p k] (etaleRealizationι g hg N y))
  exact h

/-- The tensor comparison respects the associator on products of three vectors. -/
theorem etaleRealizationTensorIso_assoc (x : (etaleRealization g hg).obj M)
    (y : (etaleRealization g hg).obj N) (z : (etaleRealization g hg).obj P) :
    (etaleRealization g hg).map (α_ M N P).hom
      ((etaleRealizationTensorIso g hg (M ⊗ N) P).hom
        (((etaleRealizationTensorIso g hg M N).hom (x ⊗ₜ[ℤ_[p]] y)) ⊗ₜ[ℤ_[p]] z)) =
    (etaleRealizationTensorIso g hg M (N ⊗ P)).hom
      (x ⊗ₜ[ℤ_[p]] ((etaleRealizationTensorIso g hg N P).hom (y ⊗ₜ[ℤ_[p]] z))) := by
  apply ((etaleModule g hg).obj (M ⊗ (N ⊗ P))).fixedVectorsι_injective (padicConstants p k)
    frobenius_padicConstants
  erw [etaleRealizationι_map, tensor_apply, tensor_apply, tensor_apply, tensor_apply]
  exact ConcreteCategory.congr_hom
    (Functor.LaxMonoidal.associativity (ModuleCat.extendScalars (g.comp (algebraMap A L)))
      M.carrier N.carrier P.carrier)
    ((etaleRealizationι g hg M x) ⊗ₜ[WittVector p k] (etaleRealizationι g hg N y)
      ⊗ₜ[WittVector p k] (etaleRealizationι g hg P z))

/-- The tensor comparison intertwines the symmetries of the two tensor products. -/
theorem etaleRealizationTensorIso_braiding (x : (etaleRealization g hg).obj M)
    (y : (etaleRealization g hg).obj N) :
    (etaleRealization g hg).map (β_ M N).hom
        ((etaleRealizationTensorIso g hg M N).hom (x ⊗ₜ[ℤ_[p]] y)) =
      (etaleRealizationTensorIso g hg N M).hom (y ⊗ₜ[ℤ_[p]] x) := by
  apply ((etaleModule g hg).obj (N ⊗ M)).fixedVectorsι_injective (padicConstants p k)
    frobenius_padicConstants
  erw [etaleRealizationι_map, tensor_apply, tensor_apply]
  exact ConcreteCategory.congr_hom
    (Functor.LaxBraided.braided (F := ModuleCat.extendScalars (g.comp (algebraMap A L)))
      M.carrier N.carrier)
    ((etaleRealizationι g hg M x) ⊗ₜ[WittVector p k] (etaleRealizationι g hg N y))

end TauCeti.BKFModule
