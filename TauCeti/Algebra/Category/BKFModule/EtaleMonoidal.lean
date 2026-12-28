/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.EtaleTensor
public import TauCeti.Algebra.Category.BKFModule.RankOneRealization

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
section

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

variable (ϖ)

private theorem exists_unit_equiv :
    ∃ e : ℤ_[p] ≃ₗ[ℤ_[p]] (etaleRealization g hg).obj (𝟙_ (BKFModule φ L ϖ)),
      etaleRealizationι g hg _ (e 1) =
        ε (ModuleCat.extendScalars (g.comp (algebraMap A L))) (1 : WittVector p k) := by
  obtain ⟨e, he⟩ := exists_etaleRealization_rankOne_equiv ϖ (1 : Lˣ) g hg 1
    (by simp)
  refine ⟨e.trans ((etaleRealization g hg).mapIso tensorUnitIso.symm).toLinearEquiv, ?_⟩
  rw [LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, Functor.mapIso_hom, Iso.symm_hom,
    etaleRealizationι_map, tensorUnitIso_inv_hom_hom]
  erw [CategoryTheory.Functor.map_id, ModuleCat.id_apply]
  have h := he 1
  rw [map_one (padicConstants p k), Units.val_one, mul_one, rankOneSpecialization_one] at h
  rw [ModuleCat.ExtendScalars.oneTmul_apply] at h
  exact h.trans (ModuleCat.extendScalars_ε_apply (g.comp (algebraMap A L)) 1).symm

/-- The canonical basis of the étale realization of the tensor unit. -/
def etaleRealizationUnitEquiv :
    ℤ_[p] ≃ₗ[ℤ_[p]] (etaleRealization g hg).obj (𝟙_ (BKFModule φ L ϖ)) :=
  (exists_unit_equiv (ϖ := ϖ) g hg).choose

/-- The unit basis vector specializes to the scalar extension of the unit basis vector. -/
theorem etaleRealizationι_unit_one :
    etaleRealizationι g hg _ (etaleRealizationUnitEquiv (ϖ := ϖ) g hg 1) =
      ε (ModuleCat.extendScalars (g.comp (algebraMap A L))) (1 : WittVector p k) :=
  (exists_unit_equiv (ϖ := ϖ) g hg).choose_spec

/-- Specialization of an arbitrary coefficient of the unit comparison. -/
theorem etaleRealizationι_unit (z : ℤ_[p]) :
    etaleRealizationι g hg _ (etaleRealizationUnitEquiv (ϖ := ϖ) g hg z) =
      ε (ModuleCat.extendScalars (g.comp (algebraMap A L))) (padicConstants p k z) := by
  have h := map_smul (etaleRealizationUnitEquiv (ϖ := ϖ) g hg) z (1 : ℤ_[p])
  rw [smul_eq_mul, mul_one] at h
  rw [h, map_smulₛₗ, etaleRealizationι_unit_one]
  exact (map_smul (ε (ModuleCat.extendScalars (g.comp (algebraMap A L)))).hom
    (padicConstants p k z) (1 : WittVector p k)).symm.trans
    (congrArg _ (mul_one _))

variable {ϖ}

/-- Tensoring with a coefficient on the left realizes scalar multiplication. -/
theorem etaleRealizationTensorIso_leftUnitor (z : ℤ_[p]) (x : (etaleRealization g hg).obj M) :
    (etaleRealization g hg).map (λ_ M).hom ((etaleRealizationTensorIso g hg _ M).hom
      (etaleRealizationUnitEquiv (ϖ := ϖ) g hg z ⊗ₜ[ℤ_[p]] x)) = z • x := by
  apply ((etaleModule g hg).obj M).fixedVectorsι_injective (padicConstants p k)
    frobenius_padicConstants
  erw [etaleRealizationι_map, tensor_apply, etaleRealizationι_unit, map_smulₛₗ]
  exact (ConcreteCategory.congr_hom (Functor.LaxMonoidal.left_unitality
    (ModuleCat.extendScalars (g.comp (algebraMap A L))) M.carrier)
      (padicConstants p k z ⊗ₜ[WittVector p k] etaleRealizationι g hg M x)).symm

/-- Tensoring with a coefficient on the right realizes scalar multiplication. -/
theorem etaleRealizationTensorIso_rightUnitor (x : (etaleRealization g hg).obj M) (z : ℤ_[p]) :
    (etaleRealization g hg).map (ρ_ M).hom ((etaleRealizationTensorIso g hg M _).hom
      (x ⊗ₜ[ℤ_[p]] etaleRealizationUnitEquiv (ϖ := ϖ) g hg z)) = z • x := by
  apply ((etaleModule g hg).obj M).fixedVectorsι_injective (padicConstants p k)
    frobenius_padicConstants
  erw [etaleRealizationι_map, tensor_apply, etaleRealizationι_unit, map_smulₛₗ]
  exact (ConcreteCategory.congr_hom (Functor.LaxMonoidal.right_unitality
    (ModuleCat.extendScalars (g.comp (algebraMap A L))) M.carrier)
      (etaleRealizationι g hg M x ⊗ₜ[WittVector p k] padicConstants p k z)).symm

end

variable {A L : Type} [CommRing A] [CommRing L] [Algebra A L] {φ : A →+* A} {ϖ : A}
  {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
  (g : L →+* WittVector p k)
  (hg : (g.comp (algebraMap A L)).comp φ =
    (_root_.WittVector.frobeniusEquiv p k).toRingHom.comp (g.comp (algebraMap A L)))

/-- Integral étale realization is strong monoidal, also on torsion modules. -/
instance etaleRealization_monoidal : (etaleRealization (ϖ := ϖ) g hg).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (etaleRealizationUnitEquiv (ϖ := ϖ) g hg).toModuleIso
      μIso := etaleRealizationTensorIso g hg
      μIso_hom_natural_left := fun f X ↦ by
        have h := etaleRealizationTensorIso_naturality g hg f (𝟙 X)
        rw [CategoryTheory.Functor.map_id, tensorHom_id] at h
        exact h
      μIso_hom_natural_right := fun X f ↦ by
        have h := etaleRealizationTensorIso_naturality g hg (𝟙 X) f
        rw [CategoryTheory.Functor.map_id, id_tensorHom] at h
        exact h
      associativity := fun _ _ _ ↦ ModuleCat.hom_ext <| TensorProduct.ext_threefold
        fun x y z ↦ etaleRealizationTensorIso_assoc g hg x y z
      left_unitality := fun _ ↦ ModuleCat.hom_ext <| TensorProduct.ext'
        fun z x ↦ (etaleRealizationTensorIso_leftUnitor g hg z x).symm
      right_unitality := fun _ ↦ ModuleCat.hom_ext <| TensorProduct.ext'
        fun x z ↦ (etaleRealizationTensorIso_rightUnitor g hg x z).symm }

/-- Integral étale realization is compatible with the symmetric braiding. -/
instance etaleRealization_braided : (etaleRealization (ϖ := ϖ) g hg).Braided where
  braided M N := ModuleCat.hom_ext <| TensorProduct.ext' fun x y ↦
    etaleRealizationTensorIso_braiding (M := M) (N := N) g hg x y

@[simp]
theorem etaleRealization_μ (M N : BKFModule φ L ϖ) :
    μ (etaleRealization g hg) M N = (etaleRealizationTensorIso g hg M N).hom := (rfl)

@[simp]
theorem etaleRealization_ε :
    ε (etaleRealization (ϖ := ϖ) g hg) =
      (etaleRealizationUnitEquiv (ϖ := ϖ) g hg).toModuleIso.hom := (rfl)

end TauCeti.BKFModule
