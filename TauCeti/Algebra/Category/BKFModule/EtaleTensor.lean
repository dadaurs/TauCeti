/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.Monoidal
public import TauCeti.Algebra.Category.BKFModule.EtaleRealization
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ExtendScalars

/-!
# Tensor comparison for the étale realization

Extension to a Frobenius module commutes with tensor products by monoidality of the
scalar extension comparisons. Integral Witt descent then identifies the tensor product
of realizations with the realization of the tensor product, including torsion factors.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Functor.LaxMonoidal Functor.Monoidal
open scoped TensorProduct

universe u

namespace TauCeti.BKFModule

private theorem tensor_square {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    (F G : C ⥤ D) (H : D ⥤ E) (S : C ⥤ E) (P : E ⥤ E)
    [F.Monoidal] [G.Monoidal] [H.Monoidal] [S.Monoidal] [P.Monoidal]
    (a : S ⋙ P ⟶ F ⋙ H) (b : G ⋙ H ⟶ S) [a.IsMonoidal] [b.IsMonoidal]
    {X Y : C} (f : F.obj X ⟶ G.obj X) (g : F.obj Y ⟶ G.obj Y) :
    P.map (δ S X Y) ≫ δ P _ _ ≫
      ((a.app X ≫ H.map f ≫ b.app X) ⊗ₘ (a.app Y ≫ H.map g ≫ b.app Y)) =
    a.app (X ⊗ Y) ≫ H.map (δ F X Y ≫ (f ⊗ₘ g) ≫ μ G X Y) ≫ b.app (X ⊗ Y) ≫ δ S X Y := by
  rw [← Category.assoc, ← comp_δ, ← tensorHom_comp_tensorHom,
    NatTrans.IsMonoidal.δ_comp_tensorHom_app_assoc, ← tensorHom_comp_tensorHom,
    comp_δ, Category.assoc, δ_natural_assoc, ← NatTrans.IsMonoidal.δ_comp_tensorHom_app b,
    comp_δ]
  simp only [Functor.map_comp, Category.assoc]
  rw [← H.map_comp_assoc (μ G X Y), μ_δ, H.map_id, Category.id_comp]

variable {A L : Type u} [CommRing A] [CommRing L] [Algebra A L] {φ : A →+* A} {ϖ : A}

section

variable {B : Type u} [CommRing B] {ψ : B →+* B} (g : L →+* B)
  (hg : (g.comp (algebraMap A L)).comp φ = ψ.comp (g.comp (algebraMap A L)))
  (M N : BKFModule φ L ϖ)

/-- The scalar extension tensor comparison respects the localized Frobenii. -/
def etaleModuleTensorIso :
    (etaleModule g hg).obj (M ⊗ N) ≅ (etaleModule g hg).obj M ⊗ (etaleModule g hg).obj N := by
  let c := g.comp (algebraMap A L)
  let a := (ModuleCat.extendScalarsComp' c ψ (c.comp φ) hg).inv ≫
    (ModuleCat.extendScalarsComp ((algebraMap A L).comp φ) g).hom
  let b := (ModuleCat.extendScalarsComp (algebraMap A L) g).inv
  refine FrobeniusModuleCat.isoMk (μIso (ModuleCat.extendScalars c) M.carrier N.carrier).symm ?_
  rw [FrobeniusModuleCat.tensor_linearization_hom]
  simp only [etaleModule, etaleModuleObj, Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
    Iso.app_hom, Functor.mapIso_hom, tensorObj_linearization_hom]
  exact tensor_square (ModuleCat.extendScalars ((algebraMap A L).comp φ))
    (ModuleCat.extendScalars (algebraMap A L)) (ModuleCat.extendScalars g)
    (ModuleCat.extendScalars c) (ModuleCat.extendScalars ψ) a b
    M.linearization.hom N.linearization.hom

end

open TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type u}
  [Field k] [CharP k p] [IsAlgClosed k]
  (g : L →+* WittVector p k)
  (hg : (g.comp (algebraMap A L)).comp φ =
    (_root_.WittVector.frobeniusEquiv p k).toRingHom.comp (g.comp (algebraMap A L)))
  (M N : BKFModule φ L ϖ)

open FrobeniusModuleCat

/-- Integral étale realization preserves tensor products, even in the presence of torsion. -/
def etaleRealizationTensorIso :
    ModuleCat.of ℤ_[p] ((etaleRealization g hg).obj M ⊗[ℤ_[p]]
      (etaleRealization g hg).obj N) ≅ (etaleRealization g hg).obj (M ⊗ N) :=
  let X := (etaleModule g hg).obj M
  let Y := (etaleModule g hg).obj N
  @asIso _ _ _ _ (fixedVectorsTensor (padicConstants p k) frobenius_padicConstants X Y)
    (isIso_wittFixedVectorsTensor p k X Y) ≪≫
      (fixedVectors (padicConstants p k) frobenius_padicConstants).mapIso
        (etaleModuleTensorIso g hg M N).symm

/-- In Witt coordinates the comparison tensors the two invariant vectors and
uses the tensorator of extension of scalars. -/
theorem fixedVectorsι_etaleRealizationTensorIso_hom (x : (etaleRealization g hg).obj M)
    (y : (etaleRealization g hg).obj N) :
    ((etaleModule g hg).obj (M ⊗ N)).fixedVectorsι (padicConstants p k)
        frobenius_padicConstants ((etaleRealizationTensorIso g hg M N).hom (x ⊗ₜ[ℤ_[p]] y)) =
      μ (ModuleCat.extendScalars (g.comp (algebraMap A L))) M.carrier N.carrier
        (TensorProduct.tmul (WittVector p k)
          (M := ((etaleModule g hg).obj M).carrier) (N := ((etaleModule g hg).obj N).carrier)
          (((etaleModule g hg).obj M).fixedVectorsι (padicConstants p k) frobenius_padicConstants x)
          (((etaleModule g hg).obj N).fixedVectorsι (padicConstants p k)
            frobenius_padicConstants y)) := by
  let X := (etaleModule g hg).obj M
  let Y := (etaleModule g hg).obj N
  let e := etaleModuleTensorIso g hg M N
  refine (fixedVectorsι_map (padicConstants p k) frobenius_padicConstants e.inv
    (fixedVectorsTensor (padicConstants p k) frobenius_padicConstants X Y (x ⊗ₜ[ℤ_[p]] y))).trans ?_
  have he : e.inv.hom.f = μ (ModuleCat.extendScalars (g.comp (algebraMap A L)))
      M.carrier N.carrier := by
    unfold e etaleModuleTensorIso
    exact FrobeniusModuleCat.isoMk_inv_hom_f _ _
  rw [← he]
  exact congrArg e.inv.hom.f
    (fixedVectorsι_fixedVectorsTensor (padicConstants p k) frobenius_padicConstants X Y x y)

end TauCeti.BKFModule
