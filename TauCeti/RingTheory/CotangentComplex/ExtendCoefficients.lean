/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CotangentComplex.Model
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Extending coefficients of a simplicial differential complex

Changing the augmentation of a simplicial algebra from `B` to a `B`-algebra `C` tensors
the entire differential complex with `C` over `B`. In each degree this is the associativity
isomorphism `C ⊗[B] (B ⊗[T] Ω[T⁄A]) ≅ C ⊗[T] Ω[T⁄A]`.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicTopology ComplexShape ModuleCat

universe u

namespace TauCeti.tensorDifferentials

variable (A : Type u) [CommRing A] {T B C : Type u} [CommRing T] [Algebra A T] [CommRing B]
  [CommRing C] (π : T →+* B) (b : B →+* C) (π' : T →+* C) (h : ∀ t, π' t = b (π t))

/-- Linear maps after extension of scalars are determined on the extended generators. -/
lemma extend_hom_ext {M : ModuleCat.{u} C}
    {f g : (extendScalars b).obj (tensorDifferentials A π) ⟶ M}
    (he : ∀ t, f.hom (ExtendScalars.oneTmul b _ (D A π t)) =
      g.hom (ExtendScalars.oneTmul b _ (D A π t))) : f = g := by
  simp only [ExtendScalars.oneTmul_apply] at he
  exact ((extendRestrictScalarsAdj b).homEquiv _ M).injective (hom_ext he)

/-- Extension of the coefficients, by the universal property of differentials. -/
def extendHom : (extendScalars b).obj (tensorDifferentials A π) ⟶ tensorDifferentials A π' :=
  ((extendRestrictScalarsAdj b).homEquiv _ _).symm
    (semilinearMap (RingHom.id A) (RingHom.id T) b (fun _ ↦ rfl) h)

@[simp]
lemma extendHom_D (t : T) :
    (extendHom A π b π' h).hom (ExtendScalars.oneTmul b _ (D A π t)) = D A π' t := by
  rw [ExtendScalars.oneTmul_apply]
  exact (extendRestrictScalarsAdj_homEquiv_symm_apply_one_tmul b
    (semilinearMap (RingHom.id A) (RingHom.id T) b (fun _ ↦ rfl) h) (D A π t)).trans
      (semilinearMap_D ..)

/-- The inverse coefficient map sends `1 ⊗ dt` to `1 ⊗ (1 ⊗ dt)`. -/
def extendInv : tensorDifferentials A π' ⟶ (extendScalars b).obj (tensorDifferentials A π) :=
  desc (fun t ↦ ExtendScalars.oneTmul b _ (D A π t))
    (by simp) (by simp [D_mul, h]) (by simp)

@[simp]
lemma extendInv_D (t : T) :
    (extendInv A π b π' h).hom (D A π' t) = ExtendScalars.oneTmul b _ (D A π t) :=
  desc_D ..

/-- Associativity of coefficient extension for the differential module. -/
@[expose] def extendIso :
    (extendScalars b).obj (tensorDifferentials A π) ≅ tensorDifferentials A π' where
  hom := extendHom A π b π' h
  inv := extendInv A π b π' h
  hom_inv_id := extend_hom_ext A π b fun t ↦ by simp
  inv_hom_id := hom_ext fun t ↦ by simp

end TauCeti.tensorDifferentials

namespace CategoryTheory.SimplicialObject.Augmented

open TauCeti

variable {A : Type u} [CommRing A] (P : SimplicialObject.Augmented (CommAlgCat.{u} A))
  {C : CommAlgCat.{u} A} (b : P.right →+* C) (q : P.left ⟶ (SimplicialObject.const _).obj C)
  (h : ∀ n t, (q.app n).hom t = b (P.augmentation n t))

/-- Reuse the same simplicial algebra with a new augmentation `q`. -/
abbrev withAugmentation : SimplicialObject.Augmented (CommAlgCat.{u} A) where
  left := P.left
  right := C
  hom := q

/-- The termwise comparison for the change of augmentation. -/
def extendDifferentialsObjIso (n : SimplexCategoryᵒᵖ) :
    (extendScalars b).obj (P.differentials.obj n) ≅
      (P.withAugmentation q).differentials.obj n :=
  (extendScalars b).mapIso (differentials.objIso P n) ≪≫
    tensorDifferentials.extendIso A (P.augmentation n).toRingHom b (q.app n).hom.toRingHom
      (h n) ≪≫ (differentials.objIso (P.withAugmentation q) n).symm

@[simp]
lemma extendDifferentialsObjIso_hom_D (n : SimplexCategoryᵒᵖ) (t : P.left.obj n) :
    (P.extendDifferentialsObjIso b q h n).hom.hom
      (ExtendScalars.oneTmul b _ (differentials.D P n t)) =
        differentials.D (P.withAugmentation q) n t := by
  simp only [extendDifferentialsObjIso, Iso.trans_hom, Functor.mapIso_hom, ModuleCat.hom_comp,
    LinearMap.comp_apply, ExtendScalars.map_oneTmul, differentials.objIso_hom_D]
  exact (congrArg (differentials.objIso (P.withAugmentation q) n).inv.hom
    (tensorDifferentials.extendHom_D A _ b _ (h n) t)).trans
      (differentials.objIso_inv_D (P.withAugmentation q) n t)

lemma differentials.extend_hom_ext {n : SimplexCategoryᵒᵖ} {M : ModuleCat.{u} C}
    {f g : (extendScalars b).obj (P.differentials.obj n) ⟶ M}
    (he : ∀ t, f.hom (ExtendScalars.oneTmul b _ (differentials.D P n t)) =
      g.hom (ExtendScalars.oneTmul b _ (differentials.D P n t))) : f = g := by
  simp only [ExtendScalars.oneTmul_apply] at he
  exact ((extendRestrictScalarsAdj b).homEquiv _ M).injective (differentials.hom_ext he)

/-- Changing the augmentation extends the coefficients of the simplicial differential
module. -/
def extendDifferentialsIso :
    ((SimplicialObject.whiskering _ _).obj (extendScalars.{u, u, u} b)).obj P.differentials ≅
      (P.withAugmentation q).differentials :=
  NatIso.ofComponents (P.extendDifferentialsObjIso b q h) (by
    intro n m θ
    apply differentials.extend_hom_ext P b
    intro t
    change ((extendScalars b).map (P.differentials.map θ) ≫
      (P.extendDifferentialsObjIso b q h m).hom).hom _ = _
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ExtendScalars.map_oneTmul,
      differentials_map_D, extendDifferentialsObjIso_hom_D]
    exact ((P.withAugmentation q).differentials_map_D θ t).symm)

/-- Extension of scalars commutes with the full differential complex of an augmented
simplicial algebra. -/
def extendDifferentialsComplexIso :
    ((extendScalars.{u, u, u} b).mapHomologicalComplex (.up ℤ)).obj P.differentialsComplex ≅
      (P.withAugmentation q).differentialsComplex :=
  let F := extendScalars.{u, u, u} b
  (F.mapHomologicalComplex _).mapIso P.differentialsComplexIso ≪≫
    HomologicalComplex.mapExtendIso F _ embeddingDownNat ≪≫
      (embeddingDownNat.extendFunctor _).mapIso
        ((alternatingFaceMapComplexCompMapHomologicalComplexIso F).app P.differentials ≪≫
          (alternatingFaceMapComplex _).mapIso (P.extendDifferentialsIso b q h)) ≪≫
            (P.withAugmentation q).differentialsComplexIso.symm

/-- The comparison in degree `-n` is the comparison of the differential modules in
simplicial degree `n`. -/
lemma extendDifferentialsComplexIso_hom_f (n : ℕ) :
    (extendScalars b).map (differentialsComplex.XIso P n).inv ≫
      (P.extendDifferentialsComplexIso b q h).hom.f (-n) =
        (P.extendDifferentialsObjIso b q h (op (.mk n))).hom ≫
          (differentialsComplex.XIso (P.withAugmentation q) n).inv := by
  have hn : embeddingDownNat.f n = (-n : ℤ) := rfl
  simp only [extendDifferentialsComplexIso, differentialsComplex.XIso_def, Iso.trans_inv,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Functor.mapIso_hom, HomologicalComplex.comp_f,
    HomologicalComplex.eval_map, Functor.mapHomologicalComplex_map_f,
    Embedding.extendFunctor_map, HomologicalComplex.mapExtendIso_hom_f _ _ _ hn,
    HomologicalComplex.extendMap_f _ _ hn, alternatingFaceMapComplex_map_f,
    Iso.app_hom, alternatingFaceMapComplexCompMapHomologicalComplexIso_hom_app_f,
    Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
  rw [← Category.assoc ((extendScalars b).map (P.differentialsComplexIso.inv.f (-n))),
    ← Functor.map_comp, ← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f,
    Functor.map_id, Category.id_comp, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    Functor.map_id, Category.id_comp]
  rfl

/-- On generators the comparison sends `1 ⊗ (1 ⊗ dt)` to `1 ⊗ dt`. -/
@[simp]
lemma extendDifferentialsComplexIso_hom_D (n : ℕ) (t : P.left.obj (op (.mk n))) :
    ((P.extendDifferentialsComplexIso b q h).hom.f (-n)).hom
      (ExtendScalars.oneTmul b _ (differentialsComplex.D P n t)) =
        differentialsComplex.D (P.withAugmentation q) n t := by
  have key := ConcreteCategory.congr_hom (P.extendDifferentialsComplexIso_hom_f b q h n)
    (ExtendScalars.oneTmul b _ (differentials.D P _ t))
  refine Eq.trans ?_ (key.trans ?_)
  · exact congrArg ((P.extendDifferentialsComplexIso b q h).hom.f (-n)).hom
      ((ExtendScalars.map_oneTmul b (differentialsComplex.XIso P n).inv _).trans
        (congrArg (ExtendScalars.oneTmul b _) (differentialsComplex.XIso_inv_D P n t))).symm
  · exact (congrArg (differentialsComplex.XIso (P.withAugmentation q) n).inv.hom
      (P.extendDifferentialsObjIso_hom_D b q h _ t)).trans (differentialsComplex.XIso_inv_D ..)

end CategoryTheory.SimplicialObject.Augmented
