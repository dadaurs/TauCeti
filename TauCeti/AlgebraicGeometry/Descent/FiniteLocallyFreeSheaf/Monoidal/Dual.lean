/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Monoidal.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Evaluation
public import TauCeti.CategoryTheory.Sites.Descent.Monoidal.Dual
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal

/-!
# Duals and the pseudofunctors of vector bundles and line bundles

On a scheme `X`, a finite locally free module `M` has the dual `𝓗om(M, 𝒪_X)`, which is again finite
locally free, and invertible if `M` is. Hence the values of the monoidal pseudofunctors
`vectPseudofunctor` and `invertiblePseudofunctor` are right rigid categories. Their pullback
functors are strong monoidal, so for a morphism `f : X ⟶ Y` there is an isomorphism
`f^*(Mᘁ) ≅ (f^* M)ᘁ` compatible with the evaluations, `CategoryTheory.Functor.mapRightDualIso`. This
file shows that it is the canonical comparison `f^* 𝓗om(M, 𝒪_Y) ⟶ 𝓗om(f^* M, 𝒪_X)` of the pullback
of an internal Hom with the internal Hom of the pullbacks.

Consequently descent data of finite locally free or invertible modules along a family
`f i : X i ⟶ S` have duals, and the canonical descent data of `Mᘁ` are the dual of those of `M`,
compatibly with the evaluations (`TauCeti.CategoryTheory.Sites.Descent.Monoidal.Dual`). This
isomorphism of descent data has the canonical comparisons for the morphisms `f i` as components.

Both cases are obtained from a property `Q` of finite locally free modules which is stable under
pullback, tensor products and duals.

## Main results

* `TauCeti.AlgebraicGeometry.Descent.rightRigidCategoryVectPseudofunctorObj` and
  `TauCeti.AlgebraicGeometry.Descent.rightRigidCategoryInvertiblePseudofunctorObj`: finite locally
  free modules and invertible modules have right duals.
* `TauCeti.AlgebraicGeometry.Descent.evaluation_rightDual_vectPseudofunctor_hom_hom` and
  `TauCeti.AlgebraicGeometry.Descent.evaluation_rightDual_invertiblePseudofunctor_hom_hom`: the
  evaluations are those of the internal Hom.
* `TauCeti.AlgebraicGeometry.Descent.mapRightDualIso_vectPseudofunctor_map_hom_hom_hom` and
  `TauCeti.AlgebraicGeometry.Descent.mapRightDualIso_invertiblePseudofunctor_map_hom_hom_hom`: the
  comparison of the pullback of a dual with the dual of the pullback.
* `TauCeti.AlgebraicGeometry.Descent.mapRightDualIso_toDescentData_vectPseudofunctor_hom_hom` and
  `TauCeti.AlgebraicGeometry.Descent.mapRightDualIso_toDescentData_invertiblePseudofunctor_hom_hom`:
  the comparison of the canonical descent data of a dual with the dual descent data.

## References

* The Stacks Project, Tag 0C6I (base change for sheaf Hom).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite AlgebraicGeometry
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti.AlgebraicGeometry.Descent

universe u

noncomputable section

variable {X Y : Scheme.{u}}

/-! ### Full subpseudofunctors of finite locally free modules -/

section FullSubcategory

variable {Q : qcohPseudofunctor.{u}.ObjectProperty} [Q.IsClosedUnderMapObj]
  [∀ T, (Q.prop T).IsMonoidal]
  (hQ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (M : QuasicoherentSheaf T.as.unop),
    Q.prop T M → Scheme.Modules.isFiniteLocallyFree T.as.unop M.obj)
  (hQ' : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (E : FiniteLocallyFreeSheaf T.as.unop),
    Q.prop T ((FiniteLocallyFreeSheaf.toQuasicoherent _).obj E) →
      Q.prop T ((FiniteLocallyFreeSheaf.toQuasicoherent _).obj E.dual))

/-- Let `Q` be a property of finite locally free modules which is stable under pullback, tensor
products and duals. The modules that satisfy `Q` form a right rigid category: the right dual of `M`
is `𝓗om(M, 𝒪)`. -/
-- Exposed so that the right dual unfolds to `𝓗om(M, 𝒪)` in the types of the statements below.
@[expose, instance_reducible]
def rightRigidCategoryFullsubcategoryObj (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    RightRigidCategory (Q.fullsubcategory.obj T) where
  rightDual M :=
    let E : FiniteLocallyFreeSheaf T.as.unop := ⟨M.obj.obj, hQ T M.obj M.property⟩
    let D : Q.fullsubcategory.obj T :=
      ⟨(FiniteLocallyFreeSheaf.toQuasicoherent _).obj E.dual, hQ' T E M.property⟩
    letI : ExactPairing M.obj D.obj := E.exactPairingToQuasicoherentDual
    { rightDual := D
      exact := ObjectProperty.exactPairingFullSubcategory (P := Q.prop T) M D }

/-- The evaluation of the right dual of a module `M` that satisfies `Q` is, on underlying modules,
the symmetry of the tensor product followed by the evaluation of the internal Hom. -/
private lemma evaluation_rightDual_fullsubcategory_hom_hom
    (M : Q.fullsubcategory.obj (.mk (op X))) :
    letI := rightRigidCategoryFullsubcategoryObj hQ hQ' (.mk (op X))
    letI E : FiniteLocallyFreeSheaf X := ⟨M.obj.obj, hQ _ M.obj M.property⟩
    (ε_ M Mᘁ).hom.hom = (β_ E.dual.obj E.obj).hom ≫ (ihom.ev E.obj).app (𝟙_ X.Modules) := by
  let := rightRigidCategoryFullsubcategoryObj hQ hQ' (.mk (op X))
  let E : FiniteLocallyFreeSheaf X := ⟨M.obj.obj, hQ _ M.obj M.property⟩
  let D : Q.fullsubcategory.obj (.mk (op X)) := Mᘁ
  let h : ExactPairing M.obj D.obj := E.exactPairingToQuasicoherentDual
  exact (congrArg InducedCategory.Hom.hom
    (@ObjectProperty.exactPairingFullSubcategory_evaluation_hom
      (qcohPseudofunctor.obj (.mk (op X))) _ _ (Q.prop (.mk (op X))) _ M D h)).trans
        E.exactPairingToQuasicoherentDual_evaluation_hom

/-- The comparison `f^*(Mᘁ) ⟶ (f^* M)ᘁ` for the pullback functors of the full subpseudofunctor given
by `Q` is the canonical comparison `f^* 𝓗om(M, 𝒪_Y) ⟶ 𝓗om(f^* M, 𝒪_X)`: both correspond to the
pullback of the evaluation of `M`. -/
private lemma mapRightDualIso_fullsubcategory_map_hom_hom_hom (f : X ⟶ Y)
    (M : Q.fullsubcategory.obj (.mk (op Y))) :
    letI := rightRigidCategoryFullsubcategoryObj hQ hQ' (.mk (op Y))
    letI := rightRigidCategoryFullsubcategoryObj hQ hQ' (.mk (op X))
    letI E : FiniteLocallyFreeSheaf Y := ⟨M.obj.obj, hQ _ M.obj M.property⟩
    ((Q.fullsubcategory.map f.op.toLoc).toFunctor.mapRightDualIso M).hom.hom.hom =
      f.pullbackInternalDualComparison E.obj := by
  let := rightRigidCategoryFullsubcategoryObj hQ hQ' (.mk (op Y))
  let := rightRigidCategoryFullsubcategoryObj hQ hQ' (.mk (op X))
  let F := (Q.fullsubcategory.map f.op.toLoc).toFunctor
  let E : FiniteLocallyFreeSheaf Y := ⟨M.obj.obj, hQ _ M.obj M.property⟩
  refine f.eq_pullbackInternalDualComparison E.obj _ ?_
  -- The modules underlying `F.obj M` and the duals are the pullback of `M` and the internal Homs by
  -- definition, so the compatibility of `F.mapRightDualIso M` with the evaluations is the claim.
  have h : (F.mapRightDualIso M).hom.hom.hom ▷ (F.obj M).obj.obj ≫
        (ε_ (F.obj M) (F.obj M)ᘁ).hom.hom =
      (μ F Mᘁ M).hom.hom ≫ (Scheme.Modules.pullback f).map (ε_ M Mᘁ).hom.hom ≫ (η F).hom.hom :=
    congrArg (fun φ ↦ φ.hom.hom) (F.mapRightDualIso_hom_whiskerRight_evaluation M)
  have hμ : (μ F Mᘁ M).hom.hom = μ (Scheme.Modules.pullback f) (Mᘁ).obj.obj M.obj.obj :=
    (congrArg InducedCategory.Hom.hom (Q.μ_fullsubcategory_map_hom f.op.toLoc Mᘁ M)).trans
      (μ_qcohPseudofunctor_map_hom f.op.toLoc (Mᘁ).obj M.obj)
  have hη : (η F).hom.hom = η (Scheme.Modules.pullback f) :=
    (congrArg InducedCategory.Hom.hom (Q.η_fullsubcategory_map_hom f.op.toLoc)).trans
      (η_qcohPseudofunctor_map_hom f.op.toLoc)
  rw [evaluation_rightDual_fullsubcategory_hom_hom hQ hQ',
    evaluation_rightDual_fullsubcategory_hom_hom hQ hQ', hμ, hη] at h
  exact h

end FullSubcategory

/-! ### Finite locally free modules -/

/-- Finite locally free modules form a right rigid category: the right dual of `M` is
`𝓗om(M, 𝒪)`. -/
instance rightRigidCategoryVectPseudofunctorObj (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    RightRigidCategory (vectPseudofunctor.obj T) :=
  rightRigidCategoryFullsubcategoryObj (Q := isFiniteLocallyFree) (fun _ _ hM ↦ hM)
    (fun _ E _ ↦ E.dual.property) T

/-- The right dual of `M` in the fibre of `vectPseudofunctor` is the dual `𝓗om(M, 𝒪_X)`. -/
@[simp]
lemma vectPseudofunctorEquiv_functor_obj_rightDual (M : vectPseudofunctor.obj (.mk (op X))) :
    (vectPseudofunctorEquiv X).functor.obj Mᘁ =
      FiniteLocallyFreeSheaf.dual ((vectPseudofunctorEquiv X).functor.obj M) :=
  (rfl)

/-- The evaluation `Mᘁ ⊗ M ⟶ 𝒪_X` in the fibre of `vectPseudofunctor` is, on underlying modules,
the symmetry of the tensor product followed by the evaluation of the internal Hom. -/
lemma evaluation_rightDual_vectPseudofunctor_hom_hom (M : vectPseudofunctor.obj (.mk (op X))) :
    letI E := (vectPseudofunctorEquiv X).functor.obj M
    (ε_ M Mᘁ).hom.hom =
      (β_ ((ihom E.obj).obj (𝟙_ X.Modules)) E.obj).hom ≫ (ihom.ev E.obj).app (𝟙_ X.Modules) :=
  evaluation_rightDual_fullsubcategory_hom_hom _ _ M

/-- The comparison `f^*(Mᘁ) ⟶ (f^* M)ᘁ` for the pullback functors of `vectPseudofunctor` is the
canonical comparison `f^* 𝓗om(M, 𝒪_Y) ⟶ 𝓗om(f^* M, 𝒪_X)` of modules. -/
@[simp]
theorem mapRightDualIso_vectPseudofunctor_map_hom_hom_hom (f : X ⟶ Y)
    (M : vectPseudofunctor.obj (.mk (op Y))) :
    ((vectPseudofunctor.map f.op.toLoc).toFunctor.mapRightDualIso M).hom.hom.hom =
      f.pullbackInternalDualComparison ((vectPseudofunctorEquiv Y).functor.obj M).obj :=
  mapRightDualIso_fullsubcategory_map_hom_hom_hom _ _ f M

/-- For a family `f i : X i ⟶ Y`, the comparison of the canonical descent data of `Mᘁ` with the dual
of the canonical descent data of `M` has as components the canonical comparisons
`(f i)^* 𝓗om(M, 𝒪_Y) ⟶ 𝓗om((f i)^* M, 𝒪_(X i))` of modules. -/
theorem mapRightDualIso_toDescentData_vectPseudofunctor_hom_hom {ι : Type*} {X : ι → Scheme.{u}}
    (f : ∀ i, X i ⟶ Y) (M : vectPseudofunctor.obj (.mk (op Y))) (i : ι) :
    (((vectPseudofunctor.toDescentData f).mapRightDualIso M).hom.hom i).hom.hom =
      (f i).pullbackInternalDualComparison ((vectPseudofunctorEquiv Y).functor.obj M).obj := by
  rw [Pseudofunctor.DescentData.mapRightDualIso_toDescentData_hom_hom]
  exact mapRightDualIso_vectPseudofunctor_map_hom_hom_hom (f i) M

/-! ### Invertible modules -/

/-- Invertible modules form a right rigid category: the right dual of `M` is `𝓗om(M, 𝒪)`. -/
instance rightRigidCategoryInvertiblePseudofunctorObj (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    RightRigidCategory (invertiblePseudofunctor.obj T) :=
  rightRigidCategoryFullsubcategoryObj (Q := isInvertible)
    (fun T M hM ↦ ((InvertibleSheaf.toFiniteLocallyFree T.as.unop).obj ⟨M.obj, hM⟩).property)
    (fun T E hE ↦ @Scheme.Modules.isInvertible_ihom_unit T.as.unop E.obj hE) T

/-- The right dual of `M` in the fibre of `invertiblePseudofunctor` is the dual `𝓗om(M, 𝒪_X)`. -/
@[simp]
lemma invertiblePseudofunctorEquiv_functor_obj_rightDual
    (M : invertiblePseudofunctor.obj (.mk (op X))) :
    (invertiblePseudofunctorEquiv X).functor.obj Mᘁ =
      InvertibleSheaf.dual ((invertiblePseudofunctorEquiv X).functor.obj M) :=
  have h : (ihom ((invertiblePseudofunctorEquiv X).functor.obj M).obj).obj (𝟙_ X.Modules) =
      (InvertibleSheaf.dual ((invertiblePseudofunctorEquiv X).functor.obj M)).obj :=
    (InvertibleSheaf.dual_obj _).symm
  ObjectProperty.FullSubcategory.ext h

/-- The evaluation `Mᘁ ⊗ M ⟶ 𝒪_X` in the fibre of `invertiblePseudofunctor` is, on underlying
modules, the symmetry of the tensor product followed by the evaluation of the internal Hom. -/
lemma evaluation_rightDual_invertiblePseudofunctor_hom_hom
    (M : invertiblePseudofunctor.obj (.mk (op X))) :
    letI E := (invertiblePseudofunctorEquiv X).functor.obj M
    (ε_ M Mᘁ).hom.hom =
      (β_ ((ihom E.obj).obj (𝟙_ X.Modules)) E.obj).hom ≫ (ihom.ev E.obj).app (𝟙_ X.Modules) :=
  evaluation_rightDual_fullsubcategory_hom_hom _ _ M

/-- The comparison `f^*(Mᘁ) ⟶ (f^* M)ᘁ` for the pullback functors of `invertiblePseudofunctor` is
the canonical comparison `f^* 𝓗om(M, 𝒪_Y) ⟶ 𝓗om(f^* M, 𝒪_X)` of modules. -/
@[simp]
theorem mapRightDualIso_invertiblePseudofunctor_map_hom_hom_hom (f : X ⟶ Y)
    (M : invertiblePseudofunctor.obj (.mk (op Y))) :
    ((invertiblePseudofunctor.map f.op.toLoc).toFunctor.mapRightDualIso M).hom.hom.hom =
      f.pullbackInternalDualComparison ((invertiblePseudofunctorEquiv Y).functor.obj M).obj :=
  mapRightDualIso_fullsubcategory_map_hom_hom_hom _ _ f M

/-- For a family `f i : X i ⟶ Y`, the comparison of the canonical descent data of `Mᘁ` with the dual
of the canonical descent data of `M` has as components the canonical comparisons
`(f i)^* 𝓗om(M, 𝒪_Y) ⟶ 𝓗om((f i)^* M, 𝒪_(X i))` of modules. -/
theorem mapRightDualIso_toDescentData_invertiblePseudofunctor_hom_hom {ι : Type*}
    {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ Y) (M : invertiblePseudofunctor.obj (.mk (op Y))) (i : ι) :
    (((invertiblePseudofunctor.toDescentData f).mapRightDualIso M).hom.hom i).hom.hom =
      (f i).pullbackInternalDualComparison
        ((invertiblePseudofunctorEquiv Y).functor.obj M).obj := by
  rw [Pseudofunctor.DescentData.mapRightDualIso_toDescentData_hom_hom]
  exact mapRightDualIso_invertiblePseudofunctor_map_hom_hom_hom (f i) M

end

end TauCeti.AlgebraicGeometry.Descent
