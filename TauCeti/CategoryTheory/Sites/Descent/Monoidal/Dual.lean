/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import TauCeti.CategoryTheory.Bicategory.Functor.Cat.Monoidal.NatTrans
public import TauCeti.CategoryTheory.Sites.Descent.Monoidal.DescentData

/-!
# Duals of descent data

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a monoidal pseudofunctor and `D` a descent datum for `F`
along a family `f i : X i ⟶ S`, all of whose components `D.obj i` have a right dual. This file
constructs the dual descent datum `D.rightDual`: its components are the duals `(D.obj i)ᘁ`, and its
transition morphisms are the mates of the inverses of those of `D`, for the exact pairings between
the pullbacks of `D.obj i` and `(D.obj i)ᘁ`. It is a right dual of `D` for the monoidal structure of
`TauCeti.CategoryTheory.Sites.Descent.Monoidal.DescentData`, with componentwise evaluation and
coevaluation (`DescentData.evaluation_rightDual_hom`, `DescentData.coevaluation_rightDual_hom`). In
particular, the category of descent data is right rigid if the categories `F.obj (X i)` are.

The functor `F.toDescentData f` is strong monoidal, so it carries a right dual `Mᘁ` of an object `M`
over `S` to a right dual of the canonical descent data of `M`. The resulting isomorphism with the
dual descent datum, `(F.toDescentData f).mapRightDualIso M`, is compatible with the evaluations by
`CategoryTheory.Functor.mapRightDualIso_hom_whiskerRight_evaluation`, and its components are the
comparisons `(F.map (f i).op.toLoc).toFunctor.mapRightDualIso M` for the pullback functors
(`DescentData.mapRightDualIso_toDescentData_hom_hom`). Conversely, if `F.toDescentData f` is an
equivalence, then an object over `S` whose pullbacks to the `X i` have right duals has a right dual
(`Pseudofunctor.hasRightDualOfToDescentData`): the dual descent datum descends to it.

## References

* The Stacks Project, Chapter 8, *Stacks*, Section 8.3, *Descent data in fibred categories*, for
  descent data.
-/

public section

open CategoryTheory MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal
  Functor.Monoidal
open scoped CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

variable {C : Type*} [Category* C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
  [∀ X, MonoidalCategory (F.obj X)] [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal]
  [F.IsMonoidal]

namespace LocallyDiscreteOpToCat

/-- The evaluation of the pullback of an exact pairing by `gf = g ≫ f` is that of the iterated
pullback by `f` and `g`, up to the composition isomorphism. -/
private lemma μ_comp_map_evaluation_comp_η {X Y Y' : C} (M N : F.obj (.mk (op X)))
    [ExactPairing M N] (f : Y ⟶ X) (g : Y' ⟶ Y) (gf : Y' ⟶ X) (hgf : g ≫ f = gf) :
    μ (F.map gf.op.toLoc).toFunctor N M ≫ (F.map gf.op.toLoc).toFunctor.map (ε_ M N) ≫
        η (F.map gf.op.toLoc).toFunctor =
      ((F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc (by grind)).hom.toNatTrans.app N ⊗ₘ
          (F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc (by grind)).hom.toNatTrans.app M) ≫
        μ (F.map g.op.toLoc).toFunctor _ _ ≫ (F.map g.op.toLoc).toFunctor.map
          (μ (F.map f.op.toLoc).toFunctor N M ≫ (F.map f.op.toLoc).toFunctor.map (ε_ M N) ≫
            η (F.map f.op.toLoc).toFunctor) ≫ η (F.map g.op.toLoc).toFunctor := by
  have := F.isMonoidal_mapComp'_hom f.op.toLoc g.op.toLoc gf.op.toLoc (by grind)
  simpa using (NatTrans.tensorHom_app_comp_μ_map_comp_η
    (G := (F.map f.op.toLoc).toFunctor ⋙ (F.map g.op.toLoc).toFunctor)
    (F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc _).hom.toNatTrans (ε_ M N)).symm

/-- Taking mates of morphisms between pullbacks, for the pullbacks of given exact pairings, is
compatible with further pullback. -/
lemma pullHom_rightMate {X₁ X₂ Y Y' : C} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (M₁ N₁ : F.obj (.mk (op X₁))) (M₂ N₂ : F.obj (.mk (op X₂))) [ExactPairing M₁ N₁]
    [ExactPairing M₂ N₂]
    (φ : (F.map f₂.op.toLoc).toFunctor.obj M₂ ⟶ (F.map f₁.op.toLoc).toFunctor.obj M₁)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    pullHom (ExactPairing.rightMate
        ((F.map f₂.op.toLoc).toFunctor.mapExactPairing M₂ N₂)
        ((F.map f₁.op.toLoc).toFunctor.mapExactPairing M₁ N₁) φ) g gf₁ gf₂ hgf₁ hgf₂ =
      ExactPairing.rightMate
        ((F.map gf₂.op.toLoc).toFunctor.mapExactPairing M₂ N₂)
        ((F.map gf₁.op.toLoc).toFunctor.mapExactPairing M₁ N₁)
        (pullHom φ g gf₂ gf₁ hgf₂ hgf₁) := by
  let _ := (F.map gf₂.op.toLoc).toFunctor.mapExactPairing M₂ N₂
  -- Both sides are determined by their evaluation, which is pulled back from the one over `Y`.
  refine ExactPairing.rightHom_ext (X := (F.map gf₂.op.toLoc).toFunctor.obj M₂) ?_
  rw [ExactPairing.rightMate_comp_evaluation, Functor.mapExactPairing_evaluation,
    Functor.mapExactPairing_evaluation, μ_comp_map_evaluation_comp_η M₁ N₁ f₁ g gf₁ hgf₁,
    μ_comp_map_evaluation_comp_η M₂ N₂ f₂ g gf₂ hgf₂]
  simp only [pullHom, whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc,
    Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app, Cat.Hom.comp_toFunctor, Functor.comp_obj,
    Category.comp_id]
  rw [← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
    μ_natural_left_assoc, μ_natural_right_assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, ← Functor.mapExactPairing_evaluation,
    ← Functor.mapExactPairing_evaluation, ExactPairing.rightMate_comp_evaluation]

end LocallyDiscreteOpToCat

namespace DescentData

open LocallyDiscreteOpToCat

variable {ι : Type*} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

section RightDual

variable (D : F.DescentData f) [∀ i, HasRightDual (D.obj i)]

/-- The dual of a descent datum `D` whose components have right duals: its components are the duals
of those of `D`, and its transition morphisms are the mates of the inverses of those of `D`. -/
@[expose, simps]
def rightDual : F.DescentData f where
  obj i := (D.obj i)ᘁ
  hom Y q i₁ i₂ f₁ f₂ hf₁ hf₂ := ExactPairing.rightMate
    ((F.map f₂.op.toLoc).toFunctor.mapExactPairing (D.obj i₂) (D.obj i₂)ᘁ)
    ((F.map f₁.op.toLoc).toFunctor.mapExactPairing (D.obj i₁) (D.obj i₁)ᘁ) (D.hom q f₂ f₁)
  pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := by
    rw [pullHom_rightMate, D.pullHom_hom g q q' hq f₂ f₁ hf₂ hf₁ gf₂ gf₁ hgf₂ hgf₁]
  hom_self Y q i g hg := by rw [D.hom_self q g hg, ExactPairing.rightMate_id]
  hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ := by
    rw [← ExactPairing.comp_rightMate, hom_comp]

/- In the proofs below, the components of `D.rightDual` are the duals `(D.obj i)ᘁ` and its
transition morphisms are the mates of the inverses of `D.iso q f₁ f₂`, both by definition. The
objects occur in the types of all morphisms and cannot be rewritten there, so the terms given for
`comm` and after `exact` are compared with the goals by unfolding `DescentData.rightDual` and the
componentwise monoidal structure. -/

/-- The dual descent datum `D.rightDual` is a right dual of `D`, with componentwise evaluation and
coevaluation. -/
instance exactPairingRightDual : ExactPairing D D.rightDual where
  coevaluation' :=
    { hom i := η_ (D.obj i) (D.obj i)ᘁ
      comm Y q i₁ i₂ f₁ f₂ hf₁ hf₂ :=
        map_coevaluation_comp_δ_tensorHom_μ _ _ _ _ _ _ (D.iso q f₁ f₂) }
  evaluation' :=
    { hom i := ε_ (D.obj i) (D.obj i)ᘁ
      comm Y q i₁ i₂ f₁ f₂ hf₁ hf₂ :=
        map_evaluation_comp_η_ε _ _ _ _ _ _ (D.iso q f₁ f₂) }
  coevaluation_evaluation' := by
    ext i
    exact ExactPairing.coevaluation_evaluation (D.obj i) (D.obj i)ᘁ
  evaluation_coevaluation' := by
    ext i
    exact ExactPairing.evaluation_coevaluation (D.obj i) (D.obj i)ᘁ

/-- The evaluation of the dual descent datum is computed componentwise. -/
@[simp]
lemma evaluation_rightDual_hom (i : ι) :
    (ε_ D D.rightDual).hom i = ε_ (D.obj i) (D.obj i)ᘁ := (rfl)

/-- The coevaluation of the dual descent datum is computed componentwise. -/
@[simp]
lemma coevaluation_rightDual_hom (i : ι) :
    (η_ D D.rightDual).hom i = η_ (D.obj i) (D.obj i)ᘁ := (rfl)

/-- A descent datum has a right dual if its components do. The priority is low because the
components of the unit and of a tensor product have other right duals. -/
instance (priority := low) hasRightDual : HasRightDual D where
  rightDual := D.rightDual

end RightDual

/-- Descent data form a right rigid category if the categories over the members of the family are
right rigid. -/
instance rightRigidCategory [∀ i, RightRigidCategory (F.obj (.mk (op (X i))))] :
    RightRigidCategory (F.DescentData f) where
  rightDual _ := inferInstance

section ToDescentData

variable (M : F.obj (.mk (op S)))
  [hM : ∀ i, HasRightDual ((F.map (f i).op.toLoc).toFunctor.obj M)]

/- In this section, the components of the canonical descent data of `M` are the pullbacks
`(F.map (f i).op.toLoc).toFunctor.obj M` by definition. The objects occur in the types of all
morphisms and cannot be rewritten there, so the instance `hM i` and the `exact` below are compared
with the goals by unfolding `F.toDescentData f`. The latter also unfolds `DescentData.rightDual`,
and the composition and the tensor product of descent data, which are componentwise. -/

/-- The components of the canonical descent data of `M` are the pullbacks of `M`, so they have right
duals if these do. -/
instance hasRightDualToDescentDataObj (i : ι) :
    HasRightDual (((F.toDescentData f).obj M).obj i) := hM i

/-- The comparison of the canonical descent data of `Mᘁ` with the dual of the canonical descent data
of `M` has the comparisons for the pullback functors as components. -/
@[simp]
lemma mapRightDualIso_toDescentData_hom_hom [HasRightDual M] (i : ι) :
    ((F.toDescentData f).mapRightDualIso M).hom.hom i =
      ((F.map (f i).op.toLoc).toFunctor.mapRightDualIso M).hom := by
  refine ExactPairing.rightHom_ext (X := (F.map (f i).op.toLoc).toFunctor.obj M)
    (Y := ((F.map (f i).op.toLoc).toFunctor.obj M)ᘁ) ?_
  exact (congrArg (fun φ ↦ φ.hom i)
    ((F.toDescentData f).mapRightDualIso_hom_whiskerRight_evaluation M)).trans
    (Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := (F.map (f i).op.toLoc).toFunctor)
      M).symm

end ToDescentData

end DescentData

/-- If `F.toDescentData f` is an equivalence, an object `M` over `S` has a right dual if its
pullbacks to the members of the family do: the dual descent datum descends to a right dual. -/
@[instance_reducible]
noncomputable def hasRightDualOfToDescentData {ι : Type*} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)
    [(F.toDescentData f).IsEquivalence] (M : F.obj (.mk (op S)))
    [∀ i, HasRightDual ((F.map (f i).op.toLoc).toFunctor.obj M)] : HasRightDual M :=
  hasRightDualOfEquivalence (Adjunction.ofIsLeftAdjoint (F.toDescentData f)) M

end CategoryTheory.Pseudofunctor
