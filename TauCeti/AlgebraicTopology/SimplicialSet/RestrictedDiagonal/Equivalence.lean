/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.ParameterizedExtension
public import Mathlib.CategoryTheory.Functor.Hom
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Precomposition
import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.Extension
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration.InternalHom

/-!
# The restricted-diagonal theorem

For any bisimplicial set `X`, restriction from the diagonal to the restricted diagonal
is a categorical equivalence. We prove this by extending diagrams with values in an
arbitrary quasicategory `Q`. Over each simplex of the restricted diagonal, the extension
problem reduces to extending a diagram on the ordinary diagonal of a compactification
bisimplex to the nerve of the interval poset. The relative inner anodyne inclusions allow
these extensions to be chosen compatibly with all simplicial operators.

We prove the result for a simplicial family of bisimplicial sets, taking the
diagonal with the family parameter. In degree `n` we extend diagrams on the
compactification bisimplex times the parameter simplex `Δ[n]`. The ordinary
theorem is the case of a constant family.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Theorem 4.27.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SSet

universe u

noncomputable section

namespace TauCeti

/-- For a simplicial family of bisimplicial sets, restrict from the full bisimplex
to the compactification bisimplex in the degree of the parameter. -/
@[expose]
public def familyRestrictedDiagonalMap
    (X : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u) :
    bisimplex.op.prod' X ⋙ Functor.hom _ ⟶
      compactificationBisimplex.op.prod' X ⋙ Functor.hom _ :=
  Functor.whiskerRight (NatTrans.prod' (NatTrans.op compactificationBisimplexToBisimplex)
    (𝟙 X)) (Functor.hom _)

namespace compactificationBisimplex

private abbrev Bi := SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u
private abbrev diag (K : SimplexCategory ⥤ Bi.{u}) (X : SimplexCategoryᵒᵖ ⥤ Bi.{u}) :=
  K.op.prod' X ⋙ Functor.hom _
private abbrev intervals := compactificationBisimplex.{u} ⋙ restrictedDiagonalFunctor
private abbrev diagrams (Q : SSet.{u}) : SSet.{u} :=
  (intervals ⊗ SSet.stdSimplex).op ⋙ yoneda.obj Q

/-- Read off the diagonal chain at the universal parameter simplex. -/
private def evaluate (Q : SSet.{u}) : diagrams Q ⟶ Q where
  app m := TypeCat.ofHom fun φ ↦ φ.app m (𝟙 _, stdSimplex.objEquiv.symm (𝟙 _))
  naturality m n θ := by
    ext φ
    change ((intervals.obj m.unop ⊗ SSet.stdSimplex.obj m.unop) ⟶ Q) at φ
    let z : (intervals.obj m.unop ⊗ SSet.stdSimplex.obj m.unop).obj m :=
      (𝟙 _, stdSimplex.objEquiv.symm (𝟙 _))
    exact φ.naturality_apply θ z

variable {X : SimplexCategoryᵒᵖ ⥤ Bi.{u}} {Q T : SSet.{u}}

/-- Postcompose with a bisimplicial diagram and vary its parameter. -/
private def read (K : SimplexCategory ⥤ Bi.{u}) {A : Bi.{u}} {n : SimplexCategoryᵒᵖ}
    (σ : A ⟶ X.obj n) :
    (K.op ⋙ yoneda.obj A) ⊗ SSet.stdSimplex.obj n.unop ⟶ diag K X where
  app _ := TypeCat.ofHom fun z ↦ z.1 ≫ σ ≫ X.map (stdSimplex.objEquiv z.2).op
  naturality m p θ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    change (K.map θ.unop ≫ z.1) ≫ σ ≫ X.map ((stdSimplex.objEquiv z.2).op ≫ θ) =
      K.map θ.unop ≫ (z.1 ≫ σ ≫ X.map (stdSimplex.objEquiv z.2).op) ≫ X.map θ
    rw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc]

private lemma read_naturality (K L : SimplexCategory ⥤ Bi.{u})
    {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (σ : L.obj m.unop ⟶ X.obj m) :
    read K (L.map θ.unop ≫ σ ≫ X.map θ) =
      (Functor.whiskerLeft K.op (yoneda.map (L.map θ.unop)) ⊗ₘ SSet.stdSimplex.map θ.unop) ≫
        read K σ := by
  ext p z : 4
  change z.1 ≫ (L.map θ.unop ≫ σ ≫ X.map θ) ≫ X.map (stdSimplex.objEquiv z.2).op =
    (z.1 ≫ L.map θ.unop) ≫ σ ≫ X.map (θ ≫ (stdSimplex.objEquiv z.2).op)
  rw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc]

private def onDiagonal (v : diag bisimplex X ⟶ Q) :
    diag compactificationBisimplex X ⟶ (diagonal ⊗ SSet.stdSimplex).op ⋙ yoneda.obj Q where
  app _ := TypeCat.ofHom fun τ ↦ read bisimplex τ ≫ v
  naturality m n θ := by
    refine ConcreteCategory.hom_ext _ _ fun τ => ?_
    exact (read_naturality bisimplex compactificationBisimplex θ τ =≫ v).trans
      (Category.assoc _ _ _)

private def onRestricted (g : diag compactificationBisimplex X ⟶ Q) :
    diag compactificationBisimplex X ⟶ diagrams Q where
  app _ := TypeCat.ofHom fun τ ↦ read compactificationBisimplex τ ≫ g
  naturality m n θ := by
    refine ConcreteCategory.hom_ext _ _ fun τ => ?_
    exact (read_naturality compactificationBisimplex compactificationBisimplex θ τ =≫ g).trans
      (Category.assoc _ _ _)

private def onAmbient (v : diag bisimplex X ⟶ Q) :
    diag bisimplex X ⟶ diagrams Q where
  app m := TypeCat.ofHom fun σ ↦
    (diagonalExtension (𝟙 (bisimplex.obj m.unop)) ▷ SSet.stdSimplex.obj m.unop) ≫
      read bisimplex σ ≫ v
  naturality m n θ := by
    refine ConcreteCategory.hom_ext _ _ fun σ => ?_
    change bisimplex.obj m.unop ⟶ X.obj m at σ
    refine NatTrans.ext (funext fun p => ConcreteCategory.hom_ext _ _ fun z => ?_)
    change v.app p ((diagonalExtension (𝟙 (bisimplex.obj n.unop))).app p z.1 ≫
      (bisimplex.map θ.unop ≫ σ ≫ X.map θ) ≫
      X.map (stdSimplex.objEquiv z.2).op) = v.app p (
        (diagonalExtension (𝟙 (bisimplex.obj m.unop))).app p
          (z.1 ≫ compactificationBisimplex.map θ.unop) ≫ σ ≫
          X.map (θ ≫ (stdSimplex.objEquiv z.2).op))
    erw [diagonalExtension_app_apply, diagonalExtension_app_apply, extend_comp, extend_map,
      Functor.map_comp]
    simp only [Category.comp_id, Category.assoc]

private lemma onRestricted_evaluate (g : diag compactificationBisimplex X ⟶ Q) :
    onRestricted g ≫ evaluate Q = g := by
  ext m τ
  change g.app m (𝟙 _ ≫ τ ≫ X.map (𝟙 m)) = g.app m τ
  erw [X.map_id, Category.comp_id, Category.id_comp]

private lemma onAmbient_evaluate (v : diag bisimplex X ⟶ Q) :
    onAmbient v ≫ evaluate Q = v := by
  ext m σ
  change v.app m ((diagonalExtension (𝟙 (bisimplex.obj m.unop))).app m (𝟙 _) ≫
    σ ≫ X.map (𝟙 m)) = v.app m σ
  erw [diagonalExtension_app_id, X.map_id, Category.comp_id, Category.id_comp]

private lemma onAmbient_restrict (v : diag bisimplex X ⟶ Q) :
    onAmbient v ≫ parameterRestriction Q = familyRestrictedDiagonalMap X ≫ onDiagonal v := by
  ext n σ : 4
  change bisimplex.obj n.unop ⟶ X.obj n at σ
  refine NatTrans.ext (funext fun p => ConcreteCategory.hom_ext _ _ fun z => ?_)
  change v.app p ((diagonalExtension (𝟙 (bisimplex.obj n.unop))).app p
      ((restrictedDiagonalMap _).app p z.1) ≫ σ ≫ X.map (stdSimplex.objEquiv z.2).op) =
    v.app p (z.1 ≫ (compactificationBisimplexToBisimplex.app n.unop ≫ σ ≫ 𝟙 _) ≫
      X.map (stdSimplex.objEquiv z.2).op)
  have e := congrArg (fun a => a.app p z.1)
    (restrictedDiagonalMap_diagonalExtension (𝟙 (bisimplex.obj n.unop)))
  change (diagonalExtension (𝟙 (bisimplex.obj n.unop))).app p
    ((restrictedDiagonalMap _).app p z.1) =
      z.1 ≫ compactificationBisimplexToBisimplex.app n.unop ≫ 𝟙 _ at e
  rw [e]
  simp only [Category.comp_id, Category.assoc]
  erw [Category.assoc]

private lemma onRestricted_restrict (g : diag compactificationBisimplex X ⟶ Q) :
    onRestricted g ≫ parameterRestriction Q = onDiagonal (familyRestrictedDiagonalMap X ≫ g) := by
  ext n τ : 4
  refine NatTrans.ext (funext fun p => ConcreteCategory.hom_ext _ _ fun z => ?_)
  change g.app p (((restrictedDiagonalMap _).app p z.1) ≫
    τ ≫ X.map (stdSimplex.objEquiv z.2).op) = g.app p
      (compactificationBisimplexToBisimplex.app p.unop ≫
        (z.1 ≫ τ ≫ X.map (stdSimplex.objEquiv z.2).op) ≫ 𝟙 _)
  erw [restrictedDiagonalMap_app_apply, Category.comp_id, Category.assoc]

private def postcompose (t : Q ⟶ T) : diagrams Q ⟶ diagrams T :=
  Functor.whiskerLeft _ (yoneda.map t)

private lemma postcompose_evaluate (t : Q ⟶ T) :
    postcompose t ≫ evaluate T = evaluate Q ≫ t :=
  rfl

private lemma postcompose_restrict (t : Q ⟶ T) :
    postcompose t ≫ parameterRestriction T =
      parameterRestriction Q ≫ Functor.whiskerLeft (diagonal ⊗ SSet.stdSimplex).op (yoneda.map t) :=
  rfl

/-- Any two coherent extensions of the same family yield isomorphic diagrams on evaluation. -/
private lemma compare_evaluations [Q.Quasicategory] {A : SSet.{u}} (a b : A ⟶ diagrams Q)
    (h : a ≫ parameterRestriction Q = b ≫ parameterRestriction Q) :
    Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv A Q).symm (a ≫ evaluate Q)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv A Q).symm (b ≫ evaluate Q))) := by
  have e := HomotopyCategory.nonempty_iso_mk_ihom_of_rlp_monomorphisms
    (rlp_monomorphisms_parameterRestriction Q) h
  have e' := e.map (mapHomotopyCategory ((ihom A).map (evaluate Q))).mapIso
  have ev (c : A ⟶ diagrams Q) :
      ((ihom A).map (evaluate Q)).app _ ((ihomObj₀Equiv A _).symm c) =
      (ihomObj₀Equiv A Q).symm (c ≫ evaluate Q) := by
    apply (ihomObj₀Equiv A Q).injective
    simp
  rwa [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk, ev, ev] at e'

end compactificationBisimplex

open compactificationBisimplex

/-- The restriction map remains a categorical equivalence after taking the diagonal
with a simplicial parameter. The family need not be constant or satisfy any fibrancy
condition. -/
public theorem familyRestrictedDiagonalMap_isEquivalence_hoFunctor
    (X : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u)
    (Q : SSet.{u}) [Q.Quasicategory] :
    (SSet.hoFunctor.map
      ((MonoidalClosed.pre (familyRestrictedDiagonalMap X)).app Q)).toFunctor.IsEquivalence := by
  refine isEquivalence_hoFunctor_map_pre_of_exists_extension _ ?_ Q
  intro T _ v
  have := isSplitEpi_of_rlp_monomorphisms (rlp_monomorphisms_parameterRestriction T)
  let l := onDiagonal v ≫ section_ (parameterRestriction T)
  have hl : l ≫ parameterRestriction T = onDiagonal v := by simp [l]
  refine ⟨l ≫ evaluate T, ?_, ?_⟩
  · have e := compare_evaluations (familyRestrictedDiagonalMap X ≫ l) (onAmbient v)
      (by rw [Category.assoc, hl, onAmbient_restrict])
    rwa [Category.assoc, onAmbient_evaluate] at e
  · intro U _ t g hg
    have e := compare_evaluations (l ≫ postcompose t) (onRestricted g) (by
      rw [Category.assoc, postcompose_restrict, ← Category.assoc, hl,
        onRestricted_restrict, ← hg]
      rfl)
    rw [Category.assoc, postcompose_evaluate, onRestricted_evaluate] at e
    rwa [Category.assoc]

/-- **Liu–Zheng, Theorem 4.27.** For every bisimplicial set `X` and every quasicategory `Q`,
restriction along the map from the ordinary to the restricted diagonal induces an equivalence
of homotopy categories of diagrams with values in `Q`. -/
public theorem restrictedDiagonalMap_isEquivalence_hoFunctor
    (X : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u) (Q : SSet.{u}) [Q.Quasicategory] :
    (SSet.hoFunctor.map
      ((MonoidalClosed.pre (restrictedDiagonalMap X)).app Q)).toFunctor.IsEquivalence :=
  by
    let Y := (Functor.const SimplexCategoryᵒᵖ).obj X
    have h : familyRestrictedDiagonalMap Y = restrictedDiagonalMap X := by
      ext n σ : 4
      change compactificationBisimplexToBisimplex.app n.unop ≫ σ ≫ 𝟙 X =
        (restrictedDiagonalMap X).app n σ
      rw [restrictedDiagonalMap_app_apply]
      rfl
    rw [← h]
    exact familyRestrictedDiagonalMap_isEquivalence_hoFunctor Y Q

end TauCeti
