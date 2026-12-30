/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.SelfAlgebra
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.FreeValue
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.AlgebraAction
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyHoFunctor
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalHom
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge

/-!
# The functor on finite pointed sets with a marked point given by a module

Let `A` be a commutative algebra in a symmetric monoidal quasicategory `C`. A module `M` gives a
functor from the finite pointed sets with a marked point to the homotopy category of `C^⊗`. Its
values at the sets without marked point only depend on `A`.

## Main definitions

* `SSet.modulesOver.valueFunctor A M`: the functor `k ↦ M(k)` to the homotopy category.
* `SSet.modulesOver.valueMap A s`: the natural transformation given by a map of modules.

## Main results

* `SSet.modulesOver.map_value_self_edge`: the maps of the values of the free module `A^n ↦ A`.
* `SSet.modulesOver.value_null`, `SSet.modulesOver.mapShape_null_edge`: the values at the sets
  without marked point are the values of the algebra.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet.modulesOver

open HomotopyCategory moduleFamily

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} (A : (commAlgebras q : SSet) _⦋0⦌)

private noncomputable abbrev G :
    modulesOver A ⟶ ihomFamily q (moduleShape (𝟭 MarkedFinPointed.{u})) :=
  toModuleFamily A ≫ markedFamily.ι q _ _

private noncomputable abbrev valueFamily : nerve MarkedFinPointed.{u} ⊗ modulesOver A ⟶ X :=
  nerve MarkedFinPointed.{u} ◁ G A ≫ ihomFamily.ev q _

private lemma valueFamily_edge (M : (modulesOver A) _⦋0⦌) {k k' : MarkedFinPointed.{u}}
    (f : k ⟶ k') : (((nerve.edgeMk f).tensor (Edge.id M)).map (valueFamily A)).edge =
      (mapShape A M f).edge := by
  have h : (toModuleFamily A ≫ markedFamily.ι q _ _).app (op ⦋1⦌) (Edge.id M).edge =
      (Edge.id (functorOf A M)).edge := by
    rw [Edge.id_edge, Edge.id_edge]
    exact σ_naturality_apply _ _ _
  exact (congrArg (fun z ↦ (ihomFamily.ev q (moduleShape (𝟭 _))).app (op ⦋1⦌)
    ((nerve.edgeMk f).edge, z)) h).trans (ihomFamily.mapEdge_edge _ _).symm

lemma homMk_mapShape_id (M : (modulesOver A) _⦋0⦌) (k : MarkedFinPointed.{u}) :
    homMk (mapShape A M (𝟙 k)) = 𝟙 _ := by
  have h := (familyHoFunctor (valueFamily A) M).map_id k
  refine .trans ?_ (homMk_id _)
  refine homMk_eq_of_edge_eq (h.trans (homMk_id _).symm) (valueFamily_edge A M (𝟙 k)) ?_
  rw [Edge.id_edge, Edge.id_edge]
  exact congrArg (X.σ 0) (ihomFamily.ev_app_mk _ _)

lemma homMk_mapShape_comp (M : (modulesOver A) _⦋0⦌) {k k' k'' : MarkedFinPointed.{u}}
    (f : k ⟶ k') (g : k' ⟶ k'') :
    homMk (mapShape A M (f ≫ g)) = homMk (mapShape A M f) ≫ homMk (mapShape A M g) :=
  (homMk_comp_homMk_eq_of_edge_eq (valueFamily_edge A M f)
    (valueFamily_edge A M g) (valueFamily_edge A M (f ≫ g))
      ((familyHoFunctor (valueFamily A) M).map_comp f g).symm).symm

/-- The functor `k ↦ M(k)` from the finite pointed sets with a marked point to the homotopy
category. -/
@[expose]
noncomputable def valueFunctor (M : (modulesOver A) _⦋0⦌) :
    MarkedFinPointed.{u} ⥤ X.HomotopyCategory where
  obj k := .mk ((value A k).app _ M)
  map f := homMk (mapShape A M f)
  map_id := homMk_mapShape_id A M
  map_comp := homMk_mapShape_comp A M

/-- The natural transformation given by a map of modules. -/
@[expose]
noncomputable def valueMap {M M' : (modulesOver A) _⦋0⦌} (s : Edge M M') :
    valueFunctor A M ⟶ valueFunctor A M' where
  app k := homMk (s.map (value A k))
  naturality _ _ f := (ihomFamily.homMk_map_evalAt_comp_mapEdge
    (s.map (toModuleFamily A ≫ markedFamily.ι q _ _)) (nerve.edgeMk f)).symm

lemma valueMap_comp_valueMap {M M' M'' : (modulesOver A) _⦋0⦌} {s : Edge M M'} {t : Edge M' M''}
    {r : Edge M M''} (h : homMk s ≫ homMk t = homMk r) :
    valueMap A s ≫ valueMap A t = valueMap A r :=
  NatTrans.ext (funext fun k ↦ ((mapHomotopyCategory (value A k)).map_comp _ _).symm.trans
    (congrArg (mapHomotopyCategory (value A k)).map h))

lemma valueMap_id (M : (modulesOver A) _⦋0⦌) : valueMap A (.id M) = 𝟙 _ :=
  NatTrans.ext (funext fun k ↦
    (congrArg homMk (Edge.map_id M (value A k))).trans (homMk_id _))

variable {A}

lemma isHomLift_valueFunctor_map {n : FinPointed.{u}} {M : (modulesOver A) _⦋0⦌}
    (hM : (π A).app _ M = n.vertex) {k k' : MarkedFinPointed.{u}} (f : k ⟶ k') :
    (toBase q).IsHomLift (smashForget.map (X := (k, n)) (Y := (k', n)) (f, 𝟙 n))
      ((valueFunctor A M).map f) :=
  isHomLift_homMk_iff.2 (map_mapShape_edge hM f)

lemma isHomLift_valueMap_app {n n' : FinPointed.{u}} {g : n ⟶ n'} {M M' : (modulesOver A) _⦋0⦌}
    {s : Edge M M'} (hs : (s.map (π A)).edge = (nerve.edgeMk g).edge) (k : MarkedFinPointed.{u}) :
    (toBase q).IsHomLift (smashForget.map (X := (k, n)) (Y := (k, n')) (𝟙 k, g))
      ((valueMap A s).app k) := by
  refine isHomLift_homMk_iff.2 ?_
  refine (ihomFamily.map_map_evalAt_edge
    (s.map (toModuleFamily A ≫ markedFamily.ι q _ _)) (nerveEquiv.symm k)).trans ?_
  have h : (ihomFamily.π q (moduleShape (𝟭 MarkedFinPointed.{u}))).app _
      (s.map (toModuleFamily A ≫ markedFamily.ι q _ _)).edge = (nerve.edgeMk g).edge :=
    (congrArg (fun f ↦ f.app (op ⦋1⦌) s.edge) (toModuleFamily_ι_π (A := A))).trans hs
  refine (congrArg₂ (fun x y ↦ (moduleShape (𝟭 MarkedFinPointed.{u})).app (op ⦋1⦌) (x, y))
    ((Edge.id_edge _).trans (nerve.σ_zero_nerveEquiv_symm k)) h).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (A)

lemma map_value_self_edge (k : MarkedFinPointed.{u}) {n n' : FinPointed.{u}} (g : n ⟶ n') :
    (((nerve.edgeMk g).map (self A)).map (value A k)).edge = ((nerve.edgeMk
      (smashForget.map (X := (k, n)) (Y := (k, n')) (𝟙 k, g))).map (algebraSection A)).edge := by
  refine (congrArg (fun f ↦ f.app (op ⦋1⦌) (nerve.edgeMk g).edge)
    (self_evalAt A (nerveEquiv.symm k))).trans ?_
  refine congrArg (fun z ↦ (algebraSection A).app (op ⦋1⦌) z) ?_
  refine (congrArg (fun z ↦ (moduleShape (𝟭 MarkedFinPointed.{u})).app (op ⦋1⦌)
    (z, (nerve.edgeMk g).edge))
      ((const_app_one (nerveEquiv.symm k) (nerve.edgeMk g).edge).trans
      ((Edge.id_edge _).trans (nerve.σ_zero_nerveEquiv_symm k)))).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

private lemma moduleShape_null : moduleShape (nullShape.{u} ⋙ linear.{u}) =
    nerveMap (nullShape ⋙ linear) ▷ _ ≫ moduleShape (𝟭 MarkedFinPointed.{u}) :=
  moduleShape_comp (nullShape ⋙ linear) (𝟭 _)

private noncomputable abbrev nullFamily (q : X ⟶ nerve FinPointed.{u}) :
    ihomFamily q (moduleShape (𝟭 MarkedFinPointed.{u})) ⟶
      ihomFamily q (moduleShape (nullShape ⋙ linear.{u})) :=
  ihomFamily.restr q (nerveMap (nullShape ⋙ linear)) moduleShape_null

private lemma toModuleFamily_nullFamily :
    G A ≫ nullFamily q = π A ≫ self A ≫ G A ≫ nullFamily q := by
  have h : G A ≫ nullFamily q = π A ≫ base A ≫ markedFamily.ι q _ _ :=
    (Category.assoc _ _ _).trans
      ((congrArg (toModuleFamily A ≫ ·) (markedFamily.restr_ι _ _ _).symm).trans
        ((isPullback A).w_assoc _))
  rw [h, self_π_assoc]

private lemma nullFamily_ev {W : SSet.{u}}
    (g : W ⟶ ihomFamily q (moduleShape (𝟭 MarkedFinPointed.{u}))) :
    nerveMap (nullShape ⋙ linear.{u}) ▷ _ ≫ _ ◁ g ≫ ihomFamily.ev q _ =
      _ ◁ (g ≫ nullFamily q) ≫ ihomFamily.ev q _ := by
  rw [MonoidalCategory.whiskerLeft_comp_assoc, ihomFamily.whiskerLeft_restr_ev,
    whisker_exchange_assoc]

private lemma valueFamily_null : nerveMap (nullShape ⋙ linear.{u}) ▷ _ ≫ valueFamily A =
    nerveMap (nullShape ⋙ linear.{u}) ▷ _ ≫ _ ◁ (π A ≫ self A) ≫ valueFamily A := by
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, nullFamily_ev, nullFamily_ev]
  refine congrArg (fun f ↦ _ ◁ f ≫ ihomFamily.ev q _) ?_
  exact (toModuleFamily_nullFamily A).trans ((Category.assoc _ _ _).symm.trans
    (Category.assoc _ _ _).symm)

private lemma linear_map_null {n n' : FinPointed.{u}} (f : null n ⟶ null n') :
    (nullShape ⋙ linear.{u}).map f.hom = f :=
  ofBool_hom_ext ((incl_linear_map (nullShape.map f.hom)).trans (by
    change f.hom ≫ incl n' true = incl n true ≫ f.hom
    rw [incl_true, incl_true]
    exact (Category.comp_id _).trans (Category.id_comp _).symm))

/-- The values at the sets without marked point only depend on the image in the finite pointed
sets. -/
lemma value_null (n : FinPointed.{u}) : value A (null n) = π A ≫ self A ≫ value A (null n) := by
  have hn : (nerveMap (nullShape ⋙ linear.{u})).app _ n.vertex = nerveEquiv.symm (null n) :=
    nerveEquiv.injective rfl
  have hv {W : SSet.{u}} (g : W ⟶ modulesOver A) :
      CartesianMonoidalCategory.lift (const n.vertex) (𝟙 _) ≫
        nerveMap (nullShape ⋙ linear.{u}) ▷ _ ≫ _ ◁ g ≫ valueFamily A = g ≫ value A (null n) := by
    rw [lift_whiskerRight_assoc, const_comp, hn, ← MonoidalCategory.whiskerLeft_comp_assoc]
    have h := ihomFamily.comp_evalAt (g ≫ G A) (nerveEquiv.symm (null n))
    rw [Category.assoc, Category.assoc] at h
    rw [h, lift_whiskerLeft_assoc, Category.id_comp]
  have h := hv (𝟙 _)
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp, valueFamily_null,
    hv] at h
  exact h.symm.trans (Category.assoc _ _ _)

lemma mapShape_null_edge {M M' : (modulesOver A) _⦋0⦌} (h : (π A).app _ M = (π A).app _ M')
    {n n' : FinPointed.{u}} (f : null n ⟶ null n') :
    (mapShape A M f).edge = (mapShape A M' f).edge := by
  suffices H : ∀ M, (mapShape A M f).edge =
      (valueFamily A).app _
        ((nerve.edgeMk f).edge, (self A).app _ (Edge.id ((π A).app _ M)).edge) by
    rw [H, H, h]
  intro M
  rw [← valueFamily_edge]
  have h := congrArg (fun g ↦ g.app (op ⦋1⦌) ((nerve.edgeMk f.hom).edge, (Edge.id M).edge))
    (valueFamily_null A)
  have hf : (nerveMap (nullShape ⋙ linear.{u})).app _ (nerve.edgeMk f.hom).edge =
      (nerve.edgeMk f).edge :=
    (nerveMap_app_mk₁ _ _).trans (congrArg (fun g ↦ (nerve.edgeMk g).edge) (linear_map_null f))
  refine .trans (congrArg (fun z ↦ (valueFamily A).app (op ⦋1⦌) (z, (Edge.id M).edge)) hf.symm)
    (h.trans ?_)
  refine congrArg₂ (fun x y ↦ (valueFamily A).app (op ⦋1⦌) (x, (self A).app _ y)) hf ?_
  rw [Edge.id_edge, Edge.id_edge]
  exact σ_naturality_apply _ _ _

end SSet.modulesOver
