/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DoldKan.DoldPuppe.Connective
public import TauCeti.AlgebraicTopology.DoldKan.DoldPuppe.Const
public import TauCeti.AlgebraicTopology.DoldKan.Projective.Basic
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-!
# Natural comparisons for Dold–Puppe derived functors

We derive natural transformations and compute the derived functors of the constant
and identity functors. The comparison on a projective object uses the resolution
concentrated in degree zero.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.Connective ComplexShape

variable {C D : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  [Category* D] [Abelian D] [HasDerivedCategory D]

/-- Extension by zero followed by localization sends a chain homotopy equivalence
to an isomorphism. -/
@[expose]
def HomotopyEquiv.ofChainsIso {K L : ChainComplex C ℕ} (e : HomotopyEquiv K L) :
    (ofChains C).obj K ≅ (ofChains C).obj L where
  hom := (ofChains C).map e.hom
  inv := (ofChains C).map e.inv
  hom_inv_id := by
    rw [← Functor.map_comp, ← (ofChains C).map_id]
    exact Q_map_eq_of_homotopy C (e.homotopyHomInvId.extend embeddingDownNat)
  inv_hom_id := by
    rw [← Functor.map_comp, ← (ofChains C).map_id]
    exact Q_map_eq_of_homotopy C (e.homotopyInvHomId.extend embeddingDownNat)

/-- Realization of the complex concentrated in homological degree `n`. -/
def DerivedCategory.ofChainsSingleIso (X : C) (n : ℕ) :
    (ofChains C).obj ((HomologicalComplex.single C (.down ℕ) n).obj X) ≅
      (singleFunctor C (-(n : ℤ))).obj X :=
  Q.mapIso (HomologicalComplex.extendSingleIso embeddingDownNat X n _ rfl) ≪≫
    (singleFunctorIsoCompQ C _).symm.app X

variable [EnoughProjectives C]

namespace CategoryTheory

variable (C D) in
/-- Derivation by Dold–Puppe is functorial in the possibly non-additive functor. -/
@[expose]
def connectiveDoldPuppeFunctor : (C ⥤ D) ⥤ Connective C ⥤ DerivedCategory D where
  obj F := F.connectiveDoldPuppe
  map {F G} α :=
    { app X := (ofChains D).map (((doldPuppe C D).map α).app (resolution X).complex)
      naturality X Y f := by
        change (ofChains D).map (F.doldPuppeFunctor.map ((resolution X).lift (resolution Y) f)) ≫
          (ofChains D).map (((doldPuppe C D).map α).app (resolution Y).complex) =
          (ofChains D).map (((doldPuppe C D).map α).app (resolution X).complex) ≫
          (ofChains D).map (G.doldPuppeFunctor.map ((resolution X).lift (resolution Y) f))
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (ofChains D).map (((doldPuppe C D).map α).naturality
          ((resolution X).lift (resolution Y) f)) }
  map_id F := by
    apply NatTrans.ext
    funext X
    change (ofChains D).map (((doldPuppe C D).map (𝟙 F)).app (resolution X).complex) = 𝟙 _
    rw [Functor.map_id, NatTrans.id_app, Functor.map_id]
  map_comp {F G H} α β := by
    apply NatTrans.ext
    funext X
    change (ofChains D).map (((doldPuppe C D).map (α ≫ β)).app (resolution X).complex) =
      (ofChains D).map (((doldPuppe C D).map α).app (resolution X).complex) ≫
          (ofChains D).map (((doldPuppe C D).map β).app (resolution X).complex)
    rw [Functor.map_comp, NatTrans.comp_app, Functor.map_comp]

/-- The derived functor of a constant functor is constant in degree zero. -/
def Functor.connectiveDoldPuppeConstIso (B : D) :
    ((Functor.const C).obj B).connectiveDoldPuppe ≅
      (Functor.const _).obj ((singleFunctor D 0).obj B) :=
  NatIso.ofComponents (fun X ↦
    (Functor.doldPuppeFunctorConstHomotopyEquiv B (resolution X).complex).ofChainsIso ≪≫
      ofChainsSingleIso B 0) fun {X Y} f ↦ by
    let g := (resolution X).lift (resolution Y) f
    let a := Functor.doldPuppeFunctorConstHom C B
    simp only [HomotopyEquiv.ofChainsIso,
      ← Functor.doldPuppeFunctorConstHom_app]
    change (ofChains D).map (((Functor.const C).obj B).doldPuppeFunctor.map g) ≫
        (ofChains D).map (a.app _) ≫ (ofChainsSingleIso B 0).hom =
      ((ofChains D).map (a.app _) ≫ (ofChainsSingleIso B 0).hom) ≫ 𝟙 _
    rw [Category.comp_id, ← Category.assoc, ← Functor.map_comp, a.naturality]
    simp

variable (C) in
/-- The derived identity is the inclusion of the connective subcategory. -/
def Functor.connectiveDoldPuppeIdIso :
    (𝟭 C).connectiveDoldPuppe ≅ ((TStructure.t (C := C)).le 0).ι :=
  let a := (𝟭 C).doldPuppeFunctorAdditiveHom ≫
    (Functor.mapHomologicalComplexIdIso C (.down ℕ)).hom
  NatIso.ofComponents (fun X ↦
    (((𝟭 C).doldPuppeFunctorAdditiveHomotopyEquiv (resolution X).complex).trans
      (HomotopyEquiv.ofIso ((Functor.mapHomologicalComplexIdIso C (.down ℕ)).app _))).ofChainsIso ≪≫
        (resolution X).iso) fun {X Y} f ↦ by
    let g := (resolution X).lift (resolution Y) f
    simp only [HomotopyEquiv.ofChainsIso, HomotopyEquiv.trans_hom,
      ← Functor.doldPuppeFunctorAdditiveHom_app]
    change (ofChains C).map ((𝟭 C).doldPuppeFunctor.map g) ≫
        (ofChains C).map (a.app _) ≫ (resolution Y).iso.hom =
      ((ofChains C).map (a.app _) ≫ (resolution X).iso.hom) ≫ f.hom
    rw [← Category.assoc, ← Functor.map_comp, a.naturality, Functor.map_comp,
      Functor.id_map, Resolution.ofChains_map_lift]
    simp

end CategoryTheory
