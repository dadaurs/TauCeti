/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.Subcategory
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.OfMono
import TauCeti.AlgebraicTopology.SimplicialNerve.Homotopy

/-!
# Categorical equivalences are equivalences in the quasicategory of quasicategories

Let `P` be a class of quasicategories and `W` a class of functors which is closed under composition.
We show that a categorical equivalence `F : X ⟶ Y` between quasicategories satisfying `P` is an
equivalence in the subquasicategory of `Cat∞` determined by `P` and `W`, provided that the
categorical equivalences lie in `W`
(`SSet.CatInftyΔ.isEquivalence_edgeEquiv_symm`).

## References

* J. Lurie, *Higher Topos Theory*, §3.0.
-/

public section

open CategoryTheory MonoidalClosed MonoidalCategory Opposite Simplicial SimplicialCategory
  SimplicialNerve

universe u

namespace SSet.CatInftyΔ

open QCat

variable (P : ObjectProperty QCat.{u}) (W : FunctorProperty.{u}) [W.IsMultiplicative]

variable {X Y Z : QCat.{u}} (hx : P X) (hy : P Y) (hz : P Z)

/-- The morphism of the restricted simplicial category given by a functor satisfying `W`. -/
private noncomputable def mor (F : X ⟶ Y) (hF : W F) : objMk P W X hx ⟶ objMk P W Y hy :=
  ObjectProperty.homMk ⟨ObjectProperty.homMk (InducedCategory.homMk F.hom), hF⟩

private lemma toSSet_map_app_homEquiv' (F : X ⟶ Y) (hF : W F) :
    ((toSSet P W).map (objMk P W X hx) (objMk P W Y hy)).app _
        (homEquiv' _ _ (mor P W hx hy F hF)) =
      (ihomObj₀Equiv X.obj Y.obj).symm F.hom := by
  rw [← homEquiv'_eq]
  refine congrArg (unitHomEquiv _) (?_ : eHomEquiv SSet (mor P W hx hy F hF) ≫
    (toSSet P W).map (objMk P W X hx) (objMk P W Y hy) = eHomEquiv SSet F)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ((ihom X.obj).obj Y.obj).core.ι)
    (WideSubcategory.eHomEquiv_ι (mor P W hx hy F hF).hom)).trans ?_)
  exact CoreEnriched.eHomEquiv_ι _

private lemma nonempty_edge {F G : X ⟶ Y} (hF : W F) (hG : W G) (α : F ≅ G) :
    Nonempty ((sHom (objMk P W X hx) (objMk P W Y hy)).Edge
      (homEquiv' _ _ (mor P W hx hy F hF)) (homEquiv' _ _ (mor P W hx hy G hG))) := by
  obtain ⟨a, ha⟩ := exists_isEquivalence_of_iso α
  have hj : Function.Injective
      (((toSSet P W).map (objMk P W X hx) (objMk P W Y hy)).app (op ⦋0⦌)) :=
    (mono_iff_injective _).1 inferInstance
  obtain ⟨t, ht⟩ : ∃ t, ((toSSet P W).map (objMk P W X hx) (objMk P W Y hy)).app
      (op ⦋1⦌) t = a.edge := by
    let b : Edge (X := functorsOfProperty W X Y) ⟨_, (mem_functorsOfProperty_iff W F).2 hF⟩
        ⟨_, (mem_functorsOfProperty_iff W G).2 hG⟩ :=
      a.toSubcomplex _ (by
        rw [functorsOfProperty_eq]
        refine (a.mem_fullEnhancedSubcategory_obj_iff _).2 ⟨?_, ?_⟩
        · rwa [← homEquiv'_eq, Equiv.symm_apply_apply]
        · rwa [← homEquiv'_eq, Equiv.symm_apply_apply])
    have hb : b.IsEquivalence :=
      (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff _ b).1 ha
    refine ⟨(sHomIso P W hx hy).inv.app _ ⟨b.edge, (b.edge_mem_core_iff).2 hb⟩, ?_⟩
    have h := sHomIso_hom_comp_ι_ι P W hx hy
    rw [← Iso.eq_inv_comp] at h
    exact (ConcreteCategory.congr_hom (congrArg (fun φ ↦ NatTrans.app φ (op ⦋1⦌)) h) _).symm
  exact ⟨.mk t
    (hj (((SSet.δ_naturality_apply _ _ _).trans (congrArg _ ht)).trans
      (a.src_eq.trans (toSSet_map_app_homEquiv' P W hx hy F hF).symm)))
    (hj (((SSet.δ_naturality_apply _ _ _).trans (congrArg _ ht)).trans
      (a.tgt_eq.trans (toSSet_map_app_homEquiv' P W hx hy G hG).symm)))⟩

/-- **Categorical equivalences are equivalences in subquasicategories of `Cat∞`.** -/
theorem isEquivalence_edgeEquiv_symm {F : X ⟶ Y}
    (hF : IsCategoricalEquivalence F) (hW : W F)
    (hW' : ∀ G : Y ⟶ X, IsCategoricalEquivalence G → W G) :
    ((edgeEquiv P W hx hy).symm ⟨F, hW⟩).IsEquivalence := by
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence F).1 hF
  have hG : W e.inv := hW' _ ((isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩)
  obtain ⟨a⟩ := nonempty_edge P W hx hx (W.id_mem X) (W.comp_mem _ _ hW hG) e.unit
  obtain ⟨b⟩ := nonempty_edge P W hy hy (W.id_mem Y) (W.comp_mem _ _ hG hW) e.counit.symm
  have h : (edgeEquiv P W hx hy).symm ⟨e.hom, hW⟩ = edgeMk (mor P W hx hy e.hom hW) :=
    (Equiv.symm_apply_eq _).2 (edgeEquiv_edgeMk P W hx hy (mor P W hx hy e.hom hW)).symm
  rw [h]
  exact isEquivalence_edgeMk (f := mor P W hx hy e.hom hW) (g := mor P W hy hx e.inv hG) a b

end SSet.CatInftyΔ
