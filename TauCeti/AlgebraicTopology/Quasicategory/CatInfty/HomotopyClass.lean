/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.MappingSpace
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory

import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
import TauCeti.AlgebraicTopology.SimplicialNerve.Homotopy

/-!
# Classes of functors in subquasicategories of `Cat∞`

Let `P` be a class of quasicategories and `W` a class of functors which is closed under composition.
A functor in `W` between quasicategories in `P` determines an edge of the corresponding
subquasicategory of `Cat∞`. We show that isomorphic functors determine the same morphism of its
homotopy category, and we compute the effect of the functors `SSet.CatInftyΔ.ofMono` on these edges.

## Main results

* `SSet.CatInftyΔ.homMk_edgeMk_homMk_eq`: isomorphic functors have the same class.
* `SSet.CatInftyΔ.exists_edgeMk_map_ofMono`: the value of `SSet.CatInftyΔ.ofMono` on edges.

## References

* J. Lurie, *Higher Topos Theory*, §3.0.
-/

public section

open CategoryTheory MonoidalClosed MonoidalCategory Opposite Simplicial SimplicialCategory
  SimplicialNerve

universe u

namespace SSet.CatInftyΔ

open QCat

section

variable (P : ObjectProperty QCat.{u}) (W : FunctorProperty.{u}) [W.IsMultiplicative]

variable {X Y : QCat.{u}} (hx : P X) (hy : P Y)

/-- The vertex of the mapping space given by a functor is the functor, as a vertex of the internal
hom. -/
lemma toSSet_map_app_homEquiv' (F : X ⟶ Y) (hF : W F) :
    ((toSSet P W).map (objMk P W X hx) (objMk P W Y hy)).app _
        (homEquiv' _ _ (homMk P W hx hy F hF)) =
      (ihomObj₀Equiv X.obj Y.obj).symm F.hom := by
  rw [← homEquiv'_eq]
  refine congrArg (unitHomEquiv _) (eHomEquiv_homMk_toSSet_map P W hx hy F hF)

/-- Isomorphic functors are joined by an edge of the mapping space. -/
lemma nonempty_edge {F G : X ⟶ Y} (hF : W F) (hG : W G) (α : F ≅ G) :
    Nonempty ((sHom (objMk P W X hx) (objMk P W Y hy)).Edge
      (homEquiv' _ _ (homMk P W hx hy F hF)) (homEquiv' _ _ (homMk P W hx hy G hG))) := by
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

/-- **Isomorphic functors determine the same morphism** of the homotopy category of a
subquasicategory of `Cat∞`. -/
theorem homMk_edgeMk_homMk_eq {F G : X ⟶ Y} (hF : W F) (hG : W G) (h : Nonempty (F ≅ G)) :
    HomotopyCategory.homMk (edgeMk (homMk P W hx hy F hF)) =
      HomotopyCategory.homMk (edgeMk (homMk P W hx hy G hG)) :=
  homMk_edgeMk_eq (nonempty_edge P W hx hy hF hG h.some).some

end

section OfMono

variable {P P' : ObjectProperty QCat.{u}} {W W' : FunctorProperty.{u}} [W.IsMultiplicative]
  [W'.IsMultiplicative] (Φ : QCat.{u} → QCat.{u}) (hΦ : ∀ X, P X → P' (Φ X)) (i : ∀ X, Φ X ⟶ X)
  [∀ X, Mono (i X).hom]
  (r : ∀ X Y : QCat.{u}, P X → P Y →
    ((functorsOfProperty W X Y : SSet) ⟶ functorsOfProperty W' (Φ X) (Φ Y)))
  (hr : ∀ (X Y : QCat.{u}) (hX : P X) (hY : P Y),
    r X Y hX hY ≫ (functorsOfProperty W' (Φ X) (Φ Y)).ι ≫ (ihom _).map (i Y).hom =
      (functorsOfProperty W X Y).ι ≫ (pre (i X).hom).app _)

/-- **The value of `ofMono` on edges.** The functor of subquasicategories of `Cat∞` given by
`SSet.CatInftyΔ.ofMono` takes a functor `F : X ⟶ Y` to a functor `Φ X ⟶ Φ Y` which is compatible
with `F` and with the monomorphisms `i`. -/
theorem exists_edgeMk_map_ofMono {X Y : QCat.{u}} (hX : P X) (hY : P Y) (F : X ⟶ Y) (hF : W F) :
    ∃ (G : Φ X ⟶ Φ Y) (hG : W' G), G ≫ i Y = i X ≫ F ∧
      ((edgeMk (homMk P W hX hY F hF)).map (simplicialNerveMap (ofMono Φ hΦ i r hr))).edge =
        (edgeMk (homMk P' W' (hΦ _ hX) (hΦ _ hY) G hG)).edge := by
  let m : objMk P' W' (Φ X) (hΦ _ hX) ⟶ objMk P' W' (Φ Y) (hΦ _ hY) :=
    (eHomEquiv SSet).symm (eHomEquiv SSet (homMk P W hX hY F hF) ≫
      ofMonoMap Φ hΦ r (objMk P W X hX) (objMk P W Y hY))
  refine ⟨toQCat.map m.hom.hom, m.hom.property, ?_, ?_⟩
  · have hm : homEquiv' _ _ m = (ofMonoMap Φ hΦ r (objMk P W X hX) (objMk P W Y hY)).app _
        (homEquiv' _ _ (homMk P W hX hY F hF)) :=
      congrArg (unitHomEquiv _) (Equiv.apply_symm_apply (eHomEquiv SSet) _)
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (ofMonoMap_comp Φ hΦ i r hr (objMk P W X hX) (objMk P W Y hY)) (op ⦋0⦌))
      (homEquiv' _ _ (homMk P W hX hY F hF))
    have h₁ := toSSet_map_app_homEquiv' P' W' (hΦ _ hX) (hΦ _ hY) (toQCat.map m.hom.hom)
      m.hom.property
    refine ObjectProperty.hom_ext _ ((ihomObj₀Equiv _ _).symm.injective ?_)
    refine Eq.trans ?_ ((congrArg (((pre (i X).hom).app Y.obj).app _)
      (toSSet_map_app_homEquiv' P W hX hY F hF)).trans (pre_app_app_ihomObj₀Equiv_symm _ _))
    refine Eq.trans ?_ (((congrArg (((ihom _).map (i Y).hom).app _)
      ((congrArg _ hm.symm).trans h₁)).symm.trans h).trans ?_)
    · have key {K Z T : SSet.{u}} (p : Z ⟶ T) (f : K ⟶ Z) : (ihomObj₀Equiv _ _).symm (f ≫ p) =
          ((ihom K).map p).app _ ((ihomObj₀Equiv _ _).symm f) := by
        rw [Equiv.symm_apply_eq, ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply]
      exact key _ _
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (eHomWhiskerRight_eq (i X).hom Y.obj) (op ⦋0⦌)) _
  · exact (congrArg Edge.edge (edgeMk_map_simplicialNerveMap _ _)).trans (Edge.ofEq_edge _ _ _)

end OfMono

end SSet.CatInftyΔ
