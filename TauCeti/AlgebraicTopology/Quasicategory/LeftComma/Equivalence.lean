/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.LeftComma.Map
public import TauCeti.AlgebraicTopology.Quasicategory.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.LeftComma.Universal

/-!
# Universal arrows and categorical equivalences

Let `f' = f ≫ β` where `β` is a categorical equivalence. Then `β` sends the universal arrow
`f c ⟶ b` to a universal arrow `f' c ⟶ β b`.

## Main results

* `SSet.leftComma.isTerminalVertex_map_of_isCategoricalEquivalence`

## References

* J. Lurie, *Higher Topos Theory*, §5.2.
-/

public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.leftComma

open HomotopyCategory QCat

private lemma bijective_comp {A B B' : Type*} [Category* A] [Category* B] [Category* B']
    (F : A ⥤ B) (Q : B ⥤ B') [Q.Full] [Q.Faithful] {F' : A ⥤ B'} (hF : F' = F ⋙ Q) {a a' c : A}
    {d : B} (ha : a' = a) {ε : F.obj a ⟶ d} {ε' : F'.obj a' ⟶ Q.obj d}
    (hε : ε' = eqToHom (by rw [hF, ha]; rfl) ≫ Q.map ε)
    (h : Function.Bijective fun φ : c ⟶ a ↦ F.map φ ≫ ε) :
    Function.Bijective fun φ : c ⟶ a' ↦ F'.map φ ≫ ε' := by
  subst hF ha hε
  have hQ : Function.Bijective (Q.map : (F.obj c ⟶ d) → _) := ⟨Q.map_injective, Q.map_surjective⟩
  have := hQ.comp h
  refine Eq.mpr (congrArg Function.Bijective (funext fun φ ↦ ?_)) this
  simp

variable {A B B' : SSet.{u}} [A.Quasicategory] [B.Quasicategory] [B'.Quasicategory] {f : A ⟶ B}
  {f' : A ⟶ B'} {α : A ⟶ A} {β : B ⟶ B'} (hα : α = 𝟙 A) (h : α ≫ f' = f ≫ β)
  {b : B _⦋0⦌} {b' : B' _⦋0⦌}
  (hb : β.app _ b = b')

include hα in
/-- **Categorical equivalences preserve universal arrows.** -/
theorem isTerminalVertex_map_of_isCategoricalEquivalence
    (hβ : IsCategoricalEquivalence (X := ⟨B, inferInstance⟩) (Y := ⟨B', inferInstance⟩)
      (ObjectProperty.homMk β))
    (ht : ∃ z, (leftComma f' b').IsTerminalVertex z) {z : (leftComma f b) _⦋0⦌}
    (hz : (leftComma f b).IsTerminalVertex z) :
    (leftComma f' b').IsTerminalVertex ((map α β h hb).app _ z) := by
  subst hb hα
  have : (mapHomotopyCategory β).IsEquivalence := hβ.isEquivalence_mapHomotopyCategory
  have hπ : (π f' _).app _ ((map (𝟙 A) β h rfl).app _ z) = (π f b).app _ z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (map_π h rfl) (op ⦋0⦌)) z
  have hF : mapHomotopyCategory f' = mapHomotopyCategory f ⋙ mapHomotopyCategory β :=
    (congrArg mapHomotopyCategory ((Category.id_comp _).symm.trans h)).trans
      (mapHomotopyCategory_comp _ _)
  refine isTerminalVertex_of_bijective ht fun c ↦ ?_
  refine bijective_comp (mapHomotopyCategory f) (mapHomotopyCategory β) hF
    (congrArg HomotopyCategory.mk hπ) ?_ (bijective_of_isTerminalVertex hz c)
  have := congr_eqToHom_comp_homMk_comp_eqToHom (leg ((map (𝟙 A) β h rfl).app _ z))
    ((leg z).map β) ((leg_map_edge h rfl z).trans (Edge.map_edge _ _).symm) rfl rfl
    (congrArg HomotopyCategory.mk ((congrArg (f'.app _) hπ).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app ((Category.id_comp _).symm.trans h) (op ⦋0⦌))
        _))) rfl
  rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id, Category.comp_id] at this
  exact this

end SSet.leftComma

end
