/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.Subcategory
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.HomotopyClass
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

variable {X Y : QCat.{u}} (hx : P X) (hy : P Y)

/-- **Categorical equivalences are equivalences in subquasicategories of `Cat∞`.** -/
theorem isEquivalence_edgeEquiv_symm {F : X ⟶ Y}
    (hF : IsCategoricalEquivalence F) (hW : W F)
    (hW' : ∀ G : Y ⟶ X, IsCategoricalEquivalence G → W G) :
    ((edgeEquiv P W hx hy).symm ⟨F, hW⟩).IsEquivalence := by
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence F).1 hF
  have hG : W e.inv := hW' _ ((isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩)
  obtain ⟨a⟩ := nonempty_edge P W hx hx (W.id_mem X) (W.comp_mem _ _ hW hG) e.unit
  obtain ⟨b⟩ := nonempty_edge P W hy hy (W.id_mem Y) (W.comp_mem _ _ hG hW) e.counit.symm
  have h : (edgeEquiv P W hx hy).symm ⟨e.hom, hW⟩ = edgeMk (homMk P W hx hy e.hom hW) :=
    (Equiv.symm_apply_eq _).2 (edgeEquiv_edgeMk P W hx hy (homMk P W hx hy e.hom hW)).symm
  rw [h]
  exact isEquivalence_edgeMk (f := homMk P W hx hy e.hom hW) (g := homMk P W hy hx e.inv hG) a b

end SSet.CatInftyΔ
