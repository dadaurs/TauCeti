/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.FilteredPresentation
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Retract

/-!
# Compact objects from adjunctions on homotopy categories

Let `D` be a `κ`-accessible quasicategory with `κ`-small colimits, `A` a functor from the homotopy
category of `D` to a category, and `P` a left adjoint of `A`. If every map `c ⟶ A d` to the value at
a `κ`-filtered colimit `d` factors through the value at some stage, then the object `P c` is
`κ`-compact. Indeed `P c` is a `κ`-filtered colimit of `κ`-compact objects, and the factorization of
the unit `c ⟶ A (P c)` exhibits `P c` as a retract of one of them. Note that only the surjectivity
of `colim Hom(c, A d_j) ⟶ Hom(c, A d)` is needed, and no statement about mapping spaces.

## Main results

* `SSet.isCardinalCompact_of_adjunction`: the criterion.
-/

public section

universe w u

open CategoryTheory Opposite Simplicial

namespace SSet

open HomotopyCategory

/-- **Compactness of values of a left adjoint.** Let `P ⊣ A`, where `A` is defined on the homotopy
category of a `κ`-accessible quasicategory `D` with `κ`-small colimits. If the maps
from `c` to the values of `A` at
`κ`-filtered colimits factor through a stage, then `P c` is `κ`-compact. -/
theorem isCardinalCompact_of_adjunction {D : SSet.{max w u}} [D.Quasicategory] {κ : Cardinal.{w}}
    [IsCardinalAccessible D κ] [HasCardinalSmallColimits D κ] {B : Type*} [Category* B]
    {P : B ⥤ D.HomotopyCategory} {A : D.HomotopyCategory ⥤ B} (adj : P ⊣ A) {c : B}
    (h : ∀ ⦃J : SSet.{max w u}⦄ [J.Quasicategory] [Small.{w} (Σ n : ℕ, J _⦋n⦌)]
      [J.IsCardinalFiltered κ] ⦃p : J ⟶ D⦄ ⦃d : (coslice p) _⦋0⦌⦄, coslice.IsColimit p d →
        ∀ f : c ⟶ A.obj (HomotopyCategory.mk ((coslice.π p).app _ d)),
          ∃ (j : J _⦋0⦌) (g : c ⟶ A.obj (HomotopyCategory.mk (p.app _ j))),
            g ≫ A.map (homMk (coslice.leg d j)) = f)
    {y : D _⦋0⦌} (e : P.obj c ≅ HomotopyCategory.mk y) : IsCardinalCompact y κ := by
  obtain ⟨J, _, _, _, p, d, hp, hd, rfl⟩ :=
    IsCardinalAccessible.exists_isColimit_quasicategory.{w, u} κ y
  obtain ⟨j, g, hg⟩ := h hd (adj.homEquiv _ _ e.hom)
  have := hp j
  refine .of_retract (y := p.app _ j) ⟨e.inv ≫ (adj.homEquiv _ _).symm g,
    homMk (coslice.leg d j), ?_⟩
  rw [Category.assoc, ← Adjunction.homEquiv_naturality_right_symm, hg, Equiv.symm_apply_apply,
    e.inv_hom_id]

end SSet
