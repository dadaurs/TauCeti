/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Reflection
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Functors
import TauCeti.AlgebraicTopology.SimplicialSet.SmallFamily

/-!
# Colimits of diagrams of size less than a cardinal

Let `κ` be a cardinal, typically infinite and regular. A simplicial set `C`, typically a
quasicategory, *has `κ`-small colimits* (`SSet.HasCardinalSmallColimits`) if every diagram
`K ⟶ C` indexed by a simplicial set with fewer than `κ` nondegenerate simplices has a colimit
cocone. A map *preserves `κ`-small colimits* (`SSet.PreservesCardinalSmallColimits`) if it sends the
colimit cocones of such diagrams to colimit cocones.

These notions are complementary to the `κ`-filtered colimits of
`SSet.HasCardinalFilteredColimits`. A simplicial set with `κ`-small colimits is `κ`-filtered
(`SSet.HasCardinalSmallColimits.isCardinalFiltered`), and having `κ`-small colimits is invariant
under categorical equivalences.

## References

* J. Lurie, *Higher Topos Theory*, §§4.4.2 and 5.3.1.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe w u

namespace SSet

/-- A simplicial set `C`, typically a quasicategory, *has `κ`-small colimits* if every diagram
`p : K ⟶ C` indexed by a simplicial set with fewer than `κ` nondegenerate simplices has a colimit
cocone. -/
class HasCardinalSmallColimits (C : SSet.{u}) (κ : Cardinal.{w}) : Prop where
  exists_isColimit (κ) ⦃K : SSet.{u}⦄ (hK : HasCardinalLT K.N κ) (p : K ⟶ C) :
    ∃ c, coslice.IsColimit p c

/-- A map `f : C ⟶ D` *preserves `κ`-small colimits* if, for every diagram `p` in `C` indexed by a
simplicial set with fewer than `κ` nondegenerate simplices, pushing cocones forward along `f`
(`SSet.coslice.map`) sends colimit cocones under `p` to colimit cocones under `p ≫ f`. The diagram
`q = p ≫ f` is allowed up to equality. -/
class PreservesCardinalSmallColimits {C D : SSet.{u}} (f : C ⟶ D) (κ : Cardinal.{w}) : Prop where
  isColimit_map (κ) ⦃K : SSet.{u}⦄ (hK : HasCardinalLT K.N κ) ⦃p : K ⟶ C⦄ ⦃q : K ⟶ D⦄
    (h : 𝟙 K ≫ p ≫ f = q) ⦃c : (coslice p) _⦋0⦌⦄ (hc : coslice.IsColimit p c) :
    coslice.IsColimit q ((coslice.map (𝟙 K) f h).app _ c)

variable {C D E : SSet.{u}} {κ κ' : Cardinal.{w}}

namespace HasCardinalSmallColimits

variable (C) in
/-- Having `κ`-small colimits is antitone in `κ`. -/
lemma of_le [C.HasCardinalSmallColimits κ'] (h : κ ≤ κ') : C.HasCardinalSmallColimits κ where
  exists_isColimit _ hK p := exists_isColimit κ' (hK.of_le h) p

variable (C κ) in
/-- A simplicial set with `κ`-small colimits is `κ`-filtered. -/
theorem isCardinalFiltered [C.HasCardinalSmallColimits κ] : C.IsCardinalFiltered κ where
  exists_join_extension _ hY f := by
    obtain ⟨c, -⟩ := exists_isColimit κ hY f
    exact ⟨_, (coslice.objEquiv c).property⟩

/-- A simplicial set with all small colimits has `κ`-small colimits. -/
instance of_hasColimitsOfSize (C : SSet.{max w u}) [HasColimitsOfSize.{w, u} C]
    (κ : Cardinal.{w}) : C.HasCardinalSmallColimits κ where
  exists_isColimit _ hK p :=
    have := small_of_hasCardinalLT.{w, u} hK
    HasColimitsOfSize.exists_isColimit_of_small.{w, u} p

end HasCardinalSmallColimits

namespace PreservesCardinalSmallColimits

/-- Isomorphisms preserve `κ`-small colimits. -/
instance of_isIso (f : C ⟶ D) [IsIso f] : PreservesCardinalSmallColimits f κ where
  isColimit_map _ _ _ _ h _ hc := (coslice.isColimit_map_iff_of_isIso (𝟙 _) f h _).2 hc

/-- The identity preserves `κ`-small colimits. -/
instance id : PreservesCardinalSmallColimits (𝟙 C) κ :=
  of_isIso _

/-- A composite of maps preserving `κ`-small colimits preserves `κ`-small colimits. -/
instance comp (f : C ⟶ D) (g : D ⟶ E) [PreservesCardinalSmallColimits f κ]
    [PreservesCardinalSmallColimits g κ] : PreservesCardinalSmallColimits (f ≫ g) κ where
  isColimit_map K hK p q h c hc := by
    refine (isColimit_map (f := g) κ hK (by simpa using h) (isColimit_map (f := f) κ hK
      (Category.id_comp _) hc)).of_val_eq ?_
    rw [coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe,
      join.map_id, Category.id_comp, Category.id_comp, Category.id_comp, Category.assoc]

variable (f : C ⟶ D)

/-- Preserving `κ`-small colimits is antitone in `κ`. -/
lemma of_le [PreservesCardinalSmallColimits f κ'] (h : κ ≤ κ') :
    PreservesCardinalSmallColimits f κ where
  isColimit_map _ hK _ _ hq _ hc := isColimit_map κ' (hK.of_le h) hq hc

/-- A map preserving all small colimits preserves `κ`-small colimits. -/
instance of_preservesColimitsOfSize {C D : SSet.{max w u}} (f : C ⟶ D)
    [PreservesColimitsOfSize.{w, u} f] (κ : Cardinal.{w}) :
    PreservesCardinalSmallColimits f κ where
  isColimit_map _ hK _ _ h _ hc :=
    have := small_of_hasCardinalLT.{w, u} hK
    PreservesColimitsOfSize.isColimit_map_of_small.{w, u} f h hc

end PreservesCardinalSmallColimits

namespace QCat

/-- A categorical equivalence creates colimits. -/
theorem IsCategoricalEquivalence.exists_isColimit {U V : QCat.{u}} {F : U ⟶ V}
    (hF : IsCategoricalEquivalence F) {Y : SSet.{u}} (g : Y ⟶ U.obj)
    (h : ∃ c, coslice.IsColimit (g ≫ F.hom) c) :
    ∃ d, coslice.IsColimit g d ∧
      coslice.IsColimit (g ≫ F.hom) ((coslice.map (𝟙 Y) F.hom (Category.id_comp _)).app _ d) := by
  obtain ⟨G, _, ⟨a⟩, ⟨b⟩⟩ := hF.exists_mutual_adjunction
  have := hF.isFullyFaithful
  obtain ⟨d, hd⟩ := b.exists_isColimit_of_isFullyFaithful_right g h
  exact ⟨d, hd, a.leftAdjoint_isColimit_map hd⟩

/-- Having `κ`-small colimits passes to the source of a categorical equivalence. -/
theorem IsCategoricalEquivalence.hasCardinalSmallColimits {U V : QCat.{u}} {F : U ⟶ V}
    (hF : IsCategoricalEquivalence F) [V.obj.HasCardinalSmallColimits κ] :
    U.obj.HasCardinalSmallColimits κ where
  exists_isColimit _ hK g :=
    have ⟨d, hd, _⟩ := hF.exists_isColimit g
      (HasCardinalSmallColimits.exists_isColimit κ hK (g ≫ F.hom))
    ⟨d, hd⟩

end QCat

end SSet
