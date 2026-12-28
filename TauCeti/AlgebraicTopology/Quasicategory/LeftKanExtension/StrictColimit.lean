/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.Nerve
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
public import TauCeti.CategoryTheory.WithTerminal.Cocone
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Factorizations

/-!
# Left Kan extensions preserve strict pushouts and coproducts

Let `Φ : nerve C ⟶ D` be a left Kan extension of its restriction to the full subcategory of `C` on
a class `P` of objects. We show that `Φ` sends a commutative square in `C` to a pushout square, if
morphisms from every object of `P` see it as a pushout of sets, along an injection. Similarly, `Φ`
sends a cocone on a discrete category to a coproduct, if every morphism from an object of `P` to the
vertex factors uniquely through the cocone.

## Main definitions

* `CategoryTheory.nerve.cocone H`: the cocone in the nerve of `C` given by a functor `H` on a
  category with an added terminal object.

## Main results

* `SSet.isColimitCocone_cocone_comp_of_isWeaklyContractible`: the general criterion.
* `SSet.isColimitCocone_cocone_comp_of_isPushout`: pushouts.
* `SSet.isColimitCocone_cocone_comp_of_existsUnique`: coproducts.
* `SSet.isColimitCocone_cocone_comp_of_isFiltered`: filtered colimits.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe v u

namespace CategoryTheory.nerve

open SSet

variable {C W : Type (max u v)} [Category.{v} C] [Category.{v} W]

/-- The cocone in the nerve of `C` given by a functor on a category with an added terminal
object. -/
noncomputable def cocone (H : WithTerminal W ⥤ C) : join (nerve W) Δ[0] ⟶ nerve C :=
  joinWithTerminal W ≫ nerveMap H

lemma cocone_eq (H : WithTerminal W ⥤ C) : cocone H = joinWithTerminal W ≫ nerveMap H := (rfl)

lemma objEquiv_overCocone_restrictOver (H : WithTerminal W ⥤ C) :
    (coslice.objEquiv (overCocone (restrictOver H))).val = cocone H := by
  rw [objEquiv_overCocone_coe, extendOver_restrictOver, cocone_eq]

end CategoryTheory.nerve

namespace SSet

open CategoryTheory.nerve

/-- The first inclusion of a pushout of sets is injective on the complement of the image of the
common part. -/
private lemma eq_of_isPushout_of_notMem_range {X₁ X₂ X₃ X₄ : Type u} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃}
    {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄} (h : IsPushout t l r b) {x y : X₂} (hx : x ∉ Set.range t)
    (hxy : r x = r y) : x = y := by
  classical
  let k : X₂ ⟶ Option X₂ := ↾fun z ↦ if z ∈ Set.range t then none else some z
  have hk : t ≫ k = l ≫ ↾fun _ ↦ none :=
    ConcreteCategory.hom_ext _ _ fun z ↦ ite_eq_left (Set.mem_range_self z)
  have hr (z) : h.desc k _ hk (r z) = k z := ConcreteCategory.congr_hom (h.inl_desc _ _ hk) z
  have hkxy : k x = k y := (hr x).symm.trans ((congrArg _ hxy).trans (hr y))
  have hx' : k x = some x := ite_eq_right hx
  by_cases hy : y ∈ Set.range t
  · have hy' : k y = none := ite_eq_left hy
    simp [hx', hy'] at hkxy
  · have hy' : k y = some y := ite_eq_right hy
    exact Option.some_injective _ (hx'.symm.trans (hkxy.trans hy'))

variable {C W : Type (max u v)} [Category.{v} C] [Category.{v} W] {D : SSet.{max u v}}
  [Quasicategory D] {P : C → Prop} {Φ : nerve C ⟶ D}
  (hΦ : ∀ b, coslice.IsColimit _ (leftComma.pointwiseCocone
    ((nerve C).fullEnhancedSubcategory fun c ↦ P (nerveEquiv c)).ι b Φ))
  (H : WithTerminal W ⥤ C) (hp : ∃ c, coslice.IsColimit (nerveMap (WithTerminal.incl ⋙ H) ≫ Φ) c)

include hΦ hp

/-- A left Kan extension from a full subcategory of the nerve of a category sends a strict cocone
to a colimit cocone, if the factorizations through the cocone of every morphism from an object of
the subcategory form a weakly contractible category. -/
theorem isColimitCocone_cocone_comp_of_isWeaklyContractible
    (hH : ∀ {a : C} (y : a ⟶ H.obj .star), P a →
      IsWeaklyContractible (nerve (StructuredArrow (Over.mk y) (restrictOver H)))) :
    IsColimitCocone (nerve.cocone H ≫ Φ) := by
  have h := isColimit_map_overCocone P hΦ (restrictOver H) (fun y hy ↦ hH y.hom hy) hp
  refine (isColimitCocone_iff_of_eq (f := nerveMap (restrictOver H ⋙ Over.forget _) ≫ Φ) ?_).2
    (h.of_val_eq ?_)
  · rw [nerve.cocone_eq, Category.assoc, inl_joinWithTerminal_assoc]
    rfl
  · rw [coslice.objEquiv_map_app_coe, join.map_id, Category.id_comp,
      objEquiv_overCocone_restrictOver, Equiv.apply_symm_apply]

/-- **Left Kan extensions preserve strict pushouts.** Let `H` be a commutative square in `C`, with
initial vertex `n`, legs `i : n ⟶ b` and `j : n ⟶ d` and vertex `H.obj .star`. If morphisms from
every object of `P` send it to a pushout square of sets along an injection, then left Kan extensions
from the full subcategory on `P` send it to a pushout square. -/
theorem isColimitCocone_cocone_comp_of_isPushout [∀ a b : W, Subsingleton (a ⟶ b)] {n b d : W}
    (i : n ⟶ b) (j : n ⟶ d) (hW : ∀ w, w = n ∨ w = b ∨ w = d)
    (hbn : IsEmpty (b ⟶ n)) (hdn : IsEmpty (d ⟶ n)) (hbd : IsEmpty (b ⟶ d)) (hdb : IsEmpty (d ⟶ b))
    (hi : ∀ a, P a → Function.Injective
      ((coyoneda.obj (op a)).map (H.map (WithTerminal.incl.map i))))
    (hH : ∀ a, P a → IsPushout ((coyoneda.obj (op a)).map (H.map (WithTerminal.incl.map i)))
      ((coyoneda.obj (op a)).map (H.map (WithTerminal.incl.map j)))
      ((coyoneda.obj (op a)).map (H.map (WithTerminal.homFrom b)))
      ((coyoneda.obj (op a)).map (H.map (WithTerminal.homFrom d)))) :
    IsColimitCocone (nerve.cocone H ≫ Φ) := by
  refine isColimitCocone_cocone_comp_of_isWeaklyContractible hΦ H hp fun {a} y ha ↦ ?_
  have hj := Types.pushoutCocone_inr_injective_of_isColimit (hH a ha).isColimit (hi a ha)
  have hij := Types.pushoutCocone_inl_eq_inr_iff_of_isColimit (hH a ha).isColimit (hi a ha)
  refine StructuredArrow.isWeaklyContractible_nerve_of_span _ _ i j hW hbn hdn hbd hdb
    (fun f g hfg ↦ Over.OverMorphism.ext (hi a ha (congrArg CommaMorphism.left hfg))) ?_
  by_cases hd : ∃ z : a ⟶ H.obj (.of d), z ≫ H.map (WithTerminal.homFrom d) = y
  · obtain ⟨z, hz⟩ := hd
    refine .inl ⟨⟨⟨⟨Over.homMk z hz⟩, fun g ↦ Over.OverMorphism.ext
      (hj ((Over.w g).trans hz.symm))⟩⟩, fun g ↦ ?_⟩
    obtain ⟨s, hs, -⟩ := (hij g.left z).1 ((Over.w g).trans hz.symm)
    refine ⟨Over.homMk s ?_, Over.OverMorphism.ext hs⟩
    refine Eq.trans ?_ (Over.w g)
    exact (congrArg (s ≫ ·) ((H.congr_map (WithTerminal.starTerminal.hom_ext _ _)).trans
      (H.map_comp (WithTerminal.incl.map i) (WithTerminal.homFrom b)))).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hs))
  · refine .inr ⟨⟨fun g ↦ hd ⟨g.left, Over.w g⟩⟩, ?_⟩
    obtain ⟨z, hz⟩ | ⟨z, hz⟩ := Types.eq_or_eq_of_isPushout (hH a ha) y
    · refine ⟨⟨⟨Over.homMk z hz⟩, fun g ↦ Over.OverMorphism.ext ?_⟩⟩
      refine (eq_of_isPushout_of_notMem_range (hH a ha) (fun ⟨s, hs⟩ ↦ hd ?_)
        (hz.trans (Over.w g).symm)).symm
      exact ⟨_, ((hij z _).2 ⟨s, hs, rfl⟩).symm.trans hz⟩
    · exact (hd ⟨z, hz⟩).elim

/-- **Left Kan extensions preserve strict coproducts.** Let `H` be a cocone in `C` on a discrete
category such that every morphism from an object of `P` to its vertex factors uniquely through the
cocone. Then left Kan extensions from the full subcategory on `P` send it to a coproduct. -/
theorem isColimitCocone_cocone_comp_of_existsUnique [IsDiscrete W]
    (hH : ∀ {a : C} (y : a ⟶ H.obj .star), P a →
      ∃! z : Σ w : W, (a ⟶ H.obj (.of w)), z.2 ≫ H.map (WithTerminal.homFrom z.1) = y) :
    IsColimitCocone (nerve.cocone H ≫ Φ) := by
  refine isColimitCocone_cocone_comp_of_isWeaklyContractible hΦ H hp fun {a} y ha ↦ ?_
  obtain ⟨⟨w, z⟩, hz, hu⟩ := hH y ha
  refine StructuredArrow.isWeaklyContractible_nerve_of_unique
    (StructuredArrow.mk (Y := w) (Over.homMk z hz)) ?_
    ⟨fun f g ↦ StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩
  rintro ⟨⟨⟨⟩⟩, w', g⟩
  obtain h := hu ⟨w', g.left⟩ (Over.w g)
  obtain rfl : w' = w := congrArg Sigma.fst h
  exact congrArg (StructuredArrow.mk (Y := w'))
    (Over.OverMorphism.ext (eq_of_heq (Sigma.mk.inj h).2))

/-- **Left Kan extensions preserve filtered colimits.** Let `H` be a cocone in `C` on a filtered
thin category which morphisms from every object of `P` see as a colimit of sets. Then left Kan
extensions from the full subcategory on `P` send it to a colimit cocone. -/
theorem isColimitCocone_cocone_comp_of_isFiltered [IsFiltered W] [∀ a b : W, Subsingleton (a ⟶ b)]
    (hH : ∀ a, P a →
      Nonempty (IsColimit ((coyoneda.obj (op a)).mapCocone (WithTerminal.toCocone H)))) :
    IsColimitCocone (nerve.cocone H ≫ Φ) := by
  refine isColimitCocone_cocone_comp_of_isWeaklyContractible hΦ H hp fun {a} y ha ↦ ?_
  obtain ⟨hc⟩ := hH a ha
  have (A B : StructuredArrow (Over.mk y) (restrictOver H)) : Subsingleton (A ⟶ B) :=
    ⟨fun _ _ ↦ StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩
  have : IsFiltered (StructuredArrow (Over.mk y) (restrictOver H)) :=
    { nonempty := by
        obtain ⟨j, z, hz⟩ := Types.jointly_surjective_of_isColimit hc y
        exact ⟨StructuredArrow.mk (Y := j) (Over.homMk z hz)⟩
      cocone_objs A B := by
        obtain ⟨k, f, g, h⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hc
          (xi := A.hom.left) (xj := B.hom.left)).1 ((Over.w A.hom).trans (Over.w B.hom).symm)
        exact ⟨.mk (A.hom ≫ (restrictOver H).map f), StructuredArrow.homMk f rfl,
          StructuredArrow.homMk g (Over.OverMorphism.ext h.symm), trivial⟩
      cocone_maps A B f g := ⟨B, 𝟙 _, Subsingleton.elim _ _⟩ }
  exact isWeaklyContractible_nerve_of_isFiltered _

end SSet
