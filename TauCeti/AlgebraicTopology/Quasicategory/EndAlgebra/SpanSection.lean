/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.SectionTransfer
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.SpanFamily
import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.AlgebraTranspose
import TauCeti.AlgebraicTopology.Quasicategory.SectionTransport

/-!
# Sections of spans of strict families

Let `X` be a strict family of diagrams on finite pointed sets over `T`, with a transformation `f`
from a constant family `V`, and let `X t₀ ← P → X` be a span under `V`. A section `a` of `V` and a
map from its image in `P` to a unit give such a map in the family defined by the span. We compute
its restrictions to the two outer copies of `T`.

## Main results

* `SSet.spanFamily.exists_section`

## References

* J. Lurie, *Higher Algebra*, §4.8.5.
-/

public section

universe u

open CategoryTheory Limits Simplicial TauCeti

open scoped Prod

namespace SSet.spanFamily

open Functor.weightedNerve (π)

open LiftCategory SectionCategory

private lemma exists_arrow_eq {C : Type*} [Category* C] {x y x' : C} (hx : x = x') (φ : x' ⟶ y) :
    ∃ φ₀ : x ⟶ y, Arrow.mk φ₀ = Arrow.mk φ := by
  subst hx
  exact ⟨φ, rfl⟩

private lemma obj_eq_of_arrow {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}
    (h : ∀ {x y : C} (φ : x ⟶ y), Arrow.mk (F.map φ) = Arrow.mk (G.map φ)) (x : C) :
    F.obj x = G.obj x :=
  congrArg (fun f : Arrow D ↦ f.left) (h (𝟙 x))

section Generic

variable {B I J J₀ : Type u} [SmallCategory B] [SmallCategory I] [SmallCategory J]
  [SmallCategory J₀] {V : B ⥤ SSet.{u}} [∀ b, Quasicategory (V.obj b)] {P : I ⥤ SSet.{u}}
  {Z : J ⥤ SSet.{u}} [∀ l, Quasicategory (P.obj l)] [∀ l, Quasicategory (Z.obj l)]
  {Y : J₀ ⥤ SSet.{u}} [∀ l, Quasicategory (Y.obj l)] (K : I ⥤ B) (pr : J ⥤ I) (i : J₀ ⥤ J)
  {v : K ⋙ V ⟶ P} (κ : pr ⋙ P ⟶ Z) (θ : Y ≅ i ⋙ Z)

/-- The images of a section under a transformation from a restriction of the family, and their
restrictions. -/
private lemma exists_section_aux {vF : (i ⋙ pr ⋙ K) ⋙ V ⟶ Y}
    (hf : vF ≫ θ.hom = i.whiskerLeft (pr.whiskerLeft v ≫ κ)) {a : SectionCategory V}
    {d : SectionCategory P} (hd : IsCoCartesianLift (π P) d.val) (ψ : (act K v).obj a ⟶ d) :
    ∃ (z : SectionCategory Z) (_ : IsCoCartesianLift (π _) z.val)
      (φ : (act (pr ⋙ K) (V := V) (pr.whiskerLeft v ≫ κ)).obj a ⟶ z) (x : SectionCategory Y)
      (_ : IsCoCartesianLift (π _) x.val) (φ' : (act (i ⋙ pr ⋙ K) vF).obj a ⟶ x),
      AgreeUpToTarget ((SectionCategory.map θ.hom).map φ') ((restrict i Z).map φ) ∧
      Arrow.mk φ' = Arrow.mk ((SectionCategory.map θ.inv).map ((restrict i Z).map
        ((SectionCategory.map κ).map ((restrict pr P).map ψ)))) := by
  let vZ : (pr ⋙ K) ⋙ V ⟶ Z := pr.whiskerLeft v ≫ κ
  have hf' : i.whiskerLeft vZ ≫ θ.inv = vF := by
    rw [← hf, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h₁ {b c : SectionCategory V} (ζ : b ⟶ c) :
      Arrow.mk ((act (pr ⋙ K) vZ).map ζ) =
        Arrow.mk ((SectionCategory.map κ).map ((restrict pr P).map ((act K v).map ζ))) :=
    ((Functor.arrow_map_eq _ (arrow_restrict_act K pr v ζ)).trans
      (arrow_map_act (pr ⋙ K) (V := V) (pr.whiskerLeft v) κ ζ)).symm
  obtain ⟨φ, hφ⟩ := exists_arrow_eq (obj_eq_of_arrow (F := act (pr ⋙ K) vZ)
    (G := act K v ⋙ restrict pr P ⋙ SectionCategory.map κ) h₁ a)
    ((SectionCategory.map κ).map ((restrict pr P).map ψ))
  have h₂ {b c : SectionCategory V} (ζ : b ⟶ c) :
      Arrow.mk ((act (i ⋙ pr ⋙ K) vF).map ζ) =
        Arrow.mk ((SectionCategory.map θ.inv).map ((restrict i Z).map
          ((act (pr ⋙ K) vZ).map ζ))) := by
    refine Eq.symm ?_
    refine (Functor.arrow_map_eq _ (arrow_restrict_act (pr ⋙ K) i vZ ζ)).trans ?_
    refine (arrow_map_act (i ⋙ pr ⋙ K) (V := V) (i.whiskerLeft vZ) θ.inv ζ).trans ?_
    rw [hf']
  obtain ⟨φ', hφ'⟩ := exists_arrow_eq (obj_eq_of_arrow (F := act (i ⋙ pr ⋙ K) vF)
    (G := act (pr ⋙ K) vZ ⋙ restrict i Z ⋙ SectionCategory.map θ.inv) h₂ a)
    ((SectionCategory.map θ.inv).map ((restrict i Z).map φ))
  have hz := (hd.restrict pr).sectionMap κ
  refine ⟨_, hz, φ, _, (hz.restrict i).sectionMap θ.inv, φ', ?_,
    hφ'.trans (Functor.arrow_map_eq _ (Functor.arrow_map_eq _ hφ))⟩
  refine .of_arrow_eq ((Functor.arrow_map_eq _ hφ').trans ?_)
  refine (arrow_map_map θ.inv θ.hom _).trans ?_
  rw [Iso.inv_hom_id]
  exact arrow_map_id _

omit [∀ l, Quasicategory (Y.obj l)] in
/-- The restriction to a part on which the restricted family is the original one. -/
private lemma arrow_restrict_leg (j : I ⥤ J₀) (hj : (j ⋙ i) ⋙ pr = 𝟭 _) (ν : P ⟶ j ⋙ Y)
    (hν : ∀ l, κ.app (i.obj (j.obj l)) ≫ θ.inv.app (j.obj l) =
      eqToHom (congrArg P.obj (CategoryTheory.Functor.congr_obj hj l)) ≫ ν.app l)
    {b c : SectionCategory P} (ζ : b ⟶ c) :
    Arrow.mk ((restrict j Y).map ((SectionCategory.map θ.inv).map ((restrict i Z).map
      ((SectionCategory.map κ).map ((restrict pr P).map ζ))))) =
        Arrow.mk ((SectionCategory.map ν).map ζ) := by
  have h₁ := arrow_restrict_map (j ⋙ i) κ ((restrict pr P).map ζ)
  have h₂ := arrow_restrict_restrict pr (j ⋙ i) ζ
  refine (arrow_restrict_map j θ.inv _).trans ?_
  refine (Functor.arrow_map_eq _ ((arrow_restrict_restrict i j _).trans
    (h₁.trans (Functor.arrow_map_eq _ h₂)))).trans ?_
  refine (arrow_map_map ((j ⋙ i).whiskerLeft κ) (j.whiskerLeft θ.inv)
    ((restrict ((j ⋙ i) ⋙ pr) P).map ζ)).trans ?_
  exact (arrow_map_restrict_congr hj _ ν hν ζ).trans
    (Functor.arrow_map_eq _ (arrow_restrict_id ζ))

end Generic

variable {T : Type u} [SmallCategory T] {X P : FinPointed.{u} × T ⥤ SSet.{u}} {t₀ : T}
  [∀ l, Quasicategory (X.obj l)] [∀ l, Quasicategory (P.obj l)]
  {V : FinPointed.{u} ⥤ SSet.{u}} [∀ n, Quasicategory (V.obj n)]
  (p : P ⟶ CategoryTheory.Prod.fst _ _ ⋙ monoidFamily.member X t₀) (g : P ⟶ X)

/-- **Sections of the family of a span.** A family of maps from the images of `a` in the apex to
units gives such a family for the span. Its restriction to the outer copies of `T` is given by the
images of the original family under `p` and `g`. -/
theorem exists_section {f : CategoryTheory.Prod.fst _ _ ⋙ V ⟶ X}
    {v : CategoryTheory.Prod.fst _ _ ⋙ V ⟶ P} {m : V ⟶ monoidFamily.member X t₀}
    (hm : ∀ n, m.app n = f.app (n, t₀)) (hp : v ≫ p = (CategoryTheory.Prod.fst _ T).whiskerLeft m)
    (hg : v ≫ g = f) {a : SectionCategory V} {d : SectionCategory P}
    (hd : IsCoCartesianLift (π P) d.val)
    (ψ : (act.{u} (CategoryTheory.Prod.fst _ _) v).obj a ⟶ d) :
    ∃ (z : SectionCategory (spanFamily p g)) (_ : IsCoCartesianLift (π _) z.val)
      (φ : (act.{u} (CategoryTheory.Prod.fst _ _)
        (((𝟭 FinPointed.{u}).prod (CategoryTheory.Prod.fst T SpanCategory.{u})).whiskerLeft v ≫
          fromApex p g)).obj a ⟶ z)
      (x : SectionCategory ((𝟭 FinPointed.{u}).prod (fold t₀) ⋙ X))
      (_ : IsCoCartesianLift (π _) x.val)
      (φ' : (act.{u} (CategoryTheory.Prod.fst _ _)
        (((𝟭 FinPointed.{u}).prod (fold t₀)).whiskerLeft f)).obj a ⟶ x),
      AgreeUpToTarget ((SectionCategory.map (legsIso p g).hom).map φ')
        ((restrict ((𝟭 FinPointed.{u}).prod (legs T)) (spanFamily p g)).map φ) ∧
      Arrow.mk ((restrict ((𝟭 FinPointed.{u}).prod (Sum.inl_ T T)) _).map φ') =
        Arrow.mk ((SectionCategory.map p).map ψ) ∧
      Arrow.mk ((restrict ((𝟭 FinPointed.{u}).prod (Sum.inr_ T T)) _).map φ') =
        Arrow.mk ((SectionCategory.map g).map ψ) := by
  have hf : ((𝟭 FinPointed.{u}).prod (fold t₀)).whiskerLeft f ≫ (legsIso p g).hom =
      ((𝟭 FinPointed.{u}).prod (legs T)).whiskerLeft
        (((𝟭 FinPointed.{u}).prod (CategoryTheory.Prod.fst T SpanCategory.{u})).whiskerLeft v ≫
          fromApex p g) := by
    refine whiskerLeft_legs p g (hp.trans ?_) hg
    ext1
    ext1 l
    exact hm l.1
  have hZ := quasicategory p g inferInstance inferInstance
  obtain ⟨z, hz, φ, x, hx, φ', h, h'⟩ := exists_section_aux (CategoryTheory.Prod.fst _ T)
    ((𝟭 FinPointed.{u}).prod (CategoryTheory.Prod.fst T SpanCategory.{u}))
    ((𝟭 FinPointed.{u}).prod (legs T)) (fromApex p g) (legsIso p g) hf hd ψ
  refine ⟨z, hz, φ, x, hx, φ', h, (Functor.arrow_map_eq _ h').trans ?_,
    (Functor.arrow_map_eq _ h').trans ?_⟩
  · exact arrow_restrict_leg _ _ (fromApex p g) (legsIso p g)
      ((𝟭 FinPointed.{u}).prod (Sum.inl_ T T)) rfl p (fun l ↦ (Category.comp_id _).trans
        (Category.id_comp _).symm) ψ
  · exact arrow_restrict_leg _ _ (fromApex p g) (legsIso p g)
      ((𝟭 FinPointed.{u}).prod (Sum.inr_ T T)) rfl g (fun l ↦ (Category.comp_id _).trans
        (Category.id_comp _).symm) ψ

end SSet.spanFamily

end
