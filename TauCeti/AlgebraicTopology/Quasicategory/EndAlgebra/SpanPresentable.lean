/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Classification.ClassifyingMap
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.Cone
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.SpanFamily
import TauCeti.AlgebraicTopology.Quasicategory.Classification.Cover

/-!
# Spans of presentable families

Let `X` be a strict family of `κ`-presentable symmetric monoidal quasicategories, and consider a
span `X t₀ ← P → X` whose first leg is an equivalence and whose second leg preserves small colimits
and `κ`-compact objects. Then the family defined by the span has the properties of the family `X`,
and can be classified.

## Main results

* `SSet.PresentableFamily.constant`: the constant family with value a member.
* `SSet.spanFamily.isSegalDiagram_member`, `SSet.spanFamily.isMultilinearFamily`,
  `SSet.spanFamily.presentable`, `SSet.spanFamily.preservesCompactTuples`

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w

open CategoryTheory Limits Opposite Simplicial TauCeti SimplicialCategory SimplicialNerve
  SSet.InfinityOperad

open scoped Prod

namespace SSet

open QCat MultilinearOperators

variable {κ : Cardinal.{w}}

/-- A member of a restriction of a family is a member of the family. -/
lemma member_coneFamily {J J' : Type (w + 1)} [SmallCategory J] [SmallCategory J']
    (Y : FinPointed.{w + 1} × J ⥤ SSet.{w + 1}) (j : J' ⥤ J) (t : J') :
    monoidFamily.member (coneFamily Y j) t = monoidFamily.member Y (j.obj t) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ β ↦
    ((congrArg (fun f ↦ Y.map (β ×ₘ f)) (j.map_id t))).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {K E : SSet.{w + 1}} (S : PresentableFamily κ K) (j : SimplexIndex E ⥤ SimplexIndex K)
  (t₀ : SimplexIndex E)

/-- The constant family with value a member of a restriction of `S`. -/
@[expose, simps functor]
def PresentableFamily.constant : PresentableFamily κ E where
  functor := CategoryTheory.Prod.fst _ _ ⋙ monoidFamily.member (coneFamily S.functor j) t₀
  quasicategory _ := S.quasicategory _
  isSegalDiagram _ := isSegalDiagram_coneFamily S.isSegalDiagram j t₀
  presentable _ := S.presentable (j.obj t₀)
  isMultilinearFamily := ⟨fun _ ↦ (congrArg (IsMultilinearMonoid _)
      (member_coneFamily S.functor j t₀)).mpr
        (S.isMultilinearFamily.isMultilinearMonoid (j.obj t₀)),
    fun _ ↦ S.isMultilinearFamily.preservesColimitsOfShapes (j.map (𝟙 t₀))⟩
  isCategoricalEquivalence_transition _ _ := (congrArg IsCategoricalEquivalence
    (ObjectProperty.hom_ext _ ((coneFamily S.functor j).map_id (.mk 1, t₀)))).mpr (.id _)

variable {S}

/-- The constant family preserves compact objects. -/
lemma PresentableFamily.preservesCompactObjects_constant (hS : S.PreservesCompactObjects) :
    (S.constant j t₀).PreservesCompactObjects := by
  intro l l' β x hx i
  have h (n : FinPointed.{w + 1}) (i) : (coneFamily S.functor j).map (FinPointed.ρ i ×ₘ 𝟙 t₀) =
      S.functor.map ((FinPointed.ρ i : n ⟶ _) ×ₘ 𝟙 (j.obj t₀)) :=
    congrArg (fun f ↦ S.functor.map (FinPointed.ρ i ×ₘ f)) (j.map_id t₀)
  have h₁ := hS (β.1 ×ₘ j.map (𝟙 t₀)) x (fun i ↦ (congrArg (fun f ↦
    IsCardinalCompact (f.app (op ⦋0⦌) x) κ) (h _ i)).mp (hx i)) i
  exact (congrArg (fun f ↦ IsCardinalCompact ((S.functor.map (β.1 ×ₘ j.map (𝟙 t₀)) ≫ f).app
    (op ⦋0⦌) x) κ) (h _ i)).mpr h₁

namespace spanFamily

variable {j t₀} {P : FinPointed.{w + 1} × SimplexIndex E ⥤ SSet.{w + 1}}
  {p : P ⟶ CategoryTheory.Prod.fst _ _ ⋙ monoidFamily.member (coneFamily S.functor j) t₀}
  (g : P ⟶ coneFamily S.functor j)

/-- The apex of the span, as a presentable family. -/
private abbrev apex (hp : IsLevelwiseEquivalence p) : PresentableFamily κ E :=
  (S.constant j t₀).ofIsLevelwiseEquivalence (θ := p) hp

/-- The members of the family of a span are symmetric monoidal. -/
theorem isSegalDiagram_member (hp : IsLevelwiseEquivalence p)
    [hZ : ∀ l, Quasicategory ((spanFamily p g).obj l)] (l) :
    IsSegalDiagram (monoidFamily.member (spanFamily p g) l) := by
  have hq (a l) : Quasicategory (((SpanCategory.diagram p g).obj a).obj l) := hZ (l.1, l.2, a)
  exact totalFamily.isSegalDiagram_member (fun a ↦ match a with
    | ⟨none⟩ => (apex hp).isSegalDiagram
    | ⟨some .left⟩ => (S.constant j t₀).isSegalDiagram
    | ⟨some .right⟩ => isSegalDiagram_coneFamily S.isSegalDiagram j) l

/-- The members of the family of a span are `κ`-presentable. -/
theorem presentable (hp : IsLevelwiseEquivalence p) (l) :
    PresentableTensor.objects.{w, w + 1} κ ((spanFamily p g).obj (.mk 1, l)) :=
  match l with
  | (t, ⟨none⟩) => (apex hp).presentable t
  | (_, ⟨some .left⟩) => S.presentable (j.obj t₀)
  | (t, ⟨some .right⟩) => S.presentable (j.obj t)

/-- The tensor products and the transition functors of a restricted family preserve small
colimits. -/
lemma isMultilinearFamily_coneFamily :
    IsMultilinearFamily smallShape.{w, w + 1} (coneFamily S.functor j) :=
  ⟨fun t ↦ (congrArg (IsMultilinearMonoid _) (member_coneFamily S.functor j t)).mpr
      (S.isMultilinearFamily.isMultilinearMonoid (j.obj t)),
    fun f ↦ S.isMultilinearFamily.preservesColimitsOfShapes (j.map f)⟩

/-- The tensor products and the transition functors of the family of a span preserve small
colimits. -/
theorem isMultilinearFamily (hp : IsLevelwiseEquivalence p)
    (hg : ∀ t, PreservesColimitsOfShapes smallShape.{w, w + 1} (g.app (.mk 1, t))) :
    IsMultilinearFamily smallShape.{w, w + 1} (spanFamily p g) := by
  refine totalFamily.isMultilinearFamily (fun a ↦ match a with
    | ⟨none⟩ => (apex hp).isMultilinearFamily
    | ⟨some .left⟩ => (S.constant j t₀).isMultilinearFamily
    | ⟨some .right⟩ => isMultilinearFamily_coneFamily) fun e t ↦ ?_
  exact SpanCategory.diagram_map_induction (C := FinPointed.{w + 1} × SimplexIndex E ⥤ SSet.{w + 1})
    (motive := fun {W W'} f ↦ PreservesColimitsOfShapes smallShape.{w, w + 1}
      (X := W.obj (.mk 1, t)) (Y := W'.obj (.mk 1, t)) (NatTrans.app f (.mk 1, t)))
    (fun _ _ _ h ↦ h)
      ((hp.2.2 (.mk 1, t)).preservesColimitsOfShapes _) (hg t) e

private lemma preservesCompactTuples_coneFamily (hS : S.PreservesCompactObjects) :
    MultilinearDiagram.PreservesCompactTuples.{w, w + 1} κ
      (monoidFamily (coneFamily S.functor j)) := by
  intro l l' β x hx i
  have h (n : FinPointed.{w + 1}) (t) (i) :
      (coneFamily S.functor j).map (FinPointed.ρ i ×ₘ 𝟙 t) =
        S.functor.map ((FinPointed.ρ i : n ⟶ _) ×ₘ 𝟙 (j.obj t)) :=
    congrArg (fun f ↦ S.functor.map (FinPointed.ρ i ×ₘ f)) (j.map_id t)
  have h₁ := hS (β.1 ×ₘ j.map β.2) x (fun i ↦ (congrArg (fun f ↦
    IsCardinalCompact (f.app (op ⦋0⦌) x) κ) (h _ _ i)).mp (hx i)) i
  exact (congrArg (fun f ↦ IsCardinalCompact ((S.functor.map (β.1 ×ₘ j.map β.2) ≫ f).app
    (op ⦋0⦌) x) κ) (h _ _ i)).mpr h₁

/-- The tensor products and the transition functors of the family of a span preserve
`κ`-compact objects. -/
theorem preservesCompactTuples (hS : S.PreservesCompactObjects) (hp : IsLevelwiseEquivalence p)
    (hg : ∀ t (x : (P.obj (.mk 1, t)) _⦋0⦌), IsCardinalCompact x κ →
      IsCardinalCompact ((g.app (.mk 1, t)).app _ x) κ) :
    MultilinearDiagram.PreservesCompactTuples.{w, w + 1} κ (monoidFamily (spanFamily p g)) := by
  refine totalFamily.preservesCompactTuples (fun a ↦ match a with
    | ⟨none⟩ => PresentableFamily.preservesCompactObjects_ofIsLevelwiseEquivalence _ hp
      (PresentableFamily.preservesCompactObjects_constant j t₀ hS)
    | ⟨some .left⟩ =>
      PresentableFamily.preservesCompactObjects_constant j t₀ hS
    | ⟨some .right⟩ => preservesCompactTuples_coneFamily hS) fun e t ↦ ?_
  exact SpanCategory.diagram_map_induction (C := FinPointed.{w + 1} × SimplexIndex E ⥤ SSet.{w + 1})
    (motive := fun {W W'} f ↦ ∀ x : (W.obj (.mk 1, t)) _⦋0⦌, IsCardinalCompact x κ →
      IsCardinalCompact (C := W'.obj (.mk 1, t)) ((f.app (.mk 1, t)).app _ x) κ) (fun _ _ h ↦ h)
      (fun x hx ↦ ((hp.2.2 (.mk 1, t)).isCardinalCompact_iff x κ).2 hx) (hg t) e

end spanFamily

end SSet

end
