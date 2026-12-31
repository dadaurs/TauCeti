/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
public import Mathlib.CategoryTheory.Sums.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Classification.TotalFamily

/-!
# Spans of strict families as one family

Let `X` be a strict family of diagrams on finite pointed sets which is indexed by a category `T`,
and let `t₀` be an object of `T`. We consider a family `P` with transformations `p` from `P` to the
constant family with value the member `X t₀`, and `g` from `P` to `X`. They form a strict family
`spanFamily p g` over `T × (· ← · → ·)`. Its restriction to the two outer copies of `T` is the
restriction of `X` along the functor which is constant at `t₀` on the first copy and the identity on
the second one.

## Main definitions

* `SSet.SpanCategory`: the category `· ← · → ·` in an arbitrary universe.
* `SSet.spanFamily p g`, `SSet.spanFamily.legs`, `SSet.spanFamily.fold`
* `SSet.spanFamily.legsIso`: the restriction to the two outer copies.
* `SSet.spanFamily.fromApex`: the maps from the apex to the members of the span.

## References

* J. Lurie, *Higher Algebra*, §4.8.5.
-/

@[expose] public section

universe u

open CategoryTheory Limits Simplicial TauCeti

open scoped Prod

namespace SSet

attribute [local instance] uliftCategory

/-- The category `· ← · → ·`, in the universe `u`. -/
def SpanCategory : Type u := ULiftHom.{u} (ULift.{u} WalkingSpan)

namespace SpanCategory

instance : SmallCategory SpanCategory.{u} :=
  inferInstanceAs (SmallCategory (ULiftHom.{u} (ULift.{u} WalkingSpan)))

/-- An object of the shape of spans. -/
abbrev mk (a : WalkingSpan) : SpanCategory.{u} := ULiftHom.up.obj (.up a)

/-- A morphism of the shape of spans. -/
abbrev homMk {a b : WalkingSpan} (f : a ⟶ b) : mk.{u} a ⟶ mk b :=
  ULiftHom.up.map (C := ULift.{u} WalkingSpan) (X := .up a) (Y := .up b) f

variable {C : Type*} [Category* C] {P Q X : C}

/-- The span given by two morphisms. -/
abbrev diagram (p : P ⟶ Q) (g : P ⟶ X) : SpanCategory.{u} ⥤ C :=
  (ULiftHom.down : ULiftHom.{u} (ULift.{u} WalkingSpan) ⥤ _) ⋙ ULift.downFunctor ⋙ span p g

/-- The morphisms from the apex. -/
def fromZero (a : WalkingSpan) : (WalkingSpan.zero ⟶ a) :=
  match a with
  | none => 𝟙 _
  | some j => WidePushoutShape.Hom.init j

/-- The morphisms from the apex, as a transformation. -/
@[simps]
def cone (p : P ⟶ Q) (g : P ⟶ X) :
    (Functor.const SpanCategory.{u}).obj P ⟶ diagram p g where
  app a := (span p g).map (fromZero (ULiftHom.objDown a).down)
  naturality _ _ _ := (Category.id_comp _).trans ((congrArg (span p g).map
    (Subsingleton.elim _ _)).trans ((span p g).map_comp _ _))

/-- The morphisms of a span are the identities and the two legs. -/
lemma diagram_map_induction {motive : ∀ {x y : C}, (x ⟶ y) → Prop} (hid : ∀ x, motive (𝟙 x))
    {p : P ⟶ Q} {g : P ⟶ X} (hp : motive p) (hg : motive g) {a a' : SpanCategory.{u}} (e : a ⟶ a') :
    motive ((diagram p g).map e) := by
  have key {b b' : WalkingSpan} (e : b ⟶ b') : motive ((span p g).map e) := by
    obtain _ | j := e
    · exact (congrArg motive ((span p g).map_id b)).mpr (hid _)
    · cases j <;> assumption
  exact key _

end SpanCategory

variable {T : Type u} [SmallCategory T] {X P : FinPointed.{u} × T ⥤ SSet.{u}} {t₀ : T}
  (p : P ⟶ CategoryTheory.Prod.fst _ _ ⋙ monoidFamily.member X t₀) (g : P ⟶ X)

/-- The span `X t₀ ← P → X` as a strict family. -/
abbrev spanFamily : FinPointed.{u} × (T × SpanCategory.{u}) ⥤ SSet.{u} :=
  totalFamily (SpanCategory.diagram p g)

namespace spanFamily

variable (T) in
/-- The inclusion of the two outer copies of `T`. -/
abbrev legs : T ⊕ T ⥤ T × SpanCategory.{u} :=
  Functor.sum' (CategoryTheory.Prod.sectL T (SpanCategory.mk .left))
    (CategoryTheory.Prod.sectL T (SpanCategory.mk .right))

/-- The functor which is constant on the first copy of `T` and the identity on the second one. -/
abbrev fold (t₀ : T) : T ⊕ T ⥤ T := Functor.sum' ((Functor.const T).obj t₀) (𝟭 T)

/-- The restriction to the outer copies of `T`, on objects. -/
def legsIsoApp (l : FinPointed.{u} × (T ⊕ T)) :
    ((𝟭 FinPointed.{u}).prod (fold t₀) ⋙ X).obj l ≅
      ((𝟭 FinPointed.{u}).prod (legs T) ⋙ spanFamily p g).obj l :=
  match l with
  | ⟨_, .inl _⟩ => Iso.refl _
  | ⟨_, .inr _⟩ => Iso.refl _

/-- The restriction of the family to the outer copies of `T`. -/
@[simps! hom_app]
def legsIso : (𝟭 FinPointed.{u}).prod (fold t₀) ⋙ X ≅
    (𝟭 FinPointed.{u}).prod (legs T) ⋙ spanFamily p g :=
  NatIso.ofComponents (legsIsoApp p g) fun {l l'} f ↦ by
    obtain ⟨n, l⟩ := l
    obtain ⟨n', l'⟩ := l'
    obtain ⟨β, f⟩ := f
    cases l with
    | inl t =>
      cases l' with
      | inl t' => exact (Category.comp_id _).trans (Category.id_comp _).symm
      | inr t' => exact f.elim
    | inr t =>
      cases l' with
      | inl t' => exact f.elim
      | inr t' => exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The values of the family of a span are quasicategories. -/
lemma quasicategory (hX : ∀ l, Quasicategory (X.obj l)) (hP : ∀ l, Quasicategory (P.obj l)) :
    ∀ l, Quasicategory ((spanFamily p g).obj l) := fun l ↦ match l with
  | (_, _, ⟨none⟩) => hP _
  | (_, _, ⟨some .left⟩) => hX _
  | (_, _, ⟨some .right⟩) => hX _

/-- The maps from the apex. -/
@[simps]
def fromApex : (𝟭 FinPointed.{u}).prod (CategoryTheory.Prod.fst T SpanCategory.{u}) ⋙ P ⟶
    spanFamily p g where
  app l := ((SpanCategory.cone p g).app l.2.2).app (l.1, l.2.1)
  naturality l l' f := by
    refine (((SpanCategory.cone p g).app l'.2.2).naturality (f.1 ×ₘ f.2.1)).trans ?_
    refine (congrArg (fun z ↦ z.app (l.1, l.2.1) ≫ _) ((Category.id_comp _).symm.trans
      ((SpanCategory.cone p g).naturality f.2.2))).trans ?_
    exact Category.assoc _ _ _

/-- The maps from the apex, on the first outer copy. -/
lemma fromApex_left :
    ((𝟭 FinPointed.{u}).prod (Sum.inl_ T T ⋙ legs T)).whiskerLeft (fromApex p g) =
      p ≫ ((𝟭 FinPointed.{u}).prod (Sum.inl_ T T)).whiskerLeft (legsIso p g).hom := by
  ext1
  ext1 l
  exact (Category.comp_id _).symm

/-- The maps from the apex, on the second outer copy. -/
lemma fromApex_right :
    ((𝟭 FinPointed.{u}).prod (Sum.inr_ T T ⋙ legs T)).whiskerLeft (fromApex p g) =
      g ≫ ((𝟭 FinPointed.{u}).prod (Sum.inr_ T T)).whiskerLeft (legsIso p g).hom := by
  ext1
  ext1 l
  exact (Category.comp_id _).symm

/-- A transformation from a constant family to the apex gives one to the span. On the outer copies
it is determined by the composites with `p` and `g`. -/
lemma whiskerLeft_legs {V : FinPointed.{u} ⥤ SSet.{u}} {f : CategoryTheory.Prod.fst _ _ ⋙ V ⟶ X}
    {v : CategoryTheory.Prod.fst _ _ ⋙ V ⟶ P}
    (hp : v ≫ p = (CategoryTheory.Prod.fst _ T).whiskerLeft
      ((CategoryTheory.Prod.sectL _ t₀).whiskerLeft f)) (hg : v ≫ g = f) :
    ((𝟭 FinPointed.{u}).prod (fold t₀)).whiskerLeft f ≫ (legsIso p g).hom =
      ((𝟭 FinPointed.{u}).prod (legs T)).whiskerLeft
        (((𝟭 FinPointed.{u}).prod (CategoryTheory.Prod.fst T SpanCategory.{u})).whiskerLeft v ≫
          fromApex p g) := by
  ext1
  ext1 ⟨n, l⟩
  cases l with
  | inl t => exact (Category.comp_id _).trans (congrArg (fun z ↦ z.app (n, t)) hp).symm
  | inr t => exact (Category.comp_id _).trans (congrArg (fun z ↦ z.app (n, t)) hg).symm

end spanFamily

end SSet

end
