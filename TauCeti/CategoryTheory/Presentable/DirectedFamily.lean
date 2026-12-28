/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.CategoryTheory.Presentable.Limits
import TauCeti.CategoryTheory.Presentable.IsCardinalFiltered

/-!
# Directed presentations of objects and of families of objects

Every object of a `κ`-accessible category is a colimit of `κ`-presentable objects over a
`κ`-directed partially ordered set. For a small family of objects of a `κ`-accessible category with
an initial object, there is such a presentation of the family in which every member of the diagram
has fewer than `κ` objects that are not initial.

## Main results

* `CategoryTheory.exists_isColimit_of_partialOrder`.
* `CategoryTheory.exists_isColimit_of_partialOrder_family`.
* `CategoryTheory.isCardinalPresentable_of_isColimit_family`: the coproduct of a family of
  `κ`-presentable objects of which fewer than `κ` are not initial is `κ`-presentable.

## References

* J. Adámek and J. Rosický, *Locally presentable and accessible categories*, §1.A.
-/

public section

open CategoryTheory Limits

universe w

namespace CategoryTheory

private lemma exists_colimitPresentation_of_partialOrder {C : Type*} [Category* C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory.{w} C κ] (X : C) :
    ∃ (D : Type w) (_ : PartialOrder D) (_ : IsCardinalFiltered D κ)
      (p : ColimitPresentation D X), ∀ d, IsCardinalPresentable (p.diag.obj d) κ := by
  have hP := isCardinalFilteredGenerator_isCardinalPresentable C κ
  obtain ⟨J₀, _, _, ⟨p₀⟩⟩ := hP.exists_colimitsOfShape X
  obtain ⟨J, _, _, F, _⟩ := IsCardinalFiltered.exists_cardinal_directed J₀ κ
  exact ⟨J, _, inferInstance, (p₀.reindex F).toColimitPresentation,
    fun d ↦ hP.le_isCardinalPresentable _ ((p₀.reindex F).prop_diag_obj d)⟩

/-- An object of a `κ`-accessible category is a colimit of `κ`-presentable objects over a
`κ`-directed partially ordered set. -/
lemma exists_isColimit_of_partialOrder {C : Type*} [Category* C] (κ : Cardinal.{w})
    [Fact κ.IsRegular] [IsCardinalAccessibleCategory.{w} C κ] (X : C) :
    ∃ (D : Type w) (_ : PartialOrder D) (_ : IsCardinalFiltered D κ) (Φ : D ⥤ C) (c : Cocone Φ),
      Nonempty (IsColimit c) ∧ (∀ d, IsCardinalPresentable (Φ.obj d) κ) ∧ c.pt = X := by
  obtain ⟨D, _, _, p, hp⟩ := exists_colimitPresentation_of_partialOrder κ X
  exact ⟨D, _, inferInstance, _, p.cocone, ⟨p.isColimit⟩, hp, rfl⟩

/-- An initial object is presentable. -/
private lemma isCardinalPresentable_initial {C : Type*} [Category* C] (κ : Cardinal.{w})
    [Fact κ.IsRegular] [HasInitial C] : IsCardinalPresentable (⊥_ C) κ :=
  .mk fun J _ _ _ _ _ ↦
    have := isFiltered_of_isCardinalFiltered J κ
    ⟨fun _ ↦ ⟨(IsFiltered.nonempty (C := J)).some, initial.to _, initial.hom_ext _ _⟩,
      fun j _ _ _ ↦ ⟨j, 𝟙 _, initial.hom_ext _ _⟩⟩

section WithBot

variable {C : Type*} [Category* C] [HasInitial C] {α : Type w} [Preorder α] (Φ : α ⥤ C)

/-- The extension of a diagram to a new least element, with value the initial object. -/
private noncomputable def extendBot : WithBot α ⥤ C where
  obj a := match a with
    | ⊥ => ⊥_ C
    | (a : α) => Φ.obj a
  map {a b} f := match a, b with
    | ⊥, _ => initial.to _
    | (a : α), ⊥ => (WithBot.not_coe_le_bot a (leOfHom f)).elim
    | (a : α), (b : α) => Φ.map (homOfLE (WithBot.coe_le_coe.1 (leOfHom f)))
  map_id a := match a with
    | ⊥ => initial.hom_ext _ _
    | (a : α) => Φ.map_id a
  map_comp {a b c} f g := match a, b, c with
    | ⊥, _, _ => initial.hom_ext _ _
    | (a : α), ⊥, _ => (WithBot.not_coe_le_bot a (leOfHom f)).elim
    | (a : α), (b : α), ⊥ => (WithBot.not_coe_le_bot b (leOfHom g)).elim
    | (a : α), (b : α), (c : α) => Φ.map_comp _ _

/-- The extension of a cocone. -/
private noncomputable def extendBotCocone (c : Cocone Φ) : Cocone (extendBot Φ) where
  pt := c.pt
  ι :=
    { app a := match a with
        | ⊥ => initial.to _
        | (a : α) => c.ι.app a
      naturality a b f := match a, b with
        | ⊥, _ => initial.hom_ext _ _
        | (a : α), ⊥ => (WithBot.not_coe_le_bot a (leOfHom f)).elim
        | (a : α), (b : α) => c.ι.naturality _ }

private noncomputable def isColimitExtendBotCocone [IsFiltered α] {c : Cocone Φ}
    (hc : IsColimit c) : IsColimit (extendBotCocone Φ c) :=
  let i : α ⥤ WithBot α := Monotone.functor (f := fun a ↦ (a : WithBot α))
    fun _ _ h ↦ WithBot.coe_le_coe.2 h
  have : i.Final := Functor.final_of_exists_of_isFiltered _ (fun a ↦ match a with
    | ⊥ => ⟨IsFiltered.nonempty.some, ⟨homOfLE bot_le⟩⟩
    | (a : α) => ⟨a, ⟨𝟙 _⟩⟩) fun {_ a} _ _ ↦ ⟨a, 𝟙 _, Subsingleton.elim _ _⟩
  Functor.Final.isColimitWhiskerEquiv i _ hc

end WithBot

/-- The set of families with fewer than `κ` members different from `⊥`. -/
private abbrev SmallSupport (κ : Cardinal.{w}) {I : Type w} (α : I → Type w) : Type w :=
  {f : ∀ i, WithBot (α i) // HasCardinalLT {i // f i ≠ ⊥} κ}

private lemma isCardinalFiltered_smallSupport (κ : Cardinal.{w}) [Fact κ.IsRegular] {I : Type w}
    (α : I → Type w) [∀ i, PartialOrder (α i)] [∀ i, IsCardinalFiltered (α i) κ] :
    IsCardinalFiltered (SmallSupport κ α) κ := by
  classical
  rw [isCardinalFiltered_preorder_iff]
  intro s hs
  let U : Set I := ⋃ f : s, {i | f.val.val i ≠ ⊥}
  have hU : HasCardinalLT U κ := hasCardinalLT_iUnion _ hs fun f ↦ f.val.property
  have h (i : I) : ∃ b : WithBot (α i), ∀ f ∈ s, f.val i ≤ b := by
    obtain ⟨b, hb⟩ := (isCardinalFiltered_preorder_iff (α i) κ).1 inferInstance
      {a | ∃ f ∈ s, f.val i = a} (by
        choose g hg hg' using fun x : {a : α i | ∃ f ∈ s, f.val i = a} ↦ x.property
        refine hs.of_injective (fun x ↦ ⟨g x, hg x⟩) fun x y hxy ↦ ?_
        have h : g x = g y := congrArg Subtype.val hxy
        exact Subtype.ext (WithBot.coe_injective ((hg' x).symm.trans (h ▸ hg' y))))
    refine ⟨b, fun f hf ↦ ?_⟩
    cases h : f.val i with
    | bot => exact bot_le
    | coe a => exact WithBot.coe_le_coe.2 (hb ⟨f, hf, h⟩)
  choose b hb using h
  refine ⟨⟨fun i ↦ if i ∈ U then b i else ⊥, hU.of_injective (fun x ↦ ⟨x.val, ?_⟩)
    fun x y h ↦ Subtype.ext (congrArg (fun z : U ↦ z.val) h)⟩, fun f hf i ↦ ?_⟩
  · by_contra hx
    exact x.property (ite_eq_right hx)
  · by_cases hi : i ∈ U
    · exact (hb i f hf).trans (ite_eq_left hi).ge
    · have : f.val i = ⊥ := by
        by_contra h'
        exact hi (Set.mem_iUnion.2 ⟨⟨f, hf⟩, h'⟩)
      rw [this]
      exact bot_le

/-- A small family of objects of a `κ`-accessible category with an initial object is a colimit of
families of `κ`-presentable objects over a `κ`-directed partially ordered set, such that each of
these families has fewer than `κ` members which are not initial. -/
theorem exists_isColimit_of_partialOrder_family {C : Type*} [Category* C] (κ : Cardinal.{w})
    [Fact κ.IsRegular] [IsCardinalAccessibleCategory.{w} C κ] [HasInitial C] {I : Type w}
    (X : Discrete I ⥤ C) :
    ∃ (D : Type w) (_ : PartialOrder D) (_ : IsCardinalFiltered D κ) (Φ : D ⥤ Discrete I ⥤ C)
      (c : Cocone Φ), Nonempty (IsColimit c) ∧
        (∀ d i, IsCardinalPresentable ((Φ.obj d).obj i) κ) ∧
        (∀ d, HasCardinalLT {i : I // IsEmpty (IsInitial ((Φ.obj d).obj ⟨i⟩))} κ) ∧ c.pt = X := by
  classical
  choose α _ _ p hp using fun i : I ↦ exists_colimitPresentation_of_partialOrder κ (X.obj ⟨i⟩)
  have := isCardinalFiltered_smallSupport κ α
  have := isFiltered_of_isCardinalFiltered (SmallSupport κ α) κ
  have (i : I) := isFiltered_of_isCardinalFiltered (α i) κ
  let ev (i : I) : SmallSupport κ α ⥤ WithBot (α i) :=
    Monotone.functor (f := fun f ↦ f.val i) fun _ _ h ↦ h i
  have hev (i : I) : (ev i).Final := Functor.final_of_exists_of_isFiltered _ (fun a ↦
    ⟨⟨Function.update (fun j ↦ (⊥ : WithBot (α j))) i a, by
      have : Subsingleton {j // Function.update (fun j ↦ (⊥ : WithBot (α j))) i a j ≠ ⊥} := by
        have h (x : {j // Function.update (fun j ↦ (⊥ : WithBot (α j))) i a j ≠ ⊥}) :
            x.val = i := by
          by_contra hx
          exact x.property (Function.update_of_ne hx _ _)
        exact ⟨fun x y ↦ Subtype.ext ((h x).trans (h y).symm)⟩
      exact hasCardinalLT_of_finite _ κ (Fact.out : κ.IsRegular).aleph0_le⟩,
      ⟨homOfLE (show a ≤ Function.update (fun j ↦ (⊥ : WithBot (α j))) i a i from
        (Function.update_self i a (fun j ↦ (⊥ : WithBot (α j)))).ge)⟩⟩)
    fun {_ f} _ _ ↦ ⟨f, 𝟙 _, Subsingleton.elim _ _⟩
  let Φ : SmallSupport κ α ⥤ Discrete I ⥤ C :=
    { obj f := Discrete.functor fun i ↦ (ev i ⋙ extendBot (p i).diag).obj f
      map h := Discrete.natTrans fun i ↦ (ev i.as ⋙ extendBot (p i.as).diag).map h
      map_id f := by
        ext i
        exact (ev i.as ⋙ extendBot (p i.as).diag).map_id f
      map_comp h h' := by
        ext i
        exact (ev i.as ⋙ extendBot (p i.as).diag).map_comp h h' }
  let c : Cocone Φ :=
    { pt := X
      ι :=
        { app f := Discrete.natTrans fun i ↦
            ((extendBotCocone (p i.as).diag (p i.as).cocone).whisker (ev i.as)).ι.app f
          naturality f f' h := by
            ext i
            exact ((extendBotCocone (p i.as).diag (p i.as).cocone).whisker
              (ev i.as)).ι.naturality h } }
  have hc : IsColimit c := evaluationJointlyReflectsColimits _ fun i ↦
    (Functor.Final.isColimitWhiskerEquiv (ev i.as) _).symm
      (isColimitExtendBotCocone (p i.as).diag (p i.as).isColimit)
  have hbot {β : Type w} [PartialOrder β] (Ψ : β ⥤ C) (a : WithBot β) :
      (a = ⊥ → Nonempty (IsInitial ((extendBot Ψ).obj a))) ∧
        ((∀ b, IsCardinalPresentable (Ψ.obj b) κ) →
          IsCardinalPresentable ((extendBot Ψ).obj a) κ) :=
    match a with
    | ⊥ => ⟨fun _ ↦ ⟨initialIsInitial⟩, fun _ ↦ isCardinalPresentable_initial κ⟩
    | (a : β) => ⟨fun h ↦ (WithBot.coe_ne_bot h).elim, fun h ↦ h a⟩
  refine ⟨SmallSupport κ α, inferInstance, ‹_›, Φ, c, ⟨hc⟩, fun f i ↦ (hbot _ _).2 (hp i.as),
    fun f ↦ f.property.of_injective (fun x ↦ ⟨x.val, fun h ↦ ?_⟩) fun x y h ↦
      Subtype.ext (congrArg (fun z : {i // f.val i ≠ ⊥} ↦ z.val) h), rfl⟩
  exact not_isEmpty_iff.2 ((hbot (p x.val).diag (f.val x.val)).1 h) x.property

/-- The coproduct of a family of `κ`-presentable objects of which fewer than `κ` are not initial is
`κ`-presentable. -/
theorem isCardinalPresentable_of_isColimit_family {C : Type*} [Category* C] [LocallySmall.{w} C]
    {κ : Cardinal.{w}}
    [Fact κ.IsRegular] {I : Type w} {X : Discrete I ⥤ C} {c : Cocone X} (hc : IsColimit c)
    (h : ∀ i, IsCardinalPresentable (X.obj i) κ)
    (h' : HasCardinalLT {i : I // IsEmpty (IsInitial (X.obj ⟨i⟩))} κ) :
    IsCardinalPresentable c.pt κ := by
  classical
  let S := {i : I // IsEmpty (IsInitial (X.obj ⟨i⟩))}
  let F : Discrete S ⥤ Discrete I := Discrete.functor fun s ↦ ⟨s.val⟩
  let t (s : Cocone (F ⋙ X)) (i : I) : X.obj ⟨i⟩ ⟶ s.pt :=
    if hi : IsEmpty (IsInitial (X.obj ⟨i⟩)) then s.ι.app ⟨⟨i, hi⟩⟩
      else (not_isEmpty_iff.1 hi).some.to _
  have ht (s : Cocone (F ⋙ X)) (i : S) : t s i.val = s.ι.app ⟨i⟩ := dite_eq_left i.property
  let hc' : IsColimit (c.whisker F) :=
    { desc s := hc.desc (Cocone.mk s.pt (Discrete.natTrans fun i ↦ t s i.as))
      fac s i := (hc.fac _ _).trans (ht s i.as)
      uniq s m hm := hc.hom_ext fun i ↦ by
        refine Eq.trans ?_ (hc.fac (Cocone.mk s.pt (Discrete.natTrans fun i ↦ t s i.as)) i).symm
        by_cases hi : IsEmpty (IsInitial (X.obj i))
        · exact (hm ⟨⟨i.as, hi⟩⟩).trans (ht s ⟨i.as, hi⟩).symm
        · exact (not_isEmpty_iff.1 hi).some.hom_ext _ _ }
  have (i : Discrete S) : IsCardinalPresentable ((F ⋙ X).obj i) κ := h _
  exact isCardinalPresentable_of_isColimit _ hc' κ (by
    rwa [hasCardinalLT_arrow_discrete_iff])

end CategoryTheory
