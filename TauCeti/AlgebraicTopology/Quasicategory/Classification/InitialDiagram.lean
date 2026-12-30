/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.WithTerminal.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Classification.DiagramFamily
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.Cone

/-!
# Strict families under a fixed member

Let `V` be a diagram of quasicategories on finite pointed sets, let `Z` be a family of such diagrams
indexed by a small category `L`, and let `v` be a transformation from the constant family `V` to
`Z`. We combine them into one family, indexed by the category `L` with an initial object adjoined,
whose member at the initial object is `V`. It inherits the properties of `V` and `Z` which are
needed for the classification of families of `κ`-presentable symmetric monoidal quasicategories.

## Main definitions

* `SSet.adjoinInitial v`: the family on `L` with an initial object adjoined.

## Main results

* `SSet.adjoinInitial.isMultilinearFamily`
* `SSet.adjoinInitial.preservesCompactTuples`

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w w' u

open CategoryTheory Opposite Simplicial TauCeti SSet.InfinityOperad

open scoped Prod

namespace SSet

open QCat MultilinearOperators

variable {L : Type u} [SmallCategory L] {V : FinPointed.{u} ⥤ SSet.{u}}
  {Z : FinPointed.{u} × L ⥤ SSet.{u}} (v : CategoryTheory.Prod.fst _ _ ⋙ V ⟶ Z)

/-- The family on `L` with an initial object adjoined given by a transformation from the constant
family with member `V` to `Z`. -/
@[expose]
def adjoinInitial : FinPointed.{u} × WithInitial L ⥤ SSet.{u} where
  obj
    | (n, .star) => V.obj n
    | (n, .of l) => Z.obj (n, l)
  map {a b} f := match a, b, f with
    | (_, .star), (_, .star), f => V.map f.1
    | (_, .star), (_, .of l), f => V.map f.1 ≫ v.app (_, l)
    | (_, .of _), (_, .of _), f => Z.map (f.1 ×ₘ WithInitial.down f.2)
    | (_, .of _), (_, .star), f => (f.2 : PEmpty).elim
  map_id
    | (_, .star) => V.map_id _
    | (_, .of _) => Z.map_id _
  map_comp {a b c} f g := match a, b, c, f, g with
    | (_, .star), (_, .star), (_, .star), _, _ => V.map_comp _ _
    | (_, .star), (_, .star), (_, .of l), f, g =>
      (congrArg (· ≫ v.app (_, l)) (V.map_comp f.1 g.1)).trans (Category.assoc _ _ _)
    | (_, .star), (_, .of l), (_, .of l'), f, g => by
      refine (congrArg (· ≫ v.app (_, l')) (V.map_comp f.1 g.1)).trans ?_
      refine (Category.assoc _ _ _).trans (.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (V.map f.1 ≫ ·) (v.naturality (g.1 ×ₘ WithInitial.down g.2))
    | (_, .of _), (_, .of _), (_, .of _), f, g =>
      Z.map_comp (f.1 ×ₘ WithInitial.down f.2) (g.1 ×ₘ WithInitial.down g.2)
    | (_, .of _), (_, .of _), (_, .star), _, g => (g.2 : PEmpty).elim
    | (_, .of _), (_, .star), _, f, _ => (f.2 : PEmpty).elim

namespace adjoinInitial

lemma member_star : monoidFamily.member (adjoinInitial v) .star = V := (rfl)

lemma member_of (l : L) :
    monoidFamily.member (adjoinInitial v) (.of l) = monoidFamily.member Z l := (rfl)

lemma quasicategory [hV : ∀ n, Quasicategory (V.obj n)] [hZ : ∀ l, Quasicategory (Z.obj l)] :
    ∀ l, Quasicategory ((adjoinInitial v).obj l) := fun l ↦ match l with
  | (_, .star) => hV _
  | (_, .of _) => hZ _

lemma isSegalDiagram_member [∀ n, Quasicategory (V.obj n)] [∀ l, Quasicategory (Z.obj l)]
    (hV' : IsSegalDiagram V) (hZ' : ∀ l, IsSegalDiagram (monoidFamily.member Z l)) :
    letI := quasicategory v
    ∀ l, IsSegalDiagram (monoidFamily.member (adjoinInitial v) l) := fun l ↦ match l with
  | .star => hV'
  | .of l => hZ' l

lemma isMultilinearFamily {ι : Type w'} {K : ι → SSet.{u}} (hV : IsMultilinearMonoid K V)
    (hZ : IsMultilinearFamily K Z) (hv : ∀ l, PreservesColimitsOfShapes K (v.app (.mk 1, l))) :
    IsMultilinearFamily K (adjoinInitial v) where
  isMultilinearMonoid
    | .star => hV
    | .of l => hZ.isMultilinearMonoid l
  preservesColimitsOfShapes {l l'} f := match l, l', f with
    | .star, .star, _ => (congrArg (PreservesColimitsOfShapes K) (V.map_id _)).mpr
      fun _ _ hφ ↦ (congrArg IsColimitCocone (Category.comp_id _)).mpr hφ
    | .star, .of l, _ => (congrArg (PreservesColimitsOfShapes K)
      ((congrArg (· ≫ v.app (_, l)) (V.map_id _)).trans (Category.id_comp _))).mpr (hv l)
    | .of _, .of _, f => hZ.preservesColimitsOfShapes (WithInitial.down f)
    | .of _, .star, f => (f : PEmpty).elim

lemma preservesCompactTuples {V : FinPointed.{w + 1} ⥤ SSet.{w + 1}} {L : Type (w + 1)}
    [SmallCategory L] {Z : FinPointed.{w + 1} × L ⥤ SSet.{w + 1}}
    (v : CategoryTheory.Prod.fst _ _ ⋙ V ⟶ Z) {κ : Cardinal.{w}}
    (hV : MultilinearDiagram.PreservesCompactTuples.{w, w + 1} κ (monoidDiagram V))
    (hZ : MultilinearDiagram.PreservesCompactTuples.{w, w + 1} κ (monoidFamily Z))
    (hv : ∀ l (x : (V.obj (.mk 1)) _⦋0⦌), IsCardinalCompact x κ →
      IsCardinalCompact (C := Z.obj (.mk 1, l)) ((v.app (.mk 1, l)).app _ x) κ) :
    MultilinearDiagram.PreservesCompactTuples.{w, w + 1} κ (monoidFamily (adjoinInitial v)) := by
  rintro ⟨m, _ | _⟩ ⟨n, _ | _⟩ ⟨β, f⟩ x hx j
  · exact hZ (β ×ₘ WithInitial.down f) x hx j
  · exact (f : PEmpty).elim
  · rename_i l
    have h := congrArg (fun z : V.obj n ⟶ Z.obj (.mk 1, l) ↦ z.app (op ⦋0⦌) ((V.map β).app _ x))
      (v.naturality (FinPointed.ρ j ×ₘ 𝟙 l : (n, l) ⟶ (.mk 1, l)))
    exact (congrArg (IsCardinalCompact (C := Z.obj (.mk 1, l)) · κ) h).mp (hv _ _ (hV β x hx j))
  · exact hV β x hx j

lemma compareIso_naturality {L₀ J' : Type u} [SmallCategory L₀] [SmallCategory J']
    {S : FinPointed.{u} × J' ⥤ SSet.{u}} {j₀ : J'} {j : L₀ ⥤ J'}
    (η : (Functor.const L₀).obj j₀ ⟶ j) (i : L₀ ⥤ L) {Z : FinPointed.{u} × L ⥤ SSet.{u}}
    (v : CategoryTheory.Prod.fst _ _ ⋙ monoidFamily.member S j₀ ⟶ Z)
    (θ : coneFamily S j ≅ (𝟭 _).prod i ⋙ Z)
    (h : coneMap S η ≫ θ.hom = ((𝟭 _).prod i).whiskerLeft v) {m n : FinPointed.{u}} (β : m ⟶ n)
    (l : L₀) : S.map (β ×ₘ η.app l) ≫ θ.hom.app (n, l) =
      (monoidFamily.member S j₀).map β ≫ v.app (n, i.obj l) := by
  have h₁ : S.map (𝟙 n ×ₘ η.app l) ≫ θ.hom.app (n, l) = v.app (n, i.obj l) :=
    congrArg (fun z ↦ z.app (n, l)) h
  let g : j₀ ⟶ j.obj l := η.app l
  have h₃ : (β ×ₘ g) = (β ×ₘ 𝟙 j₀) ≫ (𝟙 n ×ₘ g) :=
    Prod.ext (Category.comp_id β).symm (Category.id_comp g).symm
  have h₂ : S.map (β ×ₘ η.app l) = S.map (β ×ₘ 𝟙 j₀) ≫ S.map (𝟙 n ×ₘ η.app l) :=
    (congrArg S.map h₃).trans (S.map_comp _ _)
  rw [h₂, Category.assoc, h₁]
  rfl

/-- **Comparison with a strict family.** Let `S` be a family over a category `J'` with a functor
`j` and an object `j₀` with maps `η : j₀ ⟶ j l`. An isomorphism of the restriction of `S` along `j`
with the restriction of `Z` along `i`, under `V = S(-, j₀)`, extends to the initial objects. -/
@[expose]
def compareIso {L₀ J' : Type u} [SmallCategory L₀] [SmallCategory J']
    {S : FinPointed.{u} × J' ⥤ SSet.{u}} {j₀ : J'} {j : L₀ ⥤ J'}
    (η : (Functor.const L₀).obj j₀ ⟶ j) (i : L₀ ⥤ L)
    {Z : FinPointed.{u} × L ⥤ SSet.{u}}
    (v : CategoryTheory.Prod.fst _ _ ⋙ monoidFamily.member S j₀ ⟶ Z)
    (θ : coneFamily S j ≅ (𝟭 _).prod i ⋙ Z)
    (h : coneMap S η ≫ θ.hom = ((𝟭 _).prod i).whiskerLeft v) :
    (𝟭 _).prod (WithInitial.lift j (fun l ↦ η.app l) fun _ _ f ↦
      (η.naturality f).symm.trans (Category.id_comp _)) ⋙ S ≅
        (𝟭 _).prod (WithInitial.map i) ⋙ adjoinInitial v :=
  NatIso.ofComponents (fun l ↦ match l with
    | (_, .star) => Iso.refl _
    | (n, .of l) => θ.app (n, l)) fun {a b} f ↦ match a, b, f with
    | (_, .star), (_, .star), _ => (Category.comp_id _).trans (Category.id_comp _).symm
    | (_, .star), (_, .of _), f =>
      (compareIso_naturality η i v θ h f.1 _).trans (Category.id_comp _).symm
    | (_, .of _), (_, .of _), f => θ.hom.naturality (f.1 ×ₘ WithInitial.down f.2)
    | (_, .of _), (_, .star), f => (f.2 : PEmpty).elim

end adjoinInitial

end SSet

end
