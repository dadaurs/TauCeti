/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Classification.InitialDiagram

/-!
# Diagrams of strict families as strict families

Let `A` and `T` be small categories, and let `W` be a diagram on `A` of families of diagrams of
quasicategories on finite pointed sets, indexed by `T`. We regard `W` as one family, indexed by
`T × A`, and show that the properties of its members which are needed for the classification of
families of `κ`-presentable symmetric monoidal quasicategories can be checked for each family `W a`
and each transformation `W e`.

## Main definitions

* `SSet.totalFamily W`: the family indexed by `T × A`.
* `SSet.toTotalFamily v`: the transformation from a constant family to `totalFamily W` given by
  transformations to each `W a`.

## Main results

* `SSet.totalFamily.isMultilinearFamily`
* `SSet.totalFamily.preservesCompactTuples`

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w w' u

open CategoryTheory Opposite Simplicial TauCeti SSet.InfinityOperad

open scoped Prod

namespace SSet

open QCat MultilinearOperators

variable {T A : Type u} [SmallCategory T] [SmallCategory A]
  (W : A ⥤ FinPointed.{u} × T ⥤ SSet.{u})

/-- A diagram of families indexed by `T`, as a family indexed by `T × A`. -/
@[expose, simps]
def totalFamily : FinPointed.{u} × (T × A) ⥤ SSet.{u} where
  obj l := (W.obj l.2.2).obj (l.1, l.2.1)
  map {l l'} f := (W.map f.2.2).app (l.1, l.2.1) ≫ (W.obj l'.2.2).map (f.1 ×ₘ f.2.1)
  map_id l := by
    refine (congrArg (fun z ↦ z.app (l.1, l.2.1) ≫ _) (W.map_id _)).trans ?_
    exact (Category.id_comp _).trans ((W.obj l.2.2).map_id _)
  map_comp {l l' l''} f g := by
    refine (congrArg₂ (fun z z' ↦ z.app (l.1, l.2.1) ≫ z') (W.map_comp f.2.2 g.2.2)
      ((W.obj l''.2.2).map_comp (f.1 ×ₘ f.2.1) (g.1 ×ₘ g.2.1))).trans ?_
    rw [NatTrans.comp_app, Category.assoc, Category.assoc, ← NatTrans.naturality_assoc]

/-- The transformation from a constant family given by transformations to each family. -/
@[expose, simps]
def toTotalFamily {V : FinPointed.{u} ⥤ SSet.{u}}
    (v : (Functor.const A).obj (CategoryTheory.Prod.fst FinPointed.{u} T ⋙ V) ⟶ W) :
    CategoryTheory.Prod.fst _ _ ⋙ V ⟶ totalFamily W where
  app l := (v.app l.2.2).app (l.1, l.2.1)
  naturality l l' f := by
    have h : (v.app l.2.2).app (l.1, l.2.1) ≫ (W.map f.2.2).app (l.1, l.2.1) =
        (v.app l'.2.2).app (l.1, l.2.1) :=
      congrArg (fun z ↦ z.app (l.1, l.2.1)) ((v.naturality f.2.2).symm.trans (Category.id_comp _))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact ((v.app l'.2.2).naturality (f.1 ×ₘ f.2.1)).trans
      (congrArg (· ≫ (W.obj l'.2.2).map (f.1 ×ₘ f.2.1)) h).symm

namespace totalFamily

variable {W}

lemma map_prod_id {m n : FinPointed.{u}} (β : m ⟶ n) (l : T × A) :
    (totalFamily W).map (β ×ₘ 𝟙 l : (m, l) ⟶ (n, l)) = (W.obj l.2).map (β ×ₘ 𝟙 l.1) :=
  (congrArg (fun z ↦ z.app (m, l.1) ≫ _) (W.map_id _)).trans (Category.id_comp _)

/-- The members of the total family. -/
lemma member_eq (l : T × A) :
    monoidFamily.member (totalFamily W) l = monoidFamily.member (W.obj l.2) l.1 :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ β ↦
    (map_prod_id β l).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

lemma isSegalDiagram_member [∀ l, Quasicategory ((totalFamily W).obj l)]
    [∀ a l, Quasicategory ((W.obj a).obj l)]
    (h : ∀ a t, IsSegalDiagram (monoidFamily.member (W.obj a) t)) (l : T × A) :
    IsSegalDiagram (monoidFamily.member (totalFamily W) l) :=
  isSegalDiagram_congr (member_eq l) (h _ _)

lemma isMultilinearFamily {ι : Type w'} {K : ι → SSet.{u}}
    (h : ∀ a, IsMultilinearFamily K (W.obj a))
    (h' : ∀ {a a' : A} (e : a ⟶ a') (t), PreservesColimitsOfShapes K ((W.map e).app (.mk 1, t))) :
    IsMultilinearFamily K (totalFamily W) where
  isMultilinearMonoid l := (congrArg (IsMultilinearMonoid K) (member_eq l)).mpr
    ((h _).isMultilinearMonoid _)
  preservesColimitsOfShapes f := (h' f.2 _).comp ((h _).preservesColimitsOfShapes f.1)

lemma preservesCompactTuples {T A : Type (w + 1)} [SmallCategory T] [SmallCategory A]
    {W : A ⥤ FinPointed.{w + 1} × T ⥤ SSet.{w + 1}} {κ : Cardinal.{w}}
    (h : ∀ a, MultilinearDiagram.PreservesCompactTuples.{w, w + 1} κ (monoidFamily (W.obj a)))
    (h' : ∀ {a a' : A} (e : a ⟶ a') (t) (x : ((W.obj a).obj (.mk 1, t)) _⦋0⦌),
      IsCardinalCompact x κ → IsCardinalCompact (C := (W.obj a').obj (.mk 1, t))
        (((W.map e).app (.mk 1, t)).app _ x) κ) :
    MultilinearDiagram.PreservesCompactTuples.{w, w + 1} κ (monoidFamily (totalFamily W)) := by
  rintro ⟨m, t, a⟩ ⟨n, t', a'⟩ ⟨b, g, e⟩ x hx j
  have hy (i : Fin m.len) : IsCardinalCompact (C := (W.obj a').obj (.mk 1, t))
      (((W.obj a').map (FinPointed.ρ i ×ₘ 𝟙 t)).app _ (((W.map e).app (m, t)).app _ x)) κ := by
    have h₁ : IsCardinalCompact (C := (W.obj a).obj (.mk 1, t))
        (((W.obj a).map (FinPointed.ρ i ×ₘ 𝟙 t)).app _ x) κ :=
      (congrArg (fun z : (W.obj a).obj (m, t) ⟶ (W.obj a).obj (.mk 1, t) ↦
        IsCardinalCompact (z.app (op ⦋0⦌) x) κ) (map_prod_id (FinPointed.ρ i) (t, a))).mp (hx i)
    exact (congrArg (fun z : (W.obj a).obj (m, t) ⟶ (W.obj a').obj (.mk 1, t) ↦
      IsCardinalCompact (z.app (op ⦋0⦌) x) κ)
        ((W.map e).naturality (FinPointed.ρ i ×ₘ 𝟙 t))).mp (h' e t _ h₁)
  have h₂ := h a' (b ×ₘ g : (m, t) ⟶ (n, t')) _ hy j
  exact (congrArg (fun z : (W.obj a').obj (n, t') ⟶ (W.obj a').obj (.mk 1, t') ↦
    IsCardinalCompact ((((W.map e).app (m, t) ≫ (W.obj a').map (b ×ₘ g)) ≫ z).app (op ⦋0⦌) x) κ)
      (map_prod_id (FinPointed.ρ j) (t', a'))).mpr h₂

end totalFamily

end SSet

end
