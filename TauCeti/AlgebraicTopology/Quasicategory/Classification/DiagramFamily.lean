/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Classification.NerveDiagram
public import TauCeti.AlgebraicTopology.Quasicategory.Classification.Restriction
public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.RetractionSpan

/-!
# Strict families over the nerve of a category

A strict diagram of `κ`-presentable symmetric monoidal quasicategories on a small category `J`, in
which the transition functors preserve small colimits, gives a strict family over the nerve of `J`:
its member at a string of arrows is the value of the diagram at the last object. If the restriction
of the diagram along `i : J₀ ⥤ J` is isomorphic to the restriction of a strict family `S` on `K`
along a functor from `J₀` to the category of simplices of `K`, then the restrictions of the two
families to the nerve of `J₀` are compared by the last vertex transformation.

## Main definitions

* `SSet.PresentableFamily.ofDiagram`: the family over the nerve of `J`.
* `SSet.PresentableFamily.lastVertexMap`: the transformation of a family given by the inclusions of
  last vertices.
* `SSet.PresentableFamily.compareDiagram`: the comparison of the two families.

## Main results

* `SSet.IsSegalDiagram.isCategoricalEquivalence_app`
* `SSet.PresentableFamily.isLevelwiseEquivalence_lastVertexMap`
* `SSet.PresentableFamily.isLevelwiseEquivalence_compareDiagram`

## References

* J. Lurie, *Higher Topos Theory*, §4.2.3.
* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w u

open CategoryTheory Opposite Simplicial TauCeti SSet.InfinityOperad

open scoped Prod

namespace SSet

open QCat MultilinearOperators

/-- A transformation of diagrams that satisfy the Segal condition is an equivalence at each finite
pointed set if it is one on the underlying quasicategories. -/
theorem IsSegalDiagram.isCategoricalEquivalence_app {M N : FinPointed.{u} ⥤ SSet.{u}}
    [∀ n, Quasicategory (M.obj n)] [∀ n, Quasicategory (N.obj n)] (hM : IsSegalDiagram M)
    (hN : IsSegalDiagram N) (f : M ⟶ N)
    (hf : IsCategoricalEquivalence (X := ⟨M.obj (.mk 1), inferInstance⟩)
      (Y := ⟨N.obj (.mk 1), inferInstance⟩) (ObjectProperty.homMk (f.app (.mk 1))))
    (n : FinPointed.{u}) :
    IsCategoricalEquivalence (X := ⟨M.obj n, inferInstance⟩) (Y := ⟨N.obj n, inferInstance⟩)
      (ObjectProperty.homMk (f.app n)) := by
  have h₁ := isCategoricalEquivalence_piObjMap fun _ : Fin n.len ↦ hf
  refine .of_comp_right (hN n) ?_
  refine (congrArg IsCategoricalEquivalence (ObjectProperty.hom_ext _ ?_)).mpr ((hM n).comp h₁)
  exact piObj.hom_ext fun i ↦ (f.naturality (FinPointed.ρ i)).symm

namespace SimplexIndex

variable {J : Type u} [SmallCategory J]

/-- The last object functor inverts the morphisms which preserve last vertices. -/
lemma isIso_lastObject_map {x y : SimplexIndex (nerve J)} (g : x ⟶ y)
    (hg : TauCeti.SimplexCategory.preservesTop g.down.unop.hom.unop) :
    IsIso ((lastObject J).map g) := by
  obtain ⟨@⟨p, y⟩⟩ := y
  obtain ⟨@⟨n, x⟩⟩ := x
  obtain ⟨⟨f, hf⟩⟩ := g
  change p ⟶ n at f
  obtain rfl : (nerve J).map f y = x := hf
  have h₁ : f.unop.toOrderHom (Fin.last _) = Fin.last _ :=
    (TauCeti.SimplexCategory.preservesTop_iff _).1 hg
  have h₂ : IsIso (homOfLE (Fin.le_last (f.unop.toOrderHom (Fin.last _)))) :=
    ⟨homOfLE h₁.ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have h : (lastObject J).map (ULift.up (Quiver.Hom.op ⟨f, rfl⟩) :
      (ofSimplex ((nerve J).map f y) : SimplexIndex (nerve J)) ⟶ ofSimplex y) =
        y.map (homOfLE (Fin.le_last (f.unop.toOrderHom (Fin.last _)))) := Category.id_comp _
  exact (congrArg IsIso h).mpr (CategoryTheory.Functor.map_isIso (y : ComposableArrows J _) _)

end SimplexIndex

namespace monoidFamily

variable {J J' : Type u} [SmallCategory J] [SmallCategory J'] (H : FinPointed.{u} × J ⥤ SSet.{u})
  (F : J' ⥤ J)

/-- The members of the restriction of a family. -/
lemma member_comp (t : J') : member ((𝟭 _).prod F ⋙ H) t = member H (F.obj t) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ β ↦
    (congrArg (fun z ↦ H.map (β ×ₘ z)) (F.map_id t)).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The projections of the restriction of a family. -/
lemma map_ρ_comp (n : FinPointed.{u}) (i : Fin n.len) (t : J') :
    ((𝟭 _).prod F ⋙ H).map (FinPointed.ρ i ×ₘ 𝟙 t) =
      H.map (FinPointed.ρ i ×ₘ 𝟙 (F.obj t)) :=
  congrArg (fun z ↦ H.map (FinPointed.ρ i ×ₘ z)) (F.map_id t)

end monoidFamily

lemma isSegalDiagram_congr {M N : FinPointed.{u} ⥤ SSet.{u}} (h : M = N)
    [∀ n, Quasicategory (M.obj n)] [∀ n, Quasicategory (N.obj n)] (hN : IsSegalDiagram N) :
    IsSegalDiagram M := by
  subst h
  exact hN

namespace PresentableFamily

attribute [local instance] uliftCategory

variable {κ : Cardinal.{w}} {J J₀ : Type (w + 1)} [SmallCategory J] [SmallCategory J₀]

/-- **The strict family over the nerve of a category** given by a strict diagram. -/
@[expose, simps functor]
def ofDiagram (H : FinPointed.{w + 1} × J ⥤ SSet.{w + 1}) (hq : ∀ l, Quasicategory (H.obj l))
    (hs : ∀ j, IsSegalDiagram (monoidFamily.member H j))
    (hp : ∀ j, PresentableTensor.objects.{w, w + 1} κ (H.obj (.mk 1, j)))
    (hm : IsMultilinearFamily smallShape.{w, w + 1} H) : PresentableFamily κ (nerve J) where
  functor := (𝟭 _).prod (SimplexIndex.lastObject J) ⋙ H
  quasicategory _ := hq _
  isSegalDiagram t := isSegalDiagram_congr (monoidFamily.member_comp H _ t) (hs _)
  presentable t := hp ((SimplexIndex.lastObject J).obj t)
  isMultilinearFamily :=
    ⟨fun t ↦ (congrArg (IsMultilinearMonoid _) (monoidFamily.member_comp H _ t)).mpr
      (hm.isMultilinearMonoid _),
      fun g ↦ hm.preservesColimitsOfShapes ((SimplexIndex.lastObject J).map g)⟩
  isCategoricalEquivalence_transition {t t'} g hg := by
    have := SimplexIndex.isIso_lastObject_map g hg
    have h₁ : IsIso (𝟙 (FinPointed.mk.{w + 1} 1) ×ₘ (SimplexIndex.lastObject J).map g) :=
      (isIso_prod_iff (f := (𝟙 (FinPointed.mk.{w + 1} 1) ×ₘ (SimplexIndex.lastObject J).map g))).2
        ⟨inferInstanceAs (IsIso (𝟙 _)), this⟩
    let ψ : (⟨H.obj (.mk 1, (SimplexIndex.lastObject J).obj t), hq _⟩ : QCat.{w + 1}) ⟶
        ⟨H.obj (.mk 1, (SimplexIndex.lastObject J).obj t'), hq _⟩ := ObjectProperty.homMk
      (H.map (𝟙 (FinPointed.mk.{w + 1} 1) ×ₘ (SimplexIndex.lastObject J).map g))
    have h₂ : IsIso ψ := (ObjectProperty.isIso_hom_iff _).1
      (inferInstanceAs (IsIso (H.map (𝟙 (FinPointed.mk 1) ×ₘ _))))
    exact .of_isIso ψ

lemma preservesCompactObjects_ofDiagram {H : FinPointed.{w + 1} × J ⥤ SSet.{w + 1}}
    (hq : ∀ l, Quasicategory (H.obj l)) (hs : ∀ j, IsSegalDiagram (monoidFamily.member H j))
    (hp : ∀ j, PresentableTensor.objects.{w, w + 1} κ (H.obj (.mk 1, j)))
    (hm : IsMultilinearFamily smallShape.{w, w + 1} H)
    (h : MultilinearDiagram.PreservesCompactTuples.{w, w + 1} κ (monoidFamily H)) :
    (ofDiagram H hq hs hp hm).PreservesCompactObjects :=
  fun l l' β x hx j ↦ by
    have h₁ := h (((𝟭 _).prod (SimplexIndex.lastObject J)).map β) x (fun i ↦
      (congrArg (fun z ↦ IsCardinalCompact (z.app (op ⦋0⦌) x) κ)
        (monoidFamily.map_ρ_comp H _ l.1 i l.2)).mp (hx i)) j
    exact (congrArg (fun z ↦ IsCardinalCompact ((H.map _ ≫ z).app (op ⦋0⦌) x) κ)
      (monoidFamily.map_ρ_comp H _ l'.1 j l'.2)).mpr h₁

variable {K : SSet.{w + 1}} (S : PresentableFamily κ K)

/-- The transformation of a strict family given by the images of the last vertices of a string of
simplices in the last simplex. -/
@[expose]
def lastVertexMap (Q : J ⥤ SimplexIndex K) :
    (S.comap (nerveMap Q ≫ SimplexIndex.lastVertex K)).functor ⟶
      (𝟭 _).prod (SimplexIndex.lastObject J ⋙ Q) ⋙ S.functor :=
  Functor.whiskerRight (NatTrans.prod (𝟙 (𝟭 FinPointed.{w + 1}))
    (SimplexIndex.lastVerticesTransformation Q)) S.functor

/-- The equivalences of a strict family at every finite pointed set. -/
lemma isCategoricalEquivalence_map {t t' : SimplexIndex K} (g : t ⟶ t')
    (hg : TauCeti.SimplexCategory.preservesTop g.down.unop.hom.unop) (n : FinPointed.{w + 1}) :
    IsCategoricalEquivalence (X := ⟨S.functor.obj (n, t), inferInstance⟩)
      (Y := ⟨S.functor.obj (n, t'), inferInstance⟩)
        (ObjectProperty.homMk (S.functor.map (𝟙 n ×ₘ g))) :=
  (S.isSegalDiagram t).isCategoricalEquivalence_app (S.isSegalDiagram t')
    { app n := S.functor.map (𝟙 n ×ₘ g)
      naturality _ _ _ := (S.functor.map_comp _ _).symm.trans (.trans (congrArg S.functor.map
        (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((Category.id_comp _).trans (Category.comp_id _).symm))) (S.functor.map_comp _ _)) }
    (S.isCategoricalEquivalence_transition g hg) n

theorem isLevelwiseEquivalence_lastVertexMap (Q : J ⥤ SimplexIndex K) :
    IsLevelwiseEquivalence (S.lastVertexMap Q) :=
  ⟨fun _ ↦ S.quasicategory _, fun _ ↦ S.quasicategory _, fun _ ↦
    S.isCategoricalEquivalence_map _ (SimplexIndex.preservesTop_lastVerticesTransformation Q _) _⟩

variable (i : J₀ ⥤ J) (Q : J₀ ⥤ SimplexIndex K) {H : FinPointed.{w + 1} × J ⥤ SSet.{w + 1}}

/-- **Comparison of a strict family with a strict diagram.** If the restriction of the diagram `H`
along `i` is isomorphic to the restriction of the family `S` along `Q`, then the family which `H`
defines on the nerve of `J₀` receives an equivalence from the restriction of `S` along the last
vertex map of `Q`. -/
@[expose]
def compareDiagram (e : (𝟭 _).prod Q ⋙ S.functor ≅ (𝟭 _).prod i ⋙ H) :
    (S.comap (nerveMap Q ≫ SimplexIndex.lastVertex K)).functor ⟶
      (𝟭 _).prod (SimplexIndex.map (nerveMap i)) ⋙ (𝟭 _).prod (SimplexIndex.lastObject J) ⋙ H :=
  S.lastVertexMap Q ≫ ((𝟭 _).prod (SimplexIndex.lastObject J₀)).whiskerLeft e.hom ≫
    Functor.whiskerRight (NatTrans.prod (𝟙 (𝟭 FinPointed.{w + 1}))
      (eqToHom (SimplexIndex.map_nerveMap_comp_lastObject i).symm)) H

lemma compareDiagram_app (e : (𝟭 _).prod Q ⋙ S.functor ≅ (𝟭 _).prod i ⋙ H)
    (l : FinPointed.{w + 1} × SimplexIndex (nerve J₀)) :
    (S.compareDiagram i Q e).app l =
      (S.lastVertexMap Q).app l ≫ e.hom.app (l.1, (SimplexIndex.lastObject J₀).obj l.2) := by
  refine congrArg ((S.lastVertexMap Q).app l ≫ ·) ((congrArg (e.hom.app _ ≫ ·) ?_).trans
    (Category.comp_id _))
  have h : (eqToHom (SimplexIndex.map_nerveMap_comp_lastObject i).symm).app l.2 = 𝟙 _ :=
    (eqToHom_app _ _).trans (eqToHom_refl _ rfl)
  exact (congrArg (fun z ↦ H.map (𝟙 l.1 ×ₘ z)) h).trans (H.map_id _)

theorem isLevelwiseEquivalence_compareDiagram (hq : ∀ l, Quasicategory (H.obj l))
    (e : (𝟭 _).prod Q ⋙ S.functor ≅ (𝟭 _).prod i ⋙ H) :
    IsLevelwiseEquivalence (S.compareDiagram i Q e) := by
  have h₁ : IsLevelwiseEquivalence e.hom :=
    have (l : FinPointed.{w + 1} × J₀) : Quasicategory (((𝟭 _).prod Q ⋙ S.functor).obj l) :=
      S.quasicategory _
    have (l : FinPointed.{w + 1} × J₀) : Quasicategory (((𝟭 _).prod i ⋙ H).obj l) := hq _
    isLevelwiseEquivalence_of_isIso _
  refine (S.isLevelwiseEquivalence_lastVertexMap Q).comp ((h₁.whiskerLeft _).comp ?_)
  have (l : FinPointed.{w + 1} × SimplexIndex (nerve J₀)) :
      Quasicategory (((𝟭 _).prod (SimplexIndex.lastObject J₀) ⋙ (𝟭 _).prod i ⋙ H).obj l) :=
    hq _
  have (l : FinPointed.{w + 1} × SimplexIndex (nerve J₀)) :
      Quasicategory (((𝟭 _).prod (SimplexIndex.map (nerveMap i)) ⋙
    (𝟭 _).prod (SimplexIndex.lastObject J) ⋙ H).obj l) := hq _
  have h₂ : IsIso (NatTrans.prod (𝟙 (𝟭 FinPointed.{w + 1}))
      (eqToHom (SimplexIndex.map_nerveMap_comp_lastObject i).symm)) :=
    inferInstanceAs (IsIso (NatIso.prod (Iso.refl (𝟭 FinPointed.{w + 1}))
      (eqToIso (SimplexIndex.map_nerveMap_comp_lastObject i).symm)).hom)
  have h₃ := CategoryTheory.Functor.isIso_whiskerRight (NatTrans.prod (𝟙 (𝟭 FinPointed.{w + 1}))
      (eqToHom (SimplexIndex.map_nerveMap_comp_lastObject i).symm)) H
  exact isLevelwiseEquivalence_of_isIso _

end PresentableFamily

end SSet

end
