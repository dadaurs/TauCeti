/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Classification.EquivalentUnder
public import TauCeti.AlgebraicTopology.Quasicategory.Classification.Extension
public import TauCeti.AlgebraicTopology.Quasicategory.Classification.TotalFamily
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.ConeNerve
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.SectionTransfer

/-!
# Classification of strict families under a fixed member

Let `S` be the universal strict family of `κ`-presentable symmetric monoidal quasicategories over
`𝒮`, let `V` be its member at an object `c`, and let `Z` be a strict family on a small category `L`
with a transformation `v` from the constant family `V`. We classify `Z` by a map from the nerve of
`L` to the undercategory `𝒮_{c/}`, relative to a subcategory `L₀` on which `Z` is given by the
universal family, and transfer the maps from the images of a section of `V` to units from `Z` to the
universal family.

## Main results

* `SSet.UniversalPresentableFamily.exists_classifyUnder`

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
-/

public section

universe w u

open CategoryTheory Opposite Simplicial TauCeti SSet.InfinityOperad

open scoped Prod

namespace SSet

open QCat MultilinearOperators SimplexIndex
open Functor.weightedNerve (π)
open SectionCategory (act restrict)

/-- The restriction of a transformation of families along an identification of functors. -/
private lemma whisker_transport {I₀ I' : Type u} [SmallCategory I₀] [SmallCategory I']
    {P S H : I' ⥤ SSet.{u}} (a : P ⟶ S) (b : P ⟶ H) {F G : I₀ ⥤ I'} (μ : F ≅ G) {D : I₀ ⥤ SSet.{u}}
    (d : D ⟶ F ⋙ P) (γ : F ⋙ S ⟶ F ⋙ H)
    (h : d ≫ F.whiskerLeft a ≫ γ = d ≫ F.whiskerLeft b) {M : I₀ ⥤ SSet.{u}} (ρ : G ⋙ H ⟶ M) :
    (d ≫ Functor.whiskerRight μ.hom P) ≫ G.whiskerLeft a ≫
      (Functor.whiskerRight μ.inv S ≫ γ ≫ Functor.whiskerRight μ.hom H) ≫ ρ =
        (d ≫ Functor.whiskerRight μ.hom P) ≫ G.whiskerLeft b ≫ ρ := by
  have h₁ : Functor.whiskerRight μ.hom P ≫ G.whiskerLeft a =
      F.whiskerLeft a ≫ Functor.whiskerRight μ.hom S := by ext; simp
  have h₂ : Functor.whiskerRight μ.hom P ≫ G.whiskerLeft b =
      F.whiskerLeft b ≫ Functor.whiskerRight μ.hom H := by ext; simp
  have h₃ : Functor.whiskerRight μ.hom S ≫ Functor.whiskerRight μ.inv S = 𝟙 _ := by
    rw [← Functor.whiskerRight_comp, μ.hom_inv_id, Functor.whiskerRight_id']
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₃, reassoc_of% h₂, reassoc_of% h]


namespace SimplexIndex

variable {K : SSet.{u}} {T : Type u} [SmallCategory T]

/-- The initial vertices of a family of cones. -/
@[expose, simps]
def coneVertices {c : K _⦋0⦌} (j : T ⥤ SimplexIndex (cosliceModel K c : SSet.{u})) :
    (Functor.const T).obj (vertex c) ⟶ j ⋙ cone c where
  app t := (coneVertex c).app (j.obj t)
  naturality _ _ f := (coneVertex c).naturality (j.map f)

variable {L L₀ : Type u} [SmallCategory L] [SmallCategory L₀]

/-- The comparison of the restriction of a map `r` to the undercategory with a functor `j` to its
simplices, if `r` is given by last vertices of `j`. -/
@[expose]
def lastVertices {X : SSet.{u}} {i₀ : L₀ ⥤ L} {r : nerve L ⟶ X} {j : L₀ ⥤ SimplexIndex X}
    (hr : nerveMap i₀ ≫ r = nerveMap j ≫ lastVertex X) :
    map (nerveMap i₀) ⋙ map r ⟶ lastObject L₀ ⋙ j :=
  eqToHom (congrArg map hr) ≫ lastVerticesTransformation j

end SimplexIndex

private lemma arrow_eqToHom_comp {C : Type*} [Category* C] {x y z : C} (h : x = y) (f : y ⟶ z) :
    Arrow.mk (eqToHom h ≫ f) = Arrow.mk f := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

namespace PresentableFamily

variable {κ : Cardinal.{w}} {K : SSet.{w + 1}} (S : PresentableFamily κ K)
  {L L₀ : Type (w + 1)} [SmallCategory L] [SmallCategory L₀]

/-- The transformation of the members of a strict family on the undercategory given by the last
vertices of a string of simplices in the last simplex. -/
@[expose]
def lastVerticesMap {c : K _⦋0⦌} {i₀ : L₀ ⥤ L} {r : nerve L ⟶ (cosliceModel K c : SSet.{w + 1})}
    {j : L₀ ⥤ SimplexIndex (cosliceModel K c : SSet.{w + 1})}
    (hr : nerveMap i₀ ≫ r = nerveMap j ≫ lastVertex _) :
    (𝟭 _).prod (map (nerveMap i₀)) ⋙ coneFamily S.functor (map r ⋙ cone c) ⟶
      (𝟭 _).prod (lastObject L₀) ⋙ coneFamily S.functor (j ⋙ cone c) :=
  Functor.whiskerRight (NatTrans.prod (𝟙 (𝟭 FinPointed.{w + 1}))
    (Functor.whiskerRight (lastVertices hr) (cone c))) S.functor

variable {i₀ : L₀ ⥤ L} {c : K _⦋0⦌}

omit [SmallCategory L₀] in
/-- The identification of the last objects of strings preceded by the initial object. -/
private def lastObjectMap {V : FinPointed.{w + 1} ⥤ SSet.{w + 1}}
    {Z : FinPointed.{w + 1} × L ⥤ SSet.{w + 1}} (v : CategoryTheory.Prod.fst _ _ ⋙ V ⟶ Z) :
    (𝟭 _).prod (coneIndex L) ⋙ (𝟭 _).prod (lastObject (WithInitial L)) ⋙ adjoinInitial v ⟶
      (𝟭 _).prod (lastObject L) ⋙ Z :=
  Functor.whiskerRight (NatTrans.prod (𝟙 (𝟭 FinPointed.{w + 1}))
    (eqToHom (coneIndex_comp_lastObject (L := L)))) (adjoinInitial v)

omit [SmallCategory L₀] in
private lemma lastObjectMap_app {V : FinPointed.{w + 1} ⥤ SSet.{w + 1}}
    {Z : FinPointed.{w + 1} × L ⥤ SSet.{w + 1}} (v : CategoryTheory.Prod.fst _ _ ⋙ V ⟶ Z) (l) :
    (lastObjectMap v).app l = 𝟙 _ := by
  have h : (eqToHom (coneIndex_comp_lastObject (L := L))).app l.2 = 𝟙 _ :=
    (eqToHom_app _ _).trans (eqToHom_refl _ rfl)
  exact (congrArg (fun z ↦ (adjoinInitial v).map (𝟙 l.1 ×ₘ z)) h).trans
    ((adjoinInitial v).map_id _)

private lemma isIso_lastObjectMap {V : FinPointed.{w + 1} ⥤ SSet.{w + 1}}
    {Z : FinPointed.{w + 1} × L ⥤ SSet.{w + 1}} (v : CategoryTheory.Prod.fst _ _ ⋙ V ⟶ Z) :
    IsIso (lastObjectMap v) := by
  have h₂ : IsIso (NatTrans.prod (𝟙 (𝟭 FinPointed.{w + 1}))
      (eqToHom (coneIndex_comp_lastObject (L := L)))) :=
    inferInstanceAs (IsIso (NatIso.prod (Iso.refl (𝟭 FinPointed.{w + 1}))
      (eqToIso (coneIndex_comp_lastObject (L := L)))).hom)
  exact CategoryTheory.Functor.isIso_whiskerRight _ _

private lemma congrMap_app {A B X : SSet.{w + 1}} {i : A ⟶ B} {r : B ⟶ X} {g : A ⟶ X}
    (h : i ≫ r = g) (F : FinPointed.{w + 1} × SimplexIndex X ⥤ SSet.{w + 1}) (n)
    (x : SimplexIndex A) :
    (congrMap h F).app (n, x) =
      F.map (𝟙 n ×ₘ (eqToHom (congrArg map h)).app x) := by
  subst h
  exact (F.map_id _).symm

private lemma op_eqToHom_app {A X : SSet.{w + 1}} {g g' : A ⟶ X} (h : g = g')
    (x : SimplexIndex A) : Hom.op ((eqToHom (congrArg map h)).app x) = 𝟙 _ := by
  subst h
  rfl

private lemma op_comp {X : SSet.{w + 1}} {t t' t'' : SimplexIndex X} (f : t ⟶ t') (g : t' ⟶ t'') :
    Hom.op (f ≫ g) = Hom.op g ≫ Hom.op f := rfl

/-- The comparison of the family with a diagram at a simplex. -/
private lemma compare_app {A B : Type (w + 1)} [SmallCategory A] [SmallCategory B] {i : A ⥤ B}
    {r : nerve B ⟶ K} {j : A ⥤ SimplexIndex K} (hr : nerveMap i ≫ r = nerveMap j ≫ lastVertex K)
    {H : FinPointed.{w + 1} × B ⥤ SSet.{w + 1}}
    (e : (𝟭 _).prod j ⋙ S.functor ≅ (𝟭 _).prod i ⋙ H) (n) (x : SimplexIndex (nerve A)) :
    (congrMap hr S.functor ≫ S.compareDiagram i j e).app (n, x) =
      S.functor.map (𝟙 n ×ₘ ((eqToHom (congrArg map hr)).app x ≫
        (lastVerticesTransformation j).app x)) ≫ e.hom.app (n, (lastObject A).obj x) := by
  refine (congrArg₂ (· ≫ ·) (congrMap_app hr S.functor n x)
    (S.compareDiagram_app i j e (n, x))).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine (S.functor.map_comp _ _).symm.trans (congrArg S.functor.map ?_)
  exact Prod.ext (Category.id_comp _) rfl

private lemma op_cone_map {t t' : SimplexIndex (cosliceModel K c : SSet.{w + 1})} (f : t ⟶ t') :
    Hom.op ((cone c).map f) = (SimplexCategory.vertexJoin.map (Hom.op f).unop).op := rfl

private lemma op_eqToHom_coneIndex (x : SimplexIndex (nerve L₀)) :
    Hom.op ((eqToHom (coneIndex_comp_map i₀).symm).app x) = 𝟙 _ := by
  rw [eqToHom_app, op_eqToHom]
  exact eqToHom_refl _ rfl

private lemma op_lastVertices {X : SSet.{w + 1}} {r : nerve L ⟶ X} {j : L₀ ⥤ SimplexIndex X}
    (hr : nerveMap i₀ ≫ r = nerveMap j ≫ lastVertex X) (x : SimplexIndex (nerve L₀)) :
    Hom.op ((lastVertices hr).app x) = Hom.op ((lastVerticesTransformation j).app x) :=
  (congrArg (_ ≫ ·) (op_eqToHom_app hr _)).trans (Category.comp_id _)

private lemma op_cone_map_eqToHom_comp {s s' t : SimplexIndex (cosliceModel K c : SSet.{w + 1})}
    (h : s = s') (f : s' ⟶ t) (h' : ((cone c).obj s').dim = ((cone c).obj s).dim) :
    Hom.op ((cone c).map (eqToHom h ≫ f)) = Hom.op ((cone c).map f) ≫ eqToHom h' := by
  subst h
  rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]

private lemma comp_eq_of_eq {A B : SimplexCategoryᵒᵖ} {g g' k : A ⟶ B} {e : B ⟶ B}
    (he : e = 𝟙 B) (hg : g = g') (hk : g' = k) : g ≫ e = k := by
  subst he hg hk
  exact Category.comp_id _

private lemma op_cone_lastVertices {r : nerve L ⟶ (cosliceModel K c : SSet.{w + 1})}
    {j : L₀ ⥤ SimplexIndex (cosliceModel K c : SSet.{w + 1})}
    (hr : nerveMap i₀ ≫ r = nerveMap j ≫ lastVertex _) (x : SimplexIndex (nerve L₀)) :
    Hom.op ((cone c).map ((lastVertices hr).app x)) =
      Hom.op ((cone c).map ((lastVerticesTransformation j).app x)) := by
  have h₀ : (map r).obj ((map (nerveMap i₀)).obj x) =
      (map (nerveMap j ≫ lastVertex _)).obj x := congrArg (fun z ↦ (map z).obj x) hr
  have h : (lastVertices hr).app x = eqToHom h₀ ≫ (lastVerticesTransformation j).app x :=
    congrArg (· ≫ (lastVerticesTransformation j).app x) (eqToHom_app _ _)
  refine (congrArg (fun z ↦ Hom.op ((cone c).map z)) h).trans ?_
  exact (op_cone_map_eqToHom_comp h₀ _ rfl).trans (comp_eq_of_eq (eqToHom_refl _ rfl) rfl rfl)

/-- The comparison on the strings preceded by the initial object. -/
private lemma compare_cone {r : nerve (WithInitial L) ⟶ K} (hc : r.app _ (starVertex L) = c)
    (j : L₀ ⥤ SimplexIndex (cosliceModel K c : SSet.{w + 1}))
    (hr : nerveMap (WithInitial.map i₀) ≫ r = nerveMap (coneLift c j) ≫ lastVertex K)
    (hr' : nerveMap i₀ ≫ cosliceLift r hc = nerveMap j ≫ lastVertex _)
    (x : SimplexIndex (nerve L₀)) :
    (map r).map ((eqToHom (coneIndex_comp_map i₀).symm).app x) ≫
      (lastVertices hr).app ((coneIndex L₀).obj x) =
        (show (map r).obj ((map (nerveMap i₀) ⋙ coneIndex L).obj x) ⟶
          (lastObject _ ⋙ coneLift c j).obj ((coneIndex L₀).obj x) from
            (cone c).map ((lastVertices hr').app x)) := by
  subst hc
  refine SimplexIndex.hom_ext ?_
  have h := op_lastVerticesTransformation_coneLift _ j x
  have h₁ := op_lastVertices hr ((coneIndex L₀).obj x)
  have h₂ := op_eqToHom_coneIndex (i₀ := i₀) x
  have h₄ := comp_eq_of_eq h₂ h₁ h
  exact h₄.trans (op_cone_lastVertices hr' x).symm

/-- The transformation of the members of families given by a transformation. -/
private def memberMap {T : Type (w + 1)} [SmallCategory T]
    {F G : FinPointed.{w + 1} × T ⥤ SSet.{w + 1}} (f : F ⟶ G) (t : T) :
    monoidFamily.member F t ⟶ monoidFamily.member G t where
  app n := f.app (n, t)
  naturality _ _ β := f.naturality (β ×ₘ 𝟙 t)

variable (L) in
/-- The initial vertices of the strings preceded by the initial object. -/
private def coneIndexVertices : (Functor.const (SimplexIndex (nerve L))).obj
    (vertex (starVertex L)) ⟶ coneIndex L :=
  coneVertices (map (cosliceLift (c := starVertex L) (𝟙 _) rfl))

private def coneIndexIso (i₀ : L₀ ⥤ L) :
    (𝟭 FinPointed.{w + 1}).prod (coneIndex L₀ ⋙ map (nerveMap (WithInitial.map i₀))) ≅
      (𝟭 FinPointed.{w + 1}).prod (map (nerveMap i₀) ⋙ coneIndex L) :=
  NatIso.prod (Iso.refl _) (eqToIso (coneIndex_comp_map i₀))

private lemma comp_eqToHom_eq {t t' : SimplexIndex K} (h : t = t') (f : vertex c ⟶ t)
    (f' : vertex c ⟶ t') (hf : (Hom.op f).unop.toOrderHom 0 = 0)
    (hf' : (Hom.op f').unop.toOrderHom 0 = 0) : f ≫ eqToHom h = f' := by
  subst h
  refine (Category.comp_id _).trans (SimplexIndex.hom_ext (Quiver.Hom.unop_inj ?_))
  exact SimplexCategory.Hom.ext_zero_left _ _ (hf.trans hf'.symm)

private lemma coneIndexVertices_comp (t : SimplexIndex (nerve L₀)) :
    (map (nerveMap (WithInitial.map i₀))).map ((coneIndexVertices L₀).app t) ≫
      (eqToHom (coneIndex_comp_map i₀)).app t =
        (coneIndexVertices L).app ((map (nerveMap i₀)).obj t) :=
  (congrArg (_ ≫ ·) (eqToHom_app _ _)).trans (comp_eqToHom_eq _ _ _ rfl rfl)

/-- **The span over the subcategory.** -/
private lemma exists_restriction {r : nerve (WithInitial L) ⟶ K}
    (j : L₀ ⥤ SimplexIndex (cosliceModel K (r.app _ (starVertex L)) : SSet.{w + 1}))
    (hr : nerveMap (WithInitial.map i₀) ≫ r = nerveMap (coneLift _ j) ≫ lastVertex K)
    {Z : FinPointed.{w + 1} × L ⥤ SSet.{w + 1}}
    {v : CategoryTheory.Prod.fst _ _ ⋙
      monoidFamily.member S.functor (vertex (r.app _ (starVertex L))) ⟶ Z}
    {θ : coneFamily S.functor (j ⋙ cone _) ≅ (𝟭 _).prod i₀ ⋙ Z}
    (h : coneMap S.functor (coneVertices j) ≫ θ.hom = ((𝟭 _).prod i₀).whiskerLeft v)
    {P : FinPointed.{w + 1} × SimplexIndex (nerve (WithInitial L)) ⥤ SSet.{w + 1}}
    {a : P ⟶ (S.comap r).functor}
    {b : P ⟶ (𝟭 _).prod (lastObject (WithInitial L)) ⋙ adjoinInitial v}
    {D : FinPointed.{w + 1} × SimplexIndex (nerve (WithInitial L₀)) ⥤ SSet.{w + 1}}
    {d : D ⟶ (𝟭 _).prod (map (nerveMap (WithInitial.map i₀))) ⋙ P}
    (hP : ∀ l, Quasicategory (P.obj l)) (hd : IsLevelwiseEquivalence d)
    (hγ : d ≫ ((𝟭 _).prod (map (nerveMap (WithInitial.map i₀)))).whiskerLeft a ≫
      congrMap hr S.functor ≫ S.compareDiagram (WithInitial.map i₀) (coneLift _ j)
        (adjoinInitial.compareIso (coneVertices j) i₀ v θ h) =
          d ≫ ((𝟭 _).prod (map (nerveMap (WithInitial.map i₀)))).whiskerLeft b)
    (hr' : nerveMap i₀ ≫ cosliceLift r rfl = nerveMap j ≫ lastVertex _) :
    ∃ (D' : FinPointed.{w + 1} × SimplexIndex (nerve L₀) ⥤ SSet.{w + 1})
      (d' : D' ⟶ (𝟭 _).prod (map (nerveMap i₀)) ⋙ (𝟭 _).prod (coneIndex L) ⋙ P)
      (tD : ((𝟭 _).prod (map (nerveMap i₀)) ⋙ CategoryTheory.Prod.fst _ _) ⋙
        monoidFamily.member D (vertex (starVertex L₀)) ⟶ D')
      (γ : (𝟭 _).prod (map (nerveMap i₀)) ⋙
        coneFamily S.functor (map (cosliceLift r rfl) ⋙ cone _) ⟶
          (𝟭 _).prod (map (nerveMap i₀)) ⋙ (𝟭 _).prod (lastObject L) ⋙ Z),
      IsLevelwiseEquivalence d' ∧
      tD ≫ d' = ((𝟭 _).prod (map (nerveMap i₀)) ⋙ CategoryTheory.Prod.fst _ _).whiskerLeft
        (memberMap d _) ≫ ((𝟭 _).prod (map (nerveMap i₀))).whiskerLeft
          (coneMap P (coneIndexVertices L)) ∧
      d' ≫ ((𝟭 _).prod (map (nerveMap i₀))).whiskerLeft
        (((𝟭 _).prod (coneIndex L)).whiskerLeft a) ≫ γ = d' ≫
          ((𝟭 _).prod (map (nerveMap i₀))).whiskerLeft
            (((𝟭 _).prod (coneIndex L)).whiskerLeft b ≫ lastObjectMap v) ∧
      ∀ l, γ.app l = (S.lastVerticesMap hr').app l ≫
        θ.hom.app (l.1, (lastObject L₀).obj l.2) := by
  refine ⟨(𝟭 _).prod (coneIndex L₀) ⋙ D, ((𝟭 _).prod (coneIndex L₀)).whiskerLeft d ≫
    Functor.whiskerRight (coneIndexIso i₀).hom P, coneMap D (coneIndexVertices L₀),
    (Functor.whiskerRight (coneIndexIso i₀).inv (S.comap r).functor ≫
      ((𝟭 _).prod (coneIndex L₀)).whiskerLeft (congrMap hr S.functor ≫
        S.compareDiagram (WithInitial.map i₀) (coneLift _ j)
          (adjoinInitial.compareIso (coneVertices j) i₀ v θ h)) ≫
        Functor.whiskerRight (coneIndexIso i₀).hom
          ((𝟭 _).prod (lastObject (WithInitial L)) ⋙ adjoinInitial v)) ≫
      ((𝟭 _).prod (map (nerveMap i₀))).whiskerLeft (lastObjectMap v), ?_, ?_, ?_, ?_⟩
  · have h₅ : IsLevelwiseEquivalence (((𝟭 _).prod (coneIndex L₀)).whiskerLeft d) :=
      hd.whiskerLeft _
    have _ := h₅.2.1
    have _ (l : FinPointed.{w + 1} × SimplexIndex (nerve L₀)) :
        Quasicategory (((𝟭 FinPointed.{w + 1}).prod (coneIndex L₀ ⋙ map (nerveMap
          (WithInitial.map i₀))) ⋙ P).obj l) := hP _
    have _ (l : FinPointed.{w + 1} × SimplexIndex (nerve L₀)) :
        Quasicategory (((𝟭 _).prod (map (nerveMap i₀)) ⋙ (𝟭 _).prod (coneIndex L) ⋙ P).obj l) :=
      hP _
    have := CategoryTheory.Functor.isIso_whiskerRight (coneIndexIso i₀).hom P
    exact h₅.comp (isLevelwiseEquivalence_of_isIso _)
  · ext1
    funext ⟨n, t⟩
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (Functor.whiskerRight
      (coneIndexIso i₀).hom P).app _) (d.naturality (𝟙 n ×ₘ (coneIndexVertices L₀).app t))).trans
        ((Category.assoc _ _ _).trans (congrArg (d.app _ ≫ ·) ?_)))
    refine (P.map_comp _ _).symm.trans (congrArg P.map (Prod.ext (Category.comp_id _) ?_))
    exact coneIndexVertices_comp t
  · exact whisker_transport a b (coneIndexIso i₀) _ _ (by
      ext1
      funext l
      exact congrArg (fun z ↦ z.app (((𝟭 _).prod (coneIndex L₀)).obj l)) hγ) _
  · intro l
    let e := adjoinInitial.compareIso (coneVertices j) i₀ v θ h
    let x := (coneIndex L₀).obj l.2
    have h₁ := S.compare_app hr e l.1 x
    have h₂ : (Functor.whiskerRight (coneIndexIso i₀).hom ((𝟭 _).prod (lastObject
        (WithInitial L)) ⋙ adjoinInitial v)).app l = 𝟙 _ := by
      have h₃ : (lastObject (WithInitial L)).map ((eqToHom (coneIndex_comp_map i₀)).app l.2) =
          𝟙 _ := (congrArg _ (eqToHom_app _ _)).trans ((eqToHom_map _ _).trans (eqToHom_refl _ rfl))
      exact (congrArg (fun z ↦ (adjoinInitial v).map (𝟙 l.1 ×ₘ z)) h₃).trans
        ((adjoinInitial v).map_id _)
    refine (congrArg₂ (· ≫ ·) (congrArg₂ (fun z z' ↦ (S.comap r).functor.map
      ((coneIndexIso i₀).inv.app l) ≫ z ≫ z') h₁ h₂) (lastObjectMap_app v _)).trans ?_
    refine (Category.comp_id _).trans ((congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    refine (S.functor.map_comp _ _).symm.trans (congrArg S.functor.map ?_)
    exact Prod.ext (Category.comp_id _) (compare_cone rfl j hr hr' l.2)

/-- **Transfer to the classifying family.** The passage from the comparison with the family over the
subcategory to the statement about maps to units. -/
private lemma agreeUpToTarget_restriction {j : L₀ ⥤ SimplexIndex (cosliceModel K c : SSet.{w + 1})}
    {r : nerve L ⟶ (cosliceModel K c : SSet.{w + 1})}
    (hr : nerveMap i₀ ≫ r = nerveMap j ≫ lastVertex _)
    {Z : FinPointed.{w + 1} × L ⥤ SSet.{w + 1}} (hZ : ∀ l, Quasicategory (Z.obj l))
    (θ : coneFamily S.functor (j ⋙ cone c) ≅ (𝟭 _).prod i₀ ⋙ Z)
    {γ : (𝟭 _).prod (map (nerveMap i₀)) ⋙ coneFamily S.functor (map r ⋙ cone c) ⟶
      (𝟭 _).prod (map (nerveMap i₀)) ⋙ (𝟭 _).prod (lastObject L) ⋙ Z}
    (hγ : ∀ l, γ.app l = (S.lastVerticesMap hr).app l ≫ θ.hom.app (l.1, (lastObject L₀).obj l.2))
    {e z : SectionCategory Z} {x x' : SectionCategory (coneFamily S.functor (map r ⋙ cone c))}
    {e₀ z₀ : SectionCategory (coneFamily S.functor (j ⋙ cone c))} {φ : e ⟶ z} {φ' : x ⟶ x'}
    {φ₀ : e₀ ⟶ z₀}
    (h : AgreeUpToTarget ((SectionCategory.map γ).map
      ((restrict ((𝟭 _).prod (map (nerveMap i₀))) _).map φ'))
        ((restrict ((𝟭 _).prod (map (nerveMap i₀))) _).map
          ((restrict ((𝟭 _).prod (lastObject L)) Z).map φ)))
    (h' : AgreeUpToTarget ((SectionCategory.map θ.hom).map φ₀)
      ((restrict ((𝟭 _).prod i₀) Z).map φ)) :
    AgreeUpToTarget ((SectionCategory.map (S.lastVerticesMap hr)).map
      ((restrict ((𝟭 _).prod (map (nerveMap i₀))) _).map φ'))
        ((restrict ((𝟭 _).prod (lastObject L₀)) _).map φ₀) := by
  let J := (𝟭 FinPointed.{w + 1}).prod (map (nerveMap i₀))
  have hF : J ⋙ (𝟭 _).prod (lastObject L) = (𝟭 _).prod (lastObject L₀) ⋙ (𝟭 _).prod i₀ :=
    congrArg (𝟭 FinPointed.{w + 1}).prod (map_nerveMap_comp_lastObject i₀)
  let θ' := ((𝟭 FinPointed.{w + 1}).prod (lastObject L₀)).whiskerLeft θ.inv
  let σ : J ⋙ (𝟭 _).prod (lastObject L) ⋙ Z ⟶
      (𝟭 _).prod (lastObject L₀) ⋙ coneFamily S.functor (j ⋙ cone _) :=
    Functor.whiskerRight (eqToHom hF) Z ≫ θ'
  have hσ (l) : σ.app l = θ.inv.app (l.1, (lastObject L₀).obj l.2) := by
    have h₅ : (eqToHom hF).app l = 𝟙 _ := (eqToHom_app _ _).trans (eqToHom_refl _ rfl)
    exact (congrArg (fun z ↦ Z.map z ≫ θ'.app l) h₅).trans
      ((congrArg (· ≫ θ'.app l) (Z.map_id _)).trans (Category.id_comp _))
  have hγσ : γ ≫ σ = S.lastVerticesMap hr := by
    ext1
    funext l
    refine (congrArg₂ (· ≫ ·) (hγ l) (hσ l)).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)
    exact congrArg (fun z ↦ z.app (l.1, (lastObject L₀).obj l.2)) θ.hom_inv_id
  have h₁ := h.map (SectionCategory.map σ)
  have h₂ := (h'.map (SectionCategory.map θ.inv)).map (restrict ((𝟭 _).prod (lastObject L₀)) _)
  have h₃ : Arrow.mk ((SectionCategory.map σ).map ((SectionCategory.map γ).map
      ((restrict J _).map φ'))) = Arrow.mk ((SectionCategory.map (S.lastVerticesMap hr)).map
        ((restrict J _).map φ')) := by
    rw [SectionCategory.arrow_map_map, hγσ]
  have h₄ : Arrow.mk ((SectionCategory.map σ).map ((restrict J _).map
      ((restrict ((𝟭 _).prod (lastObject L)) Z).map φ))) =
        Arrow.mk ((restrict ((𝟭 _).prod (lastObject L₀)) _).map ((SectionCategory.map θ.inv).map
          ((restrict ((𝟭 _).prod i₀) Z).map φ))) := by
    refine (Functor.arrow_map_eq _ (SectionCategory.arrow_restrict_restrict _ _ φ)).trans ?_
    refine (SectionCategory.arrow_map_restrict_congr hF σ θ' (fun l ↦ ?_) φ).trans ?_
    · exact (hσ l).trans (Category.id_comp _).symm
    · refine Eq.trans ?_ (SectionCategory.arrow_restrict_map _ θ.inv _).symm
      exact Functor.arrow_map_eq _ (SectionCategory.arrow_restrict_restrict _ _ φ).symm
  have h₅ : Arrow.mk ((SectionCategory.map θ.inv).map ((SectionCategory.map θ.hom).map φ₀)) =
      Arrow.mk φ₀ := by
    rw [SectionCategory.arrow_map_map, θ.hom_inv_id, SectionCategory.arrow_map_id]
  refine .trans (.of_arrow_eq h₃.symm) (h₁.trans (.trans (.of_arrow_eq h₄) (h₂.symm.trans ?_)))
  exact .of_arrow_eq (Functor.arrow_map_eq _ h₅)

/-- **Transfer of maps to units to the classifying family.** -/
private theorem exists_transfer {r : nerve (WithInitial L) ⟶ K} {c : K _⦋0⦌}
    (hc : r.app _ (starVertex L) = c) (j : L₀ ⥤ SimplexIndex (cosliceModel K c : SSet.{w + 1}))
    (hr : nerveMap (WithInitial.map i₀) ≫ r = nerveMap (coneLift c j) ≫ lastVertex K)
    {Z : FinPointed.{w + 1} × L ⥤ SSet.{w + 1}} (hZ : ∀ l, Quasicategory (Z.obj l))
    {v : CategoryTheory.Prod.fst _ _ ⋙ monoidFamily.member S.functor (vertex c) ⟶ Z}
    {θ : coneFamily S.functor (j ⋙ cone c) ≅ (𝟭 _).prod i₀ ⋙ Z}
    (h : coneMap S.functor (coneVertices j) ≫ θ.hom = ((𝟭 _).prod i₀).whiskerLeft v)
    {P : FinPointed.{w + 1} × SimplexIndex (nerve (WithInitial L)) ⥤ SSet.{w + 1}}
    {a : P ⟶ (S.comap r).functor}
    {b : P ⟶ (𝟭 _).prod (lastObject (WithInitial L)) ⋙ adjoinInitial v}
    {D : FinPointed.{w + 1} × SimplexIndex (nerve (WithInitial L₀)) ⥤ SSet.{w + 1}}
    {d : D ⟶ (𝟭 _).prod (map (nerveMap (WithInitial.map i₀))) ⋙ P}
    (ha : IsLevelwiseEquivalence a) (hb : IsLevelwiseEquivalence b)
    (hd : IsLevelwiseEquivalence d)
    (hγ : d ≫ ((𝟭 _).prod (map (nerveMap (WithInitial.map i₀)))).whiskerLeft a ≫
      congrMap hr S.functor ≫ S.compareDiagram (WithInitial.map i₀) (coneLift c j)
        (adjoinInitial.compareIso (coneVertices j) i₀ v θ h) =
          d ≫ ((𝟭 _).prod (map (nerveMap (WithInitial.map i₀)))).whiskerLeft b)
    (hr' : nerveMap i₀ ≫ cosliceLift r hc = nerveMap j ≫ lastVertex _) :
    EquivalentUnder (coneMap S.functor (coneVertices (map (cosliceLift r hc))))
      (((𝟭 _).prod (lastObject L)).whiskerLeft v) ∧
    ∀ {e : SectionCategory (monoidFamily.member S.functor (vertex c))} {z : SectionCategory Z}
      (_ : IsCoCartesianLift (π Z) z.val)
      (φ : (act.{w + 1} (CategoryTheory.Prod.fst _ _) v).obj e ⟶ z),
      ∃ (x : SectionCategory (coneFamily S.functor (map (cosliceLift r hc) ⋙ cone c)))
        (φ' : (act.{w + 1} (CategoryTheory.Prod.fst _ _) (coneMap S.functor
          (coneVertices (map (cosliceLift r hc))))).obj e ⟶ x),
        IsCoCartesianLift (π _) x.val ∧
        ∀ {z₀} (φ₀ : (act.{w + 1} (CategoryTheory.Prod.fst _ _)
          (coneMap S.functor (coneVertices j))).obj e ⟶ z₀),
          AgreeUpToTarget ((SectionCategory.map θ.hom).map φ₀)
            ((restrict ((𝟭 _).prod i₀) Z).map φ) →
          AgreeUpToTarget ((SectionCategory.map (S.lastVerticesMap hr')).map
            ((restrict ((𝟭 _).prod (map (nerveMap i₀))) _).map φ'))
              ((restrict ((𝟭 _).prod (lastObject L₀)) _).map φ₀) := by
  subst hc
  have := hZ
  obtain ⟨D', d', tD, γ, hd', h₃, h₄, h₅⟩ := S.exists_restriction j hr h hb.1 hd hγ hr'
  have h₆ : IsLevelwiseEquivalence (((𝟭 _).prod (coneIndex L)).whiskerLeft b ≫
      lastObjectMap v) := by
    have h₇ : IsLevelwiseEquivalence (((𝟭 _).prod (coneIndex L)).whiskerLeft b) :=
      hb.whiskerLeft _
    have _ := h₇.2.1
    have (l : FinPointed.{w + 1} × SimplexIndex (nerve L)) :
        Quasicategory (((𝟭 FinPointed.{w + 1}).prod (lastObject L) ⋙ Z).obj l) := hZ _
    have := isIso_lastObjectMap v
    exact h₇.comp (isLevelwiseEquivalence_of_isIso _)
  let V := monoidFamily.member S.functor (vertex (r.app _ (starVertex L)))
  let V' := monoidFamily.member P (vertex (starVertex L))
  have _ (n) : Quasicategory (V'.obj n) := hb.1 _
  let a₀ : V' ⟶ V := memberMap a (vertex (starVertex L))
  let b₀ : V' ⟶ V := memberMap b (vertex (starVertex L))
  let d₀ : monoidFamily.member D (vertex (starVertex L₀)) ⟶ V' := memberMap d _
  let η := coneIndexVertices L
  let tX := coneMap S.functor (coneVertices (map (cosliceLift r rfl)))
  let tY : CategoryTheory.Prod.fst _ _ ⋙ V' ⟶ (𝟭 _).prod (coneIndex L) ⋙ P := coneMap P η
  let tH : CategoryTheory.Prod.fst _ _ ⋙ V ⟶ (𝟭 _).prod (lastObject L) ⋙ Z :=
    ((𝟭 _).prod (lastObject L)).whiskerLeft v
  have e₁ : tY ≫ ((𝟭 _).prod (coneIndex L)).whiskerLeft a =
      (CategoryTheory.Prod.fst _ _).whiskerLeft a₀ ≫ tX := by
    ext1
    funext ⟨n, t⟩
    exact a.naturality (𝟙 n ×ₘ η.app t)
  have e₂ : tY ≫ ((𝟭 _).prod (coneIndex L)).whiskerLeft b ≫ lastObjectMap v =
      (CategoryTheory.Prod.fst _ _).whiskerLeft b₀ ≫ tH := by
    ext1
    funext ⟨n, t⟩
    have h₁ := b.naturality (𝟙 n ×ₘ η.app t)
    have h₂ : ((adjoinInitial v).map (𝟙 n ×ₘ (lastObject _).map (η.app t)) :
        V.obj n ⟶ Z.obj (n, (lastObject L).obj t)) = v.app (n, (lastObject L).obj t) :=
      (congrArg (· ≫ v.app (n, (lastObject L).obj t)) (V.map_id n)).trans (Category.id_comp _)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg₂ (· ≫ ·) h₁ (lastObjectMap_app v (n, t))).trans ?_
    exact (Category.comp_id _).trans (congrArg (b.app _ ≫ ·) h₂)
  have h₀ : IsLevelwiseEquivalence (d₀ ≫ b₀) :=
    ⟨fun _ ↦ hd.1 _, fun _ ↦ S.quasicategory _, fun n ↦ by
      have _ := hd.1
      have _ := hd.2.1
      have _ := hb.2.1
      exact (hd.2.2 (n, vertex (starVertex L₀))).comp (hb.2.2 (n, vertex (starVertex L)))⟩
  have h₀' : d₀ ≫ a₀ = d₀ ≫ b₀ := by
    ext1
    funext n
    let x := vertex (starVertex L₀)
    have h₁ := congrArg (fun z ↦ z.app (n, x)) hγ
    refine Eq.trans ?_ h₁
    refine congrArg (d.app (n, x) ≫ ·) ((Category.comp_id _).symm.trans
      (congrArg (a.app (n, vertex (starVertex L)) ≫ ·) ?_))
    refine Eq.trans ?_ (S.compare_app hr
      (adjoinInitial.compareIso (coneVertices j) i₀ v θ h) n x).symm
    refine Eq.trans ?_ (Category.comp_id _).symm
    refine (S.functor.map_id _).symm.trans (congrArg S.functor.map (Prod.ext rfl ?_))
    exact SimplexIndex.hom_ext (Quiver.Hom.unop_inj (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _))
  refine ⟨⟨_, _, _, ((𝟭 _).prod (coneIndex L)).whiskerLeft a, _,
    (CategoryTheory.Prod.fst _ _).whiskerLeft a₀, (CategoryTheory.Prod.fst _ _).whiskerLeft b₀, tY,
    (CategoryTheory.Prod.fst _ _).whiskerLeft d₀, ha.whiskerLeft _, h₆,
    h₀.whiskerLeft (CategoryTheory.Prod.fst _ _),
    congrArg (CategoryTheory.Prod.fst _ _).whiskerLeft h₀', e₁, e₂⟩, fun {e z} hz φ ↦ ?_⟩
  have e₅ : ((𝟭 _).prod (map (nerveMap i₀))).whiskerLeft tX ≫ γ =
      ((𝟭 _).prod (map (nerveMap i₀))).whiskerLeft tH := by
    ext1
    funext ⟨n, t⟩
    refine (congrArg (_ ≫ ·) (h₅ (n, t))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    have h₈ := congrArg (fun z ↦ z.app (n, (lastObject L₀).obj t)) h
    refine Eq.trans (congrArg (· ≫ _) ?_) h₈
    refine (S.functor.map_comp _ _).symm.trans (congrArg S.functor.map ?_)
    refine Prod.ext (Category.comp_id _) ?_
    exact ((coneVertex _).naturality ((lastVertices hr').app t)).symm.trans (Category.id_comp _)
  have h₇ : (act.{w + 1} (CategoryTheory.Prod.fst _ _) tH).obj e =
      (restrict ((𝟭 _).prod (lastObject L)) Z).obj ((act.{w + 1} (CategoryTheory.Prod.fst _ _)
        v).obj e) :=
    (congrArg (fun f : Arrow _ ↦ f.left) (SectionCategory.arrow_restrict_act.{w + 1}
      (K := CategoryTheory.Prod.fst _ _) ((𝟭 _).prod (lastObject L)) v (𝟙 e))).symm
  obtain ⟨x, φ', hx, hφ'⟩ := SectionCategory.exists_transfer.{w + 1}
    (K := CategoryTheory.Prod.fst _ _) (V := V) (V' := V') (a₀ := a₀) (b₀ := b₀) h₆ (tX := tX)
    (tY := tY) (tH := tH) e₁ e₂ (d₀ := d₀) h₀ h₀' (e := e) (z := (restrict _ Z).obj z)
      (fun m n e ↦ LiftCategory.isCoCartesian_map_baseChange _ _ _ e (hz _))
      (eqToHom h₇ ≫ (restrict _ Z).map φ)
  refine ⟨x, φ', hx, fun {z₀} φ₀ h₁ ↦ ?_⟩
  refine S.agreeUpToTarget_restriction hr' hZ θ h₅ ((hφ' hd' h₃ h₄ e₅).trans (.of_arrow_eq ?_)) h₁
  exact Functor.arrow_map_eq _ (arrow_eqToHom_comp h₇ _)

end PresentableFamily

namespace UniversalPresentableFamily

variable {κ : Cardinal.{w}} {hκ : κ.IsRegular} {hκ' : Cardinal.aleph0 < κ}
  (S : UniversalPresentableFamily hκ hκ') {c : S.base _⦋0⦌}
  {L L₀ : Type (w + 1)} [SmallCategory L] [SmallCategory L₀]

attribute [local instance] uliftCategory

/-- **Classification of strict families under a fixed member.** Let `Z` be a strict family of
`κ`-presentable symmetric monoidal quasicategories indexed by a category `L`, with a transformation
`v` from the constant family given by the member of the universal family at `c`. Suppose that the
restriction of `Z` along `i₀ : L₀ ⥤ L` is given by the universal family and a functor `j` to the
simplices of the undercategory. Then there is a map `r` from the nerve of `L` to the undercategory
whose restriction to `L₀` is given by the last vertices of `j`, the restriction of the universal
family along `r` is equivalent to `Z` under the member at `c`, and the maps in `Z` from the image of
a section of the member at `c` to units give such maps in the universal family. On `L₀` this is
compatible with the given identification. -/
theorem exists_classifyUnder (i₀ : L₀ ⥤ L) [Mono (nerveMap (WithInitial.map i₀))]
    (j : L₀ ⥤ SimplexIndex (cosliceModel S.base c : SSet.{w + 1}))
    {Z : FinPointed.{w + 1} × L ⥤ SSet.{w + 1}} (hZ : ∀ l, Quasicategory (Z.obj l))
    (hZs : ∀ l, IsSegalDiagram (monoidFamily.member Z l))
    (hZp : ∀ l, PresentableTensor.objects.{w, w + 1} κ (Z.obj (.mk 1, l)))
    (hZm : IsMultilinearFamily smallShape.{w, w + 1} Z)
    (hZκ : MultilinearDiagram.PreservesCompactTuples.{w, w + 1} κ (monoidFamily Z))
    {v : CategoryTheory.Prod.fst _ _ ⋙ S.member c ⟶ Z}
    (hv : ∀ l, PreservesColimitsOfShapes smallShape.{w, w + 1} (v.app (.mk 1, l)))
    (hvκ : ∀ l (x : ((S.member c).obj (.mk 1)) _⦋0⦌), IsCardinalCompact x κ →
      IsCardinalCompact (C := Z.obj (.mk 1, l)) ((v.app (.mk 1, l)).app _ x) κ)
    {θ : coneFamily S.family.functor (j ⋙ cone c) ≅ (𝟭 _).prod i₀ ⋙ Z}
    (h : coneMap S.family.functor (coneVertices j) ≫ θ.hom = ((𝟭 _).prod i₀).whiskerLeft v) :
    ∃ (r : nerve L ⟶ (cosliceModel S.base c : SSet.{w + 1}))
      (hr : nerveMap i₀ ≫ r = nerveMap j ≫ lastVertex _),
      EquivalentUnder (coneMap S.family.functor (coneVertices (map r)))
        (((𝟭 _).prod (lastObject L)).whiskerLeft v) ∧
      ∀ {e : SectionCategory (S.member c)} {z : SectionCategory Z}
        (_ : IsCoCartesianLift (π Z) z.val)
        (φ : (act.{w + 1} (CategoryTheory.Prod.fst _ _) v).obj e ⟶ z),
        ∃ (x : SectionCategory (coneFamily S.family.functor (map r ⋙ cone c)))
          (φ' : (act.{w + 1} (CategoryTheory.Prod.fst _ _) (coneMap S.family.functor
            (coneVertices (map r)))).obj e ⟶ x),
          IsCoCartesianLift (π _) x.val ∧
          ∀ {z₀} (φ₀ : (act.{w + 1} (CategoryTheory.Prod.fst _ _)
            (coneMap S.family.functor (coneVertices j))).obj e ⟶ z₀),
            AgreeUpToTarget ((SectionCategory.map θ.hom).map φ₀)
              ((restrict ((𝟭 _).prod i₀) Z).map φ) →
            AgreeUpToTarget ((SectionCategory.map (S.family.lastVerticesMap hr)).map
              ((restrict ((𝟭 _).prod (map (nerveMap i₀))) _).map φ'))
                ((restrict ((𝟭 _).prod (lastObject L₀)) _).map φ₀) := by
  have hV := S.family.isSegalDiagram (vertex c)
  have hVκ : MultilinearDiagram.PreservesCompactTuples.{w, w + 1} κ (monoidDiagram (S.member c)) :=
    fun m n β x hx i ↦ S.preservesCompactObjects (β ×ₘ 𝟙 (vertex c)) x hx i
  let H := PresentableFamily.ofDiagram (κ := κ) (adjoinInitial v) (adjoinInitial.quasicategory v)
    (adjoinInitial.isSegalDiagram_member v hV hZs)
    (fun l ↦ match l with
      | .star => S.family.presentable (vertex c)
      | .of l => hZp l)
    (adjoinInitial.isMultilinearFamily v (S.family.isMultilinearFamily.isMultilinearMonoid _)
      hZm hv)
  have hH : H.PreservesCompactObjects := PresentableFamily.preservesCompactObjects_ofDiagram _ _ _ _
    (adjoinInitial.preservesCompactTuples v hVκ hZκ hvκ)
  obtain ⟨r, hr, P, a, b, D, d, ha, hb, hd, hγ⟩ := S.exists_extension
    (i := nerveMap (WithInitial.map i₀)) (g := nerveMap (coneLift c j) ≫ lastVertex _) hH
      (S.family.isLevelwiseEquivalence_compareDiagram (WithInitial.map i₀) (coneLift c j)
        (adjoinInitial.quasicategory v) (adjoinInitial.compareIso (coneVertices j) i₀ v θ h))
  have hc : r.app _ (starVertex L) = c :=
    (congrArg (fun z ↦ z.app _ (starVertex L₀)) hr).trans (lastVertex_coneLift_starVertex c j)
  have hr' : nerveMap i₀ ≫ cosliceLift r hc = nerveMap j ≫ lastVertex _ := by
    refine (nerveMap_comp_cosliceLift r hc i₀).trans (Eq.trans ?_ (cosliceLift_coneLift c j))
    congr 1
  exact ⟨cosliceLift r hc, hr', S.family.exists_transfer hc j hr hZ h ha hb hd hγ hr'⟩

end UniversalPresentableFamily

end SSet

end
