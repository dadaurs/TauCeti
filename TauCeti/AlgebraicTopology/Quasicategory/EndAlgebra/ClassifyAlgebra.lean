/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Classification.TopPreserving
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.AlgebraTranspose
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.ClassifyUnder
import TauCeti.AlgebraicTopology.Quasicategory.Localization.LastVertex

/-!
# Classification of families with a map to the endomorphism algebras

Let `C` be a member of the universal family of `κ`-presentably symmetric monoidal quasicategories,
and let `R : CAlg(Pr^L_κ)_{C/} ⟶ CAlg(C)` be the functor `D ↦ End_D(1)`. Let `Z` be a strict family
of `κ`-presentably symmetric monoidal quasicategories on a category `L`, with maps `v_l : C ⟶ Z_l`,
and let `φ_l : v_l A ⟶ 1` be a family of maps of algebras. Then `Z` is classified by a functor
`r : N(L) ⟶ CAlg(Pr^L_κ)_{C/}`, and `φ` gives a transformation `β : A ⟶ R ∘ r`. If `r` and `β` are
already given on a subcategory `L₀` of `L`, compatibly with `φ`, then they can be chosen to extend
the given data.

## Main results

* `SSet.UniversalPresentableFamily.exists_classifyAlgebra`

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
* J. Lurie, *Higher Topos Theory*, §3.3.2.
-/

public section

universe w u

open CategoryTheory Opposite Simplicial TauCeti SSet.InfinityOperad

open scoped Prod

namespace SSet

open QCat MultilinearOperators SimplexIndex
open commAlgebras (toSection toSection_const transpose exists_transpose cls_eq_of_transpose
  arrow_restrict_transpose agreeUpToTarget_map_transpose)
open Functor.weightedNerve (π)
open SectionCategory (act restrict)

section Descent

open MonoidalCategory CartesianMonoidalCategory MapCategory

private lemma arrow_comp_eqToHom {C : Type*} [Category* C] {x y y' : C} (φ : x ⟶ y) (h : y = y') :
    Arrow.mk (φ ≫ eqToHom h) = Arrow.mk φ := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

private lemma arrow_comp_comp_eqToHom {C : Type*} [Category* C] {x y z z' : C} (φ : x ⟶ y)
    (ψ : y ⟶ z) (h : z = z') : Arrow.mk (φ ≫ ψ ≫ eqToHom h) = Arrow.mk (φ ≫ ψ) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

private lemma comp_eq_of_square {C : Type*} [Category* C] {a b c c' d : C} {β : a ⟶ b} {x : b ⟶ c}
    {y : c ⟶ d} {p : b ⟶ c'} {e : c' ⟶ d} {α : a ⟶ c} (hβ : β ≫ x = α) (h : p ≫ e = x ≫ y) :
    α ≫ y = (β ≫ p) ≫ e := by
  rw [← hβ, Category.assoc, Category.assoc, h]

private lemma exists_arrow_eq {C : Type*} [Category* C] {x y x' y' : C} (hx : x = x') (hy : y = y')
    (φ : x' ⟶ y') : ∃ ψ : x ⟶ y, Arrow.mk ψ = Arrow.mk φ := by
  subst hx hy
  exact ⟨φ, rfl⟩

/-- Descent of a homotopy with constant source along localizations. -/
private lemma exists_descent {N N₀ T T₀ P K B : SSet.{u}} [B.Quasicategory] {l : T ⟶ N}
    {l₀ : T₀ ⟶ N₀} {W : Set (T _⦋1⦌)} {W₀ : Set (T₀ _⦋1⦌)} (hl : IsLocalization l W)
    (hl₀ : IsLocalization l₀ W₀) {i : N₀ ⟶ N} {i' : T₀ ⟶ T} (hi : i' ≫ l = l₀ ≫ i) {lK : P ⟶ K}
    {r : N ⟶ K} {r' : T ⟶ P} (hr' : r' ≫ lK = l ≫ r) {j : N₀ ⟶ P} (hr : i ≫ r = j ≫ lK)
    (h : Homotopy (i' ≫ r') (l₀ ≫ j)) (hh : h.h ≫ lK = fst _ _ ≫ (i' ≫ r') ≫ lK) {R : K ⟶ B}
    {R' : P ⟶ B} (ρ : Homotopy R' (lK ≫ R)) {A : B _⦋0⦌} (β : Homotopy (const A) (r' ≫ R'))
    (α : Homotopy (const A) (j ≫ R'))
    (hβ : cls (β.precomp i' : Homotopy (const A) (i' ≫ r' ≫ R')) ≫
      cls (h.postcomp R' : Homotopy (i' ≫ r' ≫ R') (l₀ ≫ j ≫ R')) =
        cls (α.precomp l₀ : Homotopy (const A) (l₀ ≫ j ≫ R'))) :
    ∃ γ : Homotopy (const A) (r ≫ R), cls (γ.precomp i : Homotopy (const A) (i ≫ r ≫ R)) ≫
      eqToHom (congrArg (· ≫ R) hr) = cls α ≫ cls (ρ.precomp j) := by
  have e : r' ≫ lK ≫ R = l ≫ r ≫ R := congrArg (· ≫ R) hr'
  obtain ⟨γ', hγ'⟩ := (bijective_pre_map hl (const A) (r ≫ R)).2
    (cls β ≫ cls (ρ.precomp r') ≫ eqToHom (congrArg of e))
  obtain ⟨γ, rfl⟩ := cls_surjective γ'
  refine ⟨γ, (bijective_pre_map hl₀ (const A) (j ≫ lK ≫ R)).1 (Arrow.mk_injective _ _ ?_)⟩
  have e₀ : (i' ≫ r') ≫ lK ≫ R = (l₀ ≫ j) ≫ lK ≫ R := by
    have h₀ := congrArg (ι₁ ≫ · ≫ R) hh
    simp only [Category.assoc, h.h₁_assoc, ι₁_fst_assoc] at h₀
    simpa only [Category.assoc] using h₀.symm
  have h₁ : cls (h.postcomp (lK ≫ R)) = eqToHom (congrArg of e₀) :=
    cls_eq_eqToHom e₀ _ (by
      rw [Homotopy.postcomp_h, reassoc_of% hh]
      simp only [Category.assoc])
  have h₂ := cls_precomp_comp_cls_postcomp ρ h
  have h₃ : Arrow.mk (cls ((γ.precomp i).precomp l₀)) = Arrow.mk (cls ((γ.precomp l).precomp i')) :=
    arrow_cls_eq (by simp only [comp_const]) (by simp only [reassoc_of% hi]) (by
      simp only [Homotopy.precomp_h]
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hi])
  have h₄ : Arrow.mk (cls (γ.precomp l)) = Arrow.mk (cls β ≫ cls (ρ.precomp r')) :=
    (congrArg Arrow.mk ((pre_map_cls l γ).symm.trans hγ')).trans (arrow_comp_comp_eqToHom _ _ _)
  have h₅ : cls (α.precomp l₀ : Homotopy (const A) (l₀ ≫ j ≫ R')) ≫
      cls ((ρ.precomp j).precomp l₀) = (cls (β.precomp i' : Homotopy (const A) (i' ≫ r' ≫ R')) ≫
        cls ((ρ.precomp r').precomp i')) ≫ eqToHom (congrArg of e₀) :=
    comp_eq_of_square hβ ((congrArg₂ (· ≫ ·) (cls_congr (by simp only [Homotopy.precomp_h,
      comp_whiskerRight, Category.assoc])) h₁.symm).trans (h₂.trans (congrArg (_ ≫ ·)
        (cls_congr (by simp only [Homotopy.precomp_h, comp_whiskerRight, Category.assoc])))))
  have h₆ := (congrArg Arrow.mk (pre_map_cls i' (γ.precomp l))).symm.trans
    (Functor.arrow_map_eq (pre i' B) h₄)
  refine (Functor.arrow_map_eq _ (arrow_comp_eqToHom _ _)).trans ?_
  refine (congrArg Arrow.mk (pre_map_cls l₀ (γ.precomp i))).trans (h₃.trans (h₆.trans ?_))
  refine Eq.trans ?_ (congrArg Arrow.mk (((pre l₀ B).map_comp _ _).trans (congrArg₂ (· ≫ ·)
    (pre_map_cls l₀ α) (pre_map_cls l₀ (ρ.precomp j))))).symm
  refine (congrArg Arrow.mk (((pre i' B).map_comp _ _).trans (congrArg₂ (· ≫ ·)
    (pre_map_cls i' β) (pre_map_cls i' (ρ.precomp r'))))).trans ?_
  exact ((congrArg Arrow.mk h₅).trans (arrow_comp_eqToHom _ _)).symm

/-- The last vertex map is a localization. -/
lemma SimplexIndex.exists_isLocalization_lastVertex (X : SSet.{u}) :
    ∃ W, IsLocalization (lastVertex X) W :=
  ⟨_, (isLocalization_lastVertexMap X).of_iso_preimage
    { hom := nerveMapHetero.{0, u, u} (ULiftHom.up : X.Elementsᵒᵖ ⥤ SimplexIndex X)
      inv := nerveMapHetero.{u, 0, u} (ULiftHom.down : SimplexIndex X ⥤ X.Elementsᵒᵖ)
      hom_inv_id := nerveMapHetero_comp_nerveMapHetero.{0, u, u} _ _
      inv_hom_id := nerveMapHetero_comp_nerveMapHetero.{u, 0, u} _ _ }
    (Iso.refl _) (by rw [Iso.refl_hom, Category.comp_id, lastVertex]; rfl)⟩

private lemma preservesTop_eqToHom_comp {X : SSet.{u}} {J : Type u} [SmallCategory J]
    {P P' Q : J ⥤ SimplexIndex X} (h : P = P') (ν : P' ⟶ Q)
    (hν : ∀ j, TauCeti.SimplexCategory.preservesTop (ν.app j).down.unop.hom.unop) (j : J) :
    TauCeti.SimplexCategory.preservesTop ((eqToHom h ≫ ν).app j).down.unop.hom.unop := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  exact hν j

/-- The comparison maps given by last vertices preserve last vertices. -/
lemma SimplexIndex.preservesTop_lastVertices {X : SSet.{u}} {L L₀ : Type u} [SmallCategory L]
    [SmallCategory L₀] {i₀ : L₀ ⥤ L} {r : nerve L ⟶ X} {j : L₀ ⥤ SimplexIndex X}
    (hr : nerveMap i₀ ≫ r = nerveMap j ≫ lastVertex X) (x : SimplexIndex (nerve L₀)) :
    TauCeti.SimplexCategory.preservesTop ((lastVertices hr).app x).down.unop.hom.unop :=
  preservesTop_eqToHom_comp _ _ (preservesTop_lastVerticesTransformation j) x

end Descent

/-- Two families of maps to units which correspond under a transformation of functors correspond to
transformations which are related by it. -/
private lemma cls_comp_eq_of_agreeUpToTarget {T T' T₀ I : Type u} [SmallCategory T]
    [SmallCategory T'] [SmallCategory T₀] [SmallCategory I] {V : FinPointed.{u} ⥤ SSet.{u}}
    [∀ n, Quasicategory (V.obj n)] {X : FinPointed.{u} × I ⥤ SSet.{u}}
    [∀ l, Quasicategory (X.obj l)] {f : CategoryTheory.Prod.fst _ _ ⋙ V ⟶ X}
    {R : nerve I ⟶ commAlgebras (π V)} {u : SectionCategory X}
    {ε : (SectionCategory.map f).obj (toSection R) ⟶ u}
    (hX : ∀ t, IsSegalDiagram (CategoryTheory.Prod.sectL _ t ⋙ X))
    (hu : IsCoCartesianLift (π X) u.val) (hε : SectionCategory.IsUniversal ε)
    {G : T ⥤ I} {G' : T' ⥤ I} {K : T₀ ⥤ T} {K' : T₀ ⥤ T'} (ν : K ⋙ G ⟶ K' ⋙ G')
    {A : (commAlgebras (π V) : SSet) _⦋0⦌} (β : Homotopy (const A) (nerveMap G ≫ R))
    (α : Homotopy (const A) (nerveMap G' ≫ R))
    {x y : SectionCategory ((𝟭 FinPointed.{u}).prod G ⋙ X)} {φ : x ⟶ y}
    (hφ : AgreeUpToTarget (transpose ε G β) φ)
    {x' y' : SectionCategory ((𝟭 FinPointed.{u}).prod G' ⋙ X)} {φ' : x' ⟶ y'}
    (hφ' : Arrow.mk φ' = Arrow.mk (transpose ε G' α))
    (h : AgreeUpToTarget ((SectionCategory.map (Functor.whiskerRight (NatTrans.prod
      (𝟙 (𝟭 FinPointed.{u})) ν) X)).map ((restrict ((𝟭 _).prod K) _).map φ))
        ((restrict ((𝟭 _).prod K') _).map φ')) :
    MapCategory.cls (β.precomp (nerveMap K) : Homotopy (const A) (nerveMap (K ⋙ G) ≫ R)) ≫
      MapCategory.cls (ν.nerveHomotopy.postcomp R) =
        MapCategory.cls
          (α.precomp (nerveMap K') : Homotopy (const A) (nerveMap (K' ⋙ G') ≫ R)) := by
  let β₀ : Homotopy (const A) (nerveMap (K ⋙ G) ≫ R) := β.precomp (nerveMap K)
  let α₀ : Homotopy (const A) (nerveMap (K' ⋙ G') ≫ R) := α.precomp (nerveMap K')
  obtain ⟨β₁, hβ₁⟩ := MapCategory.cls_surjective
    (MapCategory.cls β₀ ≫ MapCategory.cls (ν.nerveHomotopy.postcomp R))
  have h₂ := agreeUpToTarget_map_transpose hX hu hε ν β₀ β₁ hβ₁.symm
  refine hβ₁.symm.trans (cls_eq_of_transpose (β' := α₀) hX hu hε _ (h₂.symm.trans ?_))
  refine .trans (.of_arrow_eq (Functor.arrow_map_eq _
    (arrow_restrict_transpose G K β).symm)) ?_
  refine .trans ((hφ.map _).map _) (h.trans (.of_arrow_eq ?_))
  exact (Functor.arrow_map_eq _ hφ').trans (arrow_restrict_transpose G' K' α)

/-- A family of maps to units over the simplices of `N(L)` gives a transformation over `L`. -/
private lemma exists_homotopy_of_agreeUpToTarget {L L₀ : Type u} [SmallCategory L]
    [SmallCategory L₀] {K : SSet.{u}} {V : FinPointed.{u} ⥤ SSet.{u}}
    [∀ n, Quasicategory (V.obj n)] {X : FinPointed.{u} × SimplexIndex K ⥤ SSet.{u}}
    [∀ l, Quasicategory (X.obj l)] {f : CategoryTheory.Prod.fst _ _ ⋙ V ⟶ X}
    {R : K ⟶ commAlgebras (π V)} {R' : nerve (SimplexIndex K) ⟶ commAlgebras (π V)}
    (ρ : Homotopy R' (lastVertex _ ≫ R)) {u : SectionCategory X}
    {ε : (SectionCategory.map f).obj (toSection R') ⟶ u}
    (hX : ∀ t, IsSegalDiagram (CategoryTheory.Prod.sectL _ t ⋙ X))
    (hu : IsCoCartesianLift (π X) u.val) (hε : SectionCategory.IsUniversal ε)
    {i₀ : L₀ ⥤ L} {j : L₀ ⥤ SimplexIndex K} {r : nerve L ⟶ K}
    (hr : nerveMap i₀ ≫ r = nerveMap j ≫ lastVertex _)
    {A : (commAlgebras (π V) : SSet) _⦋0⦌} (α : Homotopy (const A) (nerveMap j ≫ R'))
    {x y : SectionCategory ((𝟭 FinPointed.{u}).prod (map r) ⋙ X)}
    (hx : (SectionCategory.map (((𝟭 FinPointed.{u}).prod (map r)).whiskerLeft f)).obj
      (toSection (const A)) = x) (hy : IsCoCartesianLift (π _) y.val) (φ : x ⟶ y)
    {x' y' : SectionCategory ((𝟭 FinPointed.{u}).prod j ⋙ X)} {φ' : x' ⟶ y'}
    (hφ' : Arrow.mk φ' = Arrow.mk (transpose ε j α))
    (h : AgreeUpToTarget ((SectionCategory.map (Functor.whiskerRight (NatTrans.prod
      (𝟙 (𝟭 FinPointed.{u})) (lastVertices hr)) X)).map
        ((restrict ((𝟭 _).prod (map (nerveMap i₀))) _).map φ))
          ((restrict ((𝟭 _).prod (lastObject L₀)) _).map φ')) :
    ∃ β : Homotopy (const A) (r ≫ R),
      MapCategory.cls (β.precomp (nerveMap i₀) : Homotopy (const A) (nerveMap i₀ ≫ r ≫ R)) ≫
        eqToHom (congrArg (· ≫ R) hr) = MapCategory.cls α ≫
          MapCategory.cls (ρ.precomp (nerveMap j)) := by
  obtain ⟨β, hβ⟩ := exists_transpose (Φ := const A) hX hu hε (map r) hx hy φ
  have h₃ := cls_comp_eq_of_agreeUpToTarget hX hu hε (G := map r) (G' := j)
    (K := map (nerveMap i₀)) (K' := lastObject L₀) (lastVertices hr) β α hβ hφ' h
  have h₄ := preservesTop_lastVertices hr
  obtain ⟨W, hW⟩ := exists_isLocalization_lastVertex (nerve L)
  obtain ⟨W₀, hW₀⟩ := exists_isLocalization_lastVertex (nerve L₀)
  rw [← nerveMap_lastObject] at hW₀
  exact exists_descent hW hW₀ (i' := nerveMap (map (nerveMap i₀)))
    ((nerveMap_map_lastVertex _).trans (congrArg (· ≫ _) (nerveMap_lastObject L₀).symm))
    (nerveMap_map_lastVertex r) hr (lastVertices hr).nerveHomotopy
    ((nerveHomotopy_h_comp_lastVertex _ h₄).trans (congrArg (_ ≫ ·)
      (nerveMap_comp_lastVertex_eq _ h₄).symm)) ρ β α h₃

/-- The transformation given by last vertices, on the family of members under `c`. -/
private lemma agreeUpToTarget_lastVerticesMap {κ : Cardinal.{w}} {K : SSet.{w + 1}}
    (S : PresentableFamily κ K) {c : K _⦋0⦌} {L L₀ : Type (w + 1)} [SmallCategory L]
    [SmallCategory L₀] {i₀ : L₀ ⥤ L} {r : nerve L ⟶ (cosliceModel K c : SSet.{w + 1})}
    {j : L₀ ⥤ SimplexIndex (cosliceModel K c : SSet.{w + 1})}
    (hr : nerveMap i₀ ≫ r = nerveMap j ≫ lastVertex _)
    {x y : SectionCategory (coneFamily S.functor (map r ⋙ cone c))} (φ : x ⟶ y)
    {x' y' : SectionCategory (coneFamily S.functor (j ⋙ cone c))} (φ' : x' ⟶ y')
    (h : AgreeUpToTarget ((SectionCategory.map (S.lastVerticesMap hr)).map
      ((restrict ((𝟭 _).prod (map (nerveMap i₀))) _).map φ))
        ((restrict ((𝟭 _).prod (lastObject L₀)) _).map φ')) :
    AgreeUpToTarget ((SectionCategory.map (Functor.whiskerRight (NatTrans.prod
      (𝟙 (𝟭 FinPointed.{w + 1})) (lastVertices hr)) (coneFamily S.functor (cone c)))).map
        ((restrict ((𝟭 _).prod (map (nerveMap i₀)))
          ((𝟭 _).prod (map r) ⋙ coneFamily S.functor (cone c))).map φ))
            ((restrict ((𝟭 _).prod (lastObject L₀))
              ((𝟭 _).prod j ⋙ coneFamily S.functor (cone c))).map φ') := by
  have h₁ : S.lastVerticesMap hr = Functor.whiskerRight (NatTrans.prod
      (𝟙 (𝟭 FinPointed.{w + 1})) (lastVertices hr)) (coneFamily S.functor (cone c)) := rfl
  have h₂ := congrArg (fun m ↦ Arrow.mk ((SectionCategory.map m).map
    ((restrict ((𝟭 _).prod (map (nerveMap i₀))) _).map φ))) h₁
  exact .trans (.of_arrow_eq h₂.symm) h

namespace UniversalPresentableFamily

variable {κ : Cardinal.{w}} {hκ : κ.IsRegular} {hκ' : Cardinal.aleph0 < κ}
  (S : UniversalPresentableFamily hκ hκ')
  {L L₀ : Type (w + 1)} [SmallCategory L] [SmallCategory L₀] {c : S.base _⦋0⦌}

/-- **Classification of families with a map to the endomorphism algebras.** -/
theorem exists_classifyAlgebra
    {R : (cosliceModel S.base c : SSet.{w + 1}) ⟶ commAlgebras (π (S.member c))}
    {R' : nerve (SimplexIndex (cosliceModel S.base c : SSet.{w + 1})) ⟶
      commAlgebras (π (S.member c))}
    (ρ : Homotopy R' (lastVertex _ ≫ R))
    {u : SectionCategory (coneFamily S.family.functor (cone c))}
    {ε : (SectionCategory.map (coneMap S.family.functor (coneVertex c))).obj (toSection R') ⟶ u}
    (hu : IsCoCartesianLift (π _) u.val) (hε : SectionCategory.IsUniversal ε)
    (i₀ : L₀ ⥤ L) [Mono (nerveMap (WithInitial.map i₀))]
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
    (h : coneMap S.family.functor (coneVertices j) ≫ θ.hom = ((𝟭 _).prod i₀).whiskerLeft v)
    {A : (commAlgebras (π (S.member c)) : SSet) _⦋0⦌} {a : SectionCategory (S.member c)}
    (hA : (ihomOver.obj₀Equiv A.val).val = a.val) {z : SectionCategory Z}
    (hz : IsCoCartesianLift (π Z) z.val)
    (φ : (act.{w + 1} (CategoryTheory.Prod.fst _ _) v).obj a ⟶ z)
    (α : Homotopy (const A) (nerveMap j ≫ R'))
    (hα : AgreeUpToTarget ((SectionCategory.map θ.hom).map (transpose ε j α))
      ((restrict ((𝟭 _).prod i₀) Z).map φ)) :
    ∃ (r : nerve L ⟶ (cosliceModel S.base c : SSet.{w + 1}))
      (hr : nerveMap i₀ ≫ r = nerveMap j ≫ lastVertex _),
      (∃ (P : FinPointed.{w + 1} × SimplexIndex (nerve L) ⥤ SSet.{w + 1})
        (a : P ⟶ coneFamily S.family.functor (map r ⋙ cone c))
        (b : P ⟶ (𝟭 _).prod (lastObject L) ⋙ Z),
          IsLevelwiseEquivalence a ∧ IsLevelwiseEquivalence b) ∧
      ∃ β : Homotopy (const A) (r ≫ R),
        MapCategory.cls (β.precomp (nerveMap i₀) : Homotopy (const A) (nerveMap i₀ ≫ r ≫ R)) ≫
          eqToHom (congrArg (· ≫ R) hr) = MapCategory.cls α ≫
            MapCategory.cls (ρ.precomp (nerveMap j)) := by
  obtain ⟨r, hr, hP, hφ⟩ := S.exists_classifyUnder i₀ j hZ hZs hZp hZm hZκ hv hvκ h
  refine ⟨r, hr, hP, ?_⟩
  obtain ⟨x, φ', hx, hφ'⟩ := hφ hz φ
  have hX : ∀ t, IsSegalDiagram (CategoryTheory.Prod.sectL _ t ⋙
      coneFamily S.family.functor (cone c)) :=
    isSegalDiagram_coneFamily S.family.isSegalDiagram (cone c)
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : (act.{w + 1} (CategoryTheory.Prod.fst _ _)
      (coneMap S.family.functor (coneVertices j))).obj a ⟶
        (restrict ((𝟭 _).prod j) (coneFamily S.family.functor (cone c))).obj u,
        Arrow.mk φ₀ = Arrow.mk (transpose ε j α) :=
    exists_arrow_eq (congrArg (SectionCategory.map (((𝟭 _).prod j).whiskerLeft
      (coneMap S.family.functor (coneVertex c)))).obj (toSection_const a A hA).symm) rfl _
  have h₇ := (congrArg (SectionCategory.map (((𝟭 _).prod (map r)).whiskerLeft
      (coneMap S.family.functor (coneVertex c)))).obj (toSection_const a A hA))
  have h₈ := hφ' φ₀ (.trans (.of_arrow_eq (Functor.arrow_map_eq _ hφ₀)) hα)
  exact exists_homotopy_of_agreeUpToTarget (X := coneFamily S.family.functor (cone c)) ρ hX hu hε hr
    α h₇ hx φ' hφ₀ (agreeUpToTarget_lastVerticesMap S.family hr φ' φ₀ h₈)

end UniversalPresentableFamily

end SSet

end
