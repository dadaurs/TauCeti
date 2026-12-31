/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.ClassifyAlgebra
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.SpanPresentable
import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.ConeConservative
import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.SpanSection
import TauCeti.AlgebraicTopology.Quasicategory.LeftFibration.UndercategoryModel

/-!
# Transformations given by spans

Let `S` be the universal family of `κ`-presentable symmetric monoidal quasicategories, let `c` be a
vertex of its base with member `V`, and let `R` be a functor from the coslice under `c` to the
commutative algebras of `V`, for example the functor `D ↦ End_D(1)`. Consider a family `X` of
objects under `c`, indexed by `T`, together with a transformation `α` from a commutative algebra `A`
to `R X`. A span `X t₀ ← P → X` of families under `V`, whose first leg is an equivalence and which
is compatible with the maps of algebras corresponding to `α t₀` and `α`, gives a transformation
from the constant functor `X t₀` to `X` in the coslice under `c`, compatible with `α`.

This is used to show that `Mod_A(C)`, together with the map from `A` to the endomorphisms of its
unit, is initial.

## Main results

* `SSet.UniversalPresentableFamily.exists_transformation_of_span`

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
-/

public section

universe u w

open CategoryTheory Limits Opposite Simplicial TauCeti CartesianMonoidalCategory
  MonoidalCategory SSet.InfinityOperad

open scoped Prod

namespace SSet

open QCat MultilinearOperators SimplexIndex
open commAlgebras (toSection toSection_const transpose exists_transpose cls_eq_of_transpose
  arrow_restrict_transpose)
open Functor.weightedNerve (π)
open SectionCategory (act restrict)

section

variable {C D : Type*} [Category* C] [Category* D]

/-- The functor given by adjoining initial objects is injective on objects if `F` is. -/
lemma withInitial_map_obj_injective {F : C ⥤ D} (hF : Function.Injective F.obj) :
    Function.Injective (WithInitial.map F).obj := by
  rintro (x | _) (y | _) h
  · exact congrArg WithInitial.of (hF (WithInitial.of.inj h))
  · cases h
  · cases h
  · rfl

/-- The functor given by adjoining initial objects is faithful if `F` is. -/
instance faithful_withInitial_map (F : C ⥤ D) [F.Faithful] : (WithInitial.map F).Faithful where
  map_injective {x y} f g h := by
    match x, y with
    | .of _, .of _ => exact F.map_injective h
    | .star, .of _ => exact Subsingleton.elim (α := PUnit) f g
    | .star, .star => exact Subsingleton.elim (α := PUnit) f g
    | .of _, .star => exact f.elim

end

namespace spanFamily

variable {T : Type u} [SmallCategory T]

private lemma legs_obj_injective : Function.Injective (legs T).obj := by
  rintro (x | x) (y | y) h
  · exact congrArg Sum.inl (congrArg Prod.fst h)
  · cases congrArg (fun z ↦ (show ULift.{u} WalkingSpan from z.2).down) h
  · cases congrArg (fun z ↦ (show ULift.{u} WalkingSpan from z.2).down) h
  · exact congrArg Sum.inr (congrArg Prod.fst h)

private instance faithful_legs : (legs T).Faithful where
  map_injective {x y} f g h := by
    match x, y with
    | .inl x, .inl y => exact ULift.ext (congrArg Prod.fst h)
    | .inr x, .inr y => exact ULift.ext (congrArg Prod.fst h)
    | .inl x, .inr y => exact f.elim
    | .inr x, .inl y => exact f.elim

/-- The nerve of the inclusion of the legs of a span under an initial object is a monomorphism. -/
instance mono_nerveMap_withInitial_map_legs : Mono (nerveMap (WithInitial.map (legs T))) :=
  Functor.mono_nerveMap _ (withInitial_map_obj_injective legs_obj_injective)

end spanFamily

section

open MapCategory

private lemma cls_precomp_eq_comp {Z X Y : SSet.{u}} (i : Z ⟶ X) {f g h : X ⟶ Y}
    {ζ : Homotopy f h} {a : Homotopy f g} {b : Homotopy g h} (e : cls ζ = cls a ≫ cls b)
    {a' : Homotopy (i ≫ f) (i ≫ g)} {b' : Homotopy (i ≫ g) (i ≫ h)}
    (ha : cls (a.precomp i) = cls a') (hb : (b.precomp i).h = b'.h) :
    cls (ζ.precomp i) = cls a' ≫ cls b' := by
  refine (pre_map_cls i ζ).symm.trans ((congrArg (pre i Y).map e).trans ?_)
  refine (CategoryTheory.Functor.map_comp _ _ _).trans ?_
  exact congrArg₂ (· ≫ ·) ((pre_map_cls i a).trans ha) ((pre_map_cls i b).trans (cls_congr hb))

/-- **Transformations given by spans.** Let `β` be a transformation from a constant functor to the
composite of `r` and `R`, and let `i₁ ← z → i₂` be a span of maps such that `r` sends the
components of the first leg to equivalences. Then there is a transformation from `r i₁` to `r i₂`
whose image under `R` is compatible with the restrictions of `β`. -/
private lemma exists_homotopy_of_span {N K₀ K Y B : SSet.{u}} [Y.Quasicategory]
    {i : K₀ ⟶ K} {e₁ e₂ : N ⟶ K₀} {z : N ⟶ K} (h₁ : Homotopy z (e₁ ≫ i))
    (h₂ : Homotopy z (e₂ ≫ i)) {r : K ⟶ Y} {R : Y ⟶ B} {σ : K₀ ⟶ Y} (hr : i ≫ r = σ)
    (h : ∀ x, ((h₁.postcomp r).component x).IsEquivalence) {A : B _⦋0⦌}
    (β : Homotopy (const A) (r ≫ R)) (ζ : Homotopy (const A) (σ ≫ R))
    (hβ : cls (β.precomp i : Homotopy (const A) (i ≫ r ≫ R)) ≫
      eqToHom (congrArg (· ≫ R) hr) = cls ζ) :
    ∃ t : Homotopy (e₁ ≫ σ) (e₂ ≫ σ),
      cls (ζ.precomp e₁ : Homotopy (const A) ((e₁ ≫ σ) ≫ R)) ≫ cls (t.postcomp R) =
        cls (ζ.precomp e₂ : Homotopy (const A) ((e₂ ≫ σ) ≫ R)) := by
  subst hr
  rw [eqToHom_refl, Category.comp_id] at hβ
  have hi := (isIso_cls_iff _).2 h
  obtain ⟨t, ht⟩ := cls_surjective (inv (cls (h₁.postcomp r)) ≫ cls (h₂.postcomp r))
  have key {e : N ⟶ K₀} (h' : Homotopy z (e ≫ i)) :
      cls (β.precomp z : Homotopy (const A) (z ≫ r ≫ R)) ≫ (post N R).map (cls (h'.postcomp r)) =
        cls (ζ.precomp e : Homotopy (const A) ((e ≫ i ≫ r) ≫ R)) := by
    have h₃ := cls_precomp_comp_cls_postcomp β h'
    have h₄ : cls (h'.postcomp (const A : K ⟶ B)) = eqToHom rfl :=
      cls_eq_eqToHom rfl _ (by rw [Homotopy.postcomp_h, comp_const, comp_const]; rfl)
    have h₅ : cls (β.precomp (e ≫ i) : Homotopy (const A) (e ≫ i ≫ r ≫ R)) =
        cls (ζ.precomp e : Homotopy (const A) ((e ≫ i ≫ r) ≫ R)) := by
      refine Eq.trans ?_ ((pre_map_cls e _).symm.trans ((congrArg (pre e B).map hβ).trans
        (pre_map_cls e ζ)))
      exact cls_congr (by simp only [Homotopy.precomp_h, comp_whiskerRight, Category.assoc])
    refine (congrArg (cls (β.precomp z : Homotopy (const A) (z ≫ r ≫ R)) ≫ ·)
      ((post_map_cls R _).trans (cls_congr (by simp only [Homotopy.postcomp_h,
        Category.assoc])))).trans (h₃.trans ?_)
    refine (congrArg (· ≫ _) h₄).trans (Eq.trans ?_ h₅)
    exact Category.id_comp _
  refine ⟨t, ?_⟩
  have h₆ : (post N R).map (cls (h₁.postcomp r)) ≫ (post N R).map (cls t) =
      (post N R).map (cls (h₂.postcomp r)) := by
    rw [← CategoryTheory.Functor.map_comp, ht, IsIso.hom_inv_id_assoc]
  refine (congrArg₂ (· ≫ ·) (key h₁).symm (post_map_cls R t).symm).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₆).trans (key h₂))

end

/-- A map from the nerve of a category sends the components of a natural transformation to
equivalences if it inverts the morphisms given by the transformation. -/
private lemma isEquivalence_component_nerveHomotopy {I J : Type u} [SmallCategory I]
    [SmallCategory J] {F G : I ⥤ J} (ν : F ⟶ G) {Y : SSet.{u}} (r : nerve J ⟶ Y)
    (h : ∀ i, ((nerve.edgeMk (ν.app i)).map r).IsEquivalence) (x : (nerve I) _⦋0⦌) :
    ((ν.nerveHomotopy.postcomp r).component x).IsEquivalence := by
  obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective x
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (h i)
  refine Eq.trans ?_ (congrArg Edge.edge (Homotopy.component_postcomp _ r _)).symm
  refine (Edge.map_edge _ _).trans (Eq.trans (congrArg (r.app _) ?_) (Edge.map_edge _ _).symm)
  refine (NatTrans.nerveHomotopy_h_app_verticalEdge ν i).symm.trans
    (Eq.trans ?_ (Homotopy.component_edge _ _).symm)
  exact ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (yonedaEquiv_lift_const_id _))).symm

/-- The transition functors of a family which preserves compact objects preserve compact objects. -/
lemma PresentableFamily.PreservesCompactObjects.isCardinalCompact_transition {κ : Cardinal.{w}}
    {K : SSet.{w + 1}} {S : PresentableFamily κ K} (hS : S.PreservesCompactObjects)
    {t t' : SimplexIndex K} (f : t ⟶ t') (x : (S.functor.obj (.mk 1, t)) _⦋0⦌)
    (hx : IsCardinalCompact x κ) :
    IsCardinalCompact ((monoidFamily.transition S.functor f).app _ x) κ := by
  have hρ : FinPointed.ρ (n := .mk.{w + 1} 1) 0 = 𝟙 _ := FinPointed.hom_ext fun i ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · exact (FinPointed.ρ _).map_zero
    · obtain rfl := Subsingleton.elim i 0
      exact FinPointed.ρ_toFun_self _
  have h (t) : S.functor.map (FinPointed.ρ (n := .mk.{w + 1} 1) 0 ×ₘ 𝟙 t) = 𝟙 _ := by
    rw [hρ]
    exact S.functor.map_id _
  have h₀ (i : Fin 1) : IsCardinalCompact ((S.functor.map
      (FinPointed.ρ (n := .mk.{w + 1} 1) i ×ₘ 𝟙 t)).app _ x) κ := by
    obtain rfl := Subsingleton.elim i 0
    exact (congrArg (fun f ↦ IsCardinalCompact (f.app (op ⦋0⦌) x) κ) (h t)).mpr hx
  have h₁ := hS (𝟙 (FinPointed.mk.{w + 1} 1) ×ₘ f) x h₀ (0 : Fin 1)
  exact (congrArg (fun g ↦ IsCardinalCompact ((monoidFamily.transition S.functor f ≫ g).app
    (op ⦋0⦌) x) κ) (h t')).mp h₁

namespace UniversalPresentableFamily

variable {κ : Cardinal.{w}} {hκ : κ.IsRegular} {hκ' : Cardinal.aleph0 < κ}
  (S : UniversalPresentableFamily hκ hκ') {c : S.base _⦋0⦌} {E : SSet.{w + 1}}

/-- The classification of the span of families `X t₀ ← P → X`. -/
private lemma exists_classifySpan
    {R : (cosliceModel S.base c : SSet.{w + 1}) ⟶ commAlgebras (π (S.member c))}
    {R' : nerve (SimplexIndex (cosliceModel S.base c : SSet.{w + 1})) ⟶
      commAlgebras (π (S.member c))}
    (ρ : Homotopy R' (lastVertex _ ≫ R))
    {u : SectionCategory (coneFamily S.family.functor (cone c))}
    {ε : (SectionCategory.map (coneMap S.family.functor (coneVertex c))).obj (toSection R') ⟶ u}
    (hu : IsCoCartesianLift (π _) u.val) (hε : SectionCategory.IsUniversal ε)
    (k : SimplexIndex E ⥤ SimplexIndex (cosliceModel S.base c : SSet.{w + 1}))
    (t₀ : SimplexIndex E) {P : FinPointed.{w + 1} × SimplexIndex E ⥤ SSet.{w + 1}}
    {v : CategoryTheory.Prod.fst _ _ ⋙ S.member c ⟶ P}
    {p : P ⟶ CategoryTheory.Prod.fst _ _ ⋙
      monoidFamily.member (coneFamily S.family.functor (k ⋙ cone c)) t₀}
    {g : P ⟶ coneFamily S.family.functor (k ⋙ cone c)} (hp : IsLevelwiseEquivalence p)
    {m : S.member c ⟶ monoidFamily.member (coneFamily S.family.functor (k ⋙ cone c)) t₀}
    (hm : ∀ n, m.app n = (coneMap S.family.functor (coneVertices k)).app (n, t₀))
    (hvp : v ≫ p = (CategoryTheory.Prod.fst _ (SimplexIndex E)).whiskerLeft m)
    (hvg : v ≫ g = coneMap S.family.functor (coneVertices k))
    (hg : ∀ t, PreservesColimitsOfShapes smallShape.{w, w + 1} (g.app (.mk 1, t)))
    (hgκ : ∀ t (x : (P.obj (.mk 1, t)) _⦋0⦌), IsCardinalCompact x κ →
      IsCardinalCompact ((g.app (.mk 1, t)).app _ x) κ)
    {A : (commAlgebras (π (S.member c)) : SSet) _⦋0⦌} {a : SectionCategory (S.member c)}
    (hA : (ihomOver.obj₀Equiv A.val).val = a.val) {d : SectionCategory P}
    (hd : IsCoCartesianLift (π P) d.val)
    (ψ : (act.{w + 1} (CategoryTheory.Prod.fst _ _) v).obj a ⟶ d) :
    ∃ (r : nerve (SimplexIndex E × SpanCategory.{w + 1}) ⟶ (cosliceModel S.base c : SSet.{w + 1}))
      (hr : nerveMap (spanFamily.legs _) ≫ r = nerveMap (spanFamily.fold t₀ ⋙ k) ≫ lastVertex _)
      (α : Homotopy (const A) (nerveMap (spanFamily.fold t₀ ⋙ k) ≫ R'))
      (β : Homotopy (const A) (r ≫ R)),
      (∀ t, ((nerve.edgeMk (𝟙 t ×ₘ SpanCategory.homMk.{w + 1} WalkingSpan.Hom.fst)).map
        r).IsEquivalence) ∧
      AgreeUpToTarget ((restrict ((𝟭 FinPointed.{w + 1}).prod (Sum.inl_ _ _)) _).map
        (transpose ε (spanFamily.fold t₀ ⋙ k) α)) ((SectionCategory.map p).map ψ) ∧
      AgreeUpToTarget ((restrict ((𝟭 FinPointed.{w + 1}).prod (Sum.inr_ _ _)) _).map
        (transpose ε (spanFamily.fold t₀ ⋙ k) α)) ((SectionCategory.map g).map ψ) ∧
      MapCategory.cls (β.precomp (nerveMap (spanFamily.legs _)) :
        Homotopy (const A) (nerveMap (spanFamily.legs _) ≫ r ≫ R)) ≫
          eqToHom (congrArg (· ≫ R) hr) = MapCategory.cls α ≫
            MapCategory.cls (ρ.precomp (nerveMap (spanFamily.fold t₀ ⋙ k))) := by
  have hP := hp.1
  have hZ := spanFamily.quasicategory p g inferInstance inferInstance
  obtain ⟨z, hz, φ, x, hx, φ', hφ, h₁, h₂⟩ := spanFamily.exists_section p g hm hvp hvg hd ψ
  have hX : ∀ t, IsSegalDiagram (CategoryTheory.Prod.sectL _ t ⋙
      coneFamily S.family.functor (cone c)) :=
    isSegalDiagram_coneFamily S.family.isSegalDiagram (cone c)
  obtain ⟨α, hα⟩ := exists_transpose hX hu hε (spanFamily.fold t₀ ⋙ k) (Φ := const A)
    (congrArg (SectionCategory.map (((𝟭 _).prod (spanFamily.fold t₀ ⋙ k)).whiskerLeft
      (coneMap S.family.functor (coneVertex c)))).obj (toSection_const a A hA)) hx φ'
  have hS := S.preservesCompactObjects
  have hf (t) : PreservesColimitsOfShapes smallShape.{w, w + 1}
      ((coneMap S.family.functor (coneVertices k)).app (.mk 1, t)) :=
    S.family.isMultilinearFamily.preservesColimitsOfShapes ((coneVertices k).app t)
  have hfκ (t) (x : ((S.member c).obj (.mk 1)) _⦋0⦌) (hx : IsCardinalCompact x κ) :
      IsCardinalCompact (((coneMap S.family.functor (coneVertices k)).app (.mk 1, t)).app _ x) κ :=
    hS.isCardinalCompact_transition ((coneVertices k).app t) x hx
  have hvp' (t) : v.app (.mk 1, t) ≫ p.app (.mk 1, t) =
      (coneMap S.family.functor (coneVertices k)).app (.mk 1, t₀) :=
    (congrArg (fun f ↦ f.app (.mk 1, t)) hvp).trans (hm _)
  have hv (t) : PreservesColimitsOfShapes smallShape.{w, w + 1} (v.app (.mk 1, t)) :=
    .of_comp_right (Y := ⟨P.obj (.mk 1, t), inferInstance⟩) (Z := ⟨_, hp.2.1 (.mk 1, t)⟩)
      (hp.2.2 (.mk 1, t)) ((congrArg (PreservesColimitsOfShapes _) (hvp' t)).mpr (hf t₀))
  have hvκ (t) (x : ((S.member c).obj (.mk 1)) _⦋0⦌) (hx : IsCardinalCompact x κ) :
      IsCardinalCompact ((v.app (.mk 1, t)).app _ x) κ :=
    ((hp.2.2 (.mk 1, t)).isCardinalCompact_iff _ κ).1
      ((congrArg (fun f ↦ IsCardinalCompact (f.app (op ⦋0⦌) x) κ) (hvp' t)).mpr (hfκ t₀ x hx))
  obtain ⟨r, hr, hr', β, hβ⟩ := S.exists_classifyAlgebra ρ hu hε
    (spanFamily.legs _) (spanFamily.fold t₀ ⋙ k) hZ (spanFamily.isSegalDiagram_member g hp)
    (spanFamily.presentable g hp) (spanFamily.isMultilinearFamily g hp hg)
    (spanFamily.preservesCompactTuples g hS hp hgκ)
    (v := ((𝟭 _).prod (CategoryTheory.Prod.fst _ SpanCategory.{w + 1})).whiskerLeft v ≫
      spanFamily.fromApex p g)
    (fun l ↦ match l with
      | (t, ⟨none⟩) => hv t
      | (t, ⟨some .left⟩) => (hv t).comp ((hp.2.2 (.mk 1, t)).preservesColimitsOfShapes _)
      | (t, ⟨some .right⟩) => (hv t).comp (hg t))
    (fun l x hx ↦ match l with
      | (t, ⟨none⟩) => hvκ t x hx
      | (t, ⟨some .left⟩) => ((hp.2.2 (.mk 1, t)).isCardinalCompact_iff _ κ).2 (hvκ t x hx)
      | (t, ⟨some .right⟩) => hgκ t _ (hvκ t x hx)) (θ := spanFamily.legsIso p g)
    (spanFamily.whiskerLeft_legs p g (hvp.trans (by
      ext1
      ext1 l
      exact hm l.1)) hvg) hA hz φ α ((hα.map _).trans hφ)
  obtain ⟨Q, a', b', ha', hb'⟩ := hr'.exists_span
  refine ⟨r, hr, α, β, fun t ↦ ?_, (hα.map _).trans (.of_arrow_eq h₁),
    (hα.map _).trans (.of_arrow_eq h₂), hβ⟩
  refine S.isEquivalence_map_of_coneFamily hZ ha' hb' _ ?_
  refine (congrArg IsCategoricalEquivalence (ObjectProperty.hom_ext _ ?_)).mpr (hp.2.2 (.mk 1, t))
  exact (congrArg (p.app (.mk 1, t) ≫ ·)
    ((coneFamily S.family.functor (k ⋙ cone c)).map_id (.mk 1, t₀))).trans (Category.comp_id _)

/-- **Transformations given by spans.** Let `X` be the family of objects under `c` given by `k`, and
let `α` be a transformation from `A` to the endomorphism algebras of `X`. A span `X t₀ ← P → X` of
families under the member at `c`, whose first leg is an equivalence, together with a map of
algebras in `P` which is sent to the maps of algebras corresponding to `α t₀` and `α`, gives a
transformation from the constant functor with value `X t₀` to `X`, compatible with `α`. -/
theorem exists_transformation_of_span
    {R : (cosliceModel S.base c : SSet.{w + 1}) ⟶ commAlgebras (π (S.member c))}
    {R' : nerve (SimplexIndex (cosliceModel S.base c : SSet.{w + 1})) ⟶
      commAlgebras (π (S.member c))}
    (ρ : Homotopy R' (lastVertex _ ≫ R))
    {u : SectionCategory (coneFamily S.family.functor (cone c))}
    {ε : (SectionCategory.map (coneMap S.family.functor (coneVertex c))).obj (toSection R') ⟶ u}
    (hu : IsCoCartesianLift (π _) u.val) (hε : SectionCategory.IsUniversal ε)
    (k : SimplexIndex E ⥤ SimplexIndex (cosliceModel S.base c : SSet.{w + 1}))
    (t₀ : SimplexIndex E) {P : FinPointed.{w + 1} × SimplexIndex E ⥤ SSet.{w + 1}}
    {v : CategoryTheory.Prod.fst _ _ ⋙ S.member c ⟶ P}
    {p : P ⟶ CategoryTheory.Prod.fst _ _ ⋙
      monoidFamily.member (coneFamily S.family.functor (k ⋙ cone c)) t₀}
    {g : P ⟶ coneFamily S.family.functor (k ⋙ cone c)} (hp : IsLevelwiseEquivalence p)
    {m : S.member c ⟶ monoidFamily.member (coneFamily S.family.functor (k ⋙ cone c)) t₀}
    (hm : ∀ n, m.app n = (coneMap S.family.functor (coneVertices k)).app (n, t₀))
    (hvp : v ≫ p = (CategoryTheory.Prod.fst _ (SimplexIndex E)).whiskerLeft m)
    (hvg : v ≫ g = coneMap S.family.functor (coneVertices k))
    (hg : ∀ t, PreservesColimitsOfShapes smallShape.{w, w + 1} (g.app (.mk 1, t)))
    (hgκ : ∀ t (x : (P.obj (.mk 1, t)) _⦋0⦌), IsCardinalCompact x κ →
      IsCardinalCompact ((g.app (.mk 1, t)).app _ x) κ)
    {A : (commAlgebras (π (S.member c)) : SSet) _⦋0⦌} {a : SectionCategory (S.member c)}
    (hA : (ihomOver.obj₀Equiv A.val).val = a.val) {d : SectionCategory P}
    (hd : IsCoCartesianLift (π P) d.val)
    (ψ : (act.{w + 1} (CategoryTheory.Prod.fst _ _) v).obj a ⟶ d)
    (α : Homotopy (const A) (nerveMap k ≫ R'))
    (hp' : AgreeUpToTarget ((SectionCategory.map p).map ψ) ((restrict ((𝟭 FinPointed.{w + 1}).prod
      ((Functor.const (SimplexIndex E)).obj t₀)) _).map (transpose ε k α)))
    (hg' : AgreeUpToTarget ((SectionCategory.map g).map ψ) (transpose ε k α)) :
    ∃ t : Homotopy (nerveMap ((Functor.const (SimplexIndex E)).obj t₀ ⋙ k) ≫ lastVertex _)
        (nerveMap k ≫ lastVertex _),
      (MapCategory.cls (α.precomp (nerveMap ((Functor.const (SimplexIndex E)).obj t₀)) :
        Homotopy (const A) (nerveMap ((Functor.const (SimplexIndex E)).obj t₀ ⋙ k) ≫ R')) ≫
          MapCategory.cls (ρ.precomp (nerveMap ((Functor.const (SimplexIndex E)).obj t₀ ⋙ k)))) ≫
            MapCategory.cls (t.postcomp R) =
              MapCategory.cls α ≫ MapCategory.cls (ρ.precomp (nerveMap k)) := by
  obtain ⟨r, hr, α', β, h, h₁, h₂, hβ⟩ := S.exists_classifySpan ρ hu hε k t₀ hp hm hvp hvg hg hgκ
    hA hd ψ
  have hX : ∀ t, IsSegalDiagram (CategoryTheory.Prod.sectL _ t ⋙
      coneFamily S.family.functor (cone c)) :=
    isSegalDiagram_coneFamily S.family.isSegalDiagram (cone c)
  have a₁ := arrow_restrict_transpose (ε := ε) (spanFamily.fold t₀ ⋙ k) (Sum.inl_ _ _) α'
  have a₂ := arrow_restrict_transpose (ε := ε) (spanFamily.fold t₀ ⋙ k) (Sum.inr_ _ _) α'
  have a₃ := arrow_restrict_transpose (ε := ε) k ((Functor.const (SimplexIndex E)).obj t₀) α
  have hl : MapCategory.cls (α'.precomp (nerveMap (Sum.inl_ _ _)) : Homotopy (const A)
      (nerveMap ((Functor.const (SimplexIndex E)).obj t₀ ⋙ k) ≫ R')) =
        MapCategory.cls (α.precomp (nerveMap ((Functor.const (SimplexIndex E)).obj t₀))) :=
    cls_eq_of_transpose hX hu hε ((Functor.const (SimplexIndex E)).obj t₀ ⋙ k)
      (.trans (.of_arrow_eq a₁.symm) (h₁.trans (hp'.trans (.of_arrow_eq a₃))))
  have hr' : MapCategory.cls (α'.precomp (nerveMap (Sum.inr_ _ _)) : Homotopy (const A)
      (nerveMap k ≫ R')) = MapCategory.cls α :=
    cls_eq_of_transpose hX hu hε k
      (.trans (.of_arrow_eq a₂.symm) (h₂.trans hg'))
  obtain ⟨ζ, hζ⟩ := MapCategory.cls_surjective (MapCategory.cls α' ≫
    MapCategory.cls (ρ.precomp (nerveMap (spanFamily.fold t₀ ⋙ k))))
  let ν (a : WalkingSpan) : CategoryTheory.Prod.sectL (SimplexIndex E)
      (SpanCategory.mk.{w + 1} .zero) ⟶ CategoryTheory.Prod.sectL _ (SpanCategory.mk a) :=
    { app t := 𝟙 t ×ₘ SpanCategory.homMk (SpanCategory.fromZero a)
      naturality _ _ f := Prod.ext ((Category.comp_id f).trans (Category.id_comp f).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm) }
  let i₁ := Sum.inl_.{w + 1, w + 1, w + 1, w + 1} (SimplexIndex E) (SimplexIndex E)
  let i₂ := Sum.inr_.{w + 1, w + 1, w + 1, w + 1} (SimplexIndex E) (SimplexIndex E)
  obtain ⟨t, ht⟩ := exists_homotopy_of_span.{w + 1} (e₁ := nerveMap i₁)
    (e₂ := nerveMap i₂) (ν .left).nerveHomotopy (ν .right).nerveHomotopy hr
      (isEquivalence_component_nerveHomotopy (ν .left) r h) β ζ (hβ.trans hζ.symm)
  have hρ (i : SimplexIndex E ⥤ SimplexIndex E ⊕ SimplexIndex E) :
      ((ρ.precomp (nerveMap (spanFamily.fold t₀ ⋙ k))).precomp (nerveMap i)).h =
        (ρ.precomp (nerveMap (i ⋙ spanFamily.fold t₀ ⋙ k))).h := by
    simp only [Homotopy.precomp_h]
    exact (comp_whiskerRight_assoc _ _ _ _).symm
  refine ⟨t, (congrArg (· ≫ MapCategory.cls (t.postcomp R)) ?_).trans (ht.trans ?_)⟩
  · exact (cls_precomp_eq_comp (nerveMap i₁) hζ hl (hρ i₁)).symm
  · exact cls_precomp_eq_comp (nerveMap i₂) hζ hr' (hρ i₂)

end UniversalPresentableFamily

end SSet

end
