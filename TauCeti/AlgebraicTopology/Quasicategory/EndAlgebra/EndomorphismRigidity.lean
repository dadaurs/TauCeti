/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.InitialObject
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.RigidityProperty
import TauCeti.AlgebraicTopology.Quasicategory.Classification.DiagramFamily
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FiberwiseRealizations
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.SegalAdjoint
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.StrictColimits
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Invariance
import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.ConeConservative
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeUniqueness

/-!
# Endomorphisms of objects of the undercategory of the endomorphism functor

Let `V` be a member of the universal family of presentably symmetric monoidal `∞`-categories, let
`R` be the endomorphism functor on the objects `x` under `V`, and let `A` be a commutative algebra
in `V`. An object of the undercategory of `R` at `A` is an object `x` under `V` with a map from `A`
to the endomorphism algebra of the unit of `x`, equivalently with a map `φ` from the image of `A`
in `x` to the unit. If `φ` is rigid, then every endomorphism of this object is an equivalence: its
underlying symmetric monoidal functor commutes with the functors from `V` and with `φ`, hence is an
equivalence, and equivalences are detected on underlying functors.

## Main statements

* `SSet.commAlgebras.agreeUpToTarget_map_restrict_transpose`: the maps to the units which correspond
  to a transformation to the endomorphism algebras are compatible with the transition functors.
* `CategoryTheory.Functor.weightedNerve.HasStrictColimits.preservesFiberwiseRealizations`: a strict
  transformation which preserves realizations levelwise induces a functor which preserves fibrewise
  realizations.
* `SSet.UniversalPresentableFamily.isEquivalence_of_isRigid`: endomorphisms of a rigid object are
  equivalences.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11
* J. Lurie, *Higher Algebra*, §4.8.5
-/

public section

universe u w

open CategoryTheory Limits Opposite Simplicial TauCeti CartesianMonoidalCategory
  MonoidalCategory SSet.InfinityOperad

open scoped Prod

namespace SSet

open QCat MultilinearOperators SimplexIndex HomotopyCategory
open MapCategory (cls)
open commAlgebras (toSection transpose arrow_restrict_transpose agreeUpToTarget_map_transpose)
open Functor.weightedNerve
open SectionCategory (restrict)

section

variable {J T : Type u} [SmallCategory J] [SmallCategory T]
  {V : FinPointed.{u} ⥤ SSet.{u}} [∀ n, Quasicategory (V.obj n)]
  {X : FinPointed.{u} × J ⥤ SSet.{u}} [∀ l, Quasicategory (X.obj l)]
  {f : CategoryTheory.Prod.fst FinPointed.{u} J ⋙ V ⟶ X} {R : nerve J ⟶ commAlgebras (π V)}
  {u : SectionCategory X} {ε : (SectionCategory.map f).obj (toSection R) ⟶ u}

omit [∀ n, Quasicategory (V.obj n)] in
/-- The naturality of the values of a transformation. -/
private lemma cls_precomp_const_comp {A : (commAlgebras (π V) : SSet) _⦋0⦌} (k : T ⥤ J)
    (α : Homotopy (const A) (nerveMap k ≫ R)) {t t' : T} (j : t ⟶ t') :
    cls (α.precomp (nerveMap ((Functor.const T).obj t)) :
      Homotopy (const A) (nerveMap ((Functor.const T).obj t ⋙ k) ≫ R)) ≫
        cls ((Functor.whiskerRight ((Functor.const T).map j) k).nerveHomotopy.postcomp R) =
      cls (α.precomp (nerveMap ((Functor.const T).obj t')) :
        Homotopy (const A) (nerveMap ((Functor.const T).obj t' ⋙ k) ≫ R)) := by
  have h := MapCategory.cls_precomp_comp_cls_postcomp α ((Functor.const T).map j).nerveHomotopy
  have h₁ : cls (((Functor.const T).map j).nerveHomotopy.postcomp (const A :
      nerve T ⟶ commAlgebras (π V))) = 𝟙 _ := MapCategory.cls_eq_eqToHom rfl _ (by
    rw [Homotopy.postcomp_h, comp_const]
    rfl)
  refine Eq.trans ?_ (h.trans ((congrArg (· ≫ _) h₁).trans (Category.id_comp _)))
  refine congrArg (_ ≫ ·) (MapCategory.cls_congr ?_)
  rw [Homotopy.postcomp_h, Homotopy.postcomp_h, NatTrans.nerveHomotopy_whiskerRight_h,
    Category.assoc]

/-- Restricting transformations of constant families. -/
private lemma agreeUpToTarget_sectL {I : Type u} [SmallCategory I] {Y : I × T ⥤ SSet.{u}}
    [∀ i, Quasicategory (Y.obj i)] {t t' : T}
    {m : CategoryTheory.Prod.sectL I t ⋙ Y ⟶ CategoryTheory.Prod.sectL I t' ⋙ Y}
    {M : (𝟭 I).prod ((Functor.const T).obj t) ⋙ Y ⟶ (𝟭 I).prod ((Functor.const T).obj t') ⋙ Y}
    (hm : ∀ i, M.app (i, t) = m.app i)
    {a b : SectionCategory Y} (χ : a ⟶ b)
    (h : AgreeUpToTarget ((SectionCategory.map M).map
      ((restrict ((𝟭 I).prod ((Functor.const T).obj t)) Y).map χ))
        ((restrict ((𝟭 I).prod ((Functor.const T).obj t')) Y).map χ)) :
    AgreeUpToTarget ((SectionCategory.map m).map
      ((restrict (CategoryTheory.Prod.sectL I t) Y).map χ))
        ((restrict (CategoryTheory.Prod.sectL I t') Y).map χ) := by
  have (i : I) : Quasicategory ((CategoryTheory.Prod.sectL I t ⋙ Y).obj i) :=
    inferInstanceAs (Quasicategory (Y.obj (i, t)))
  have (i : I) : Quasicategory ((CategoryTheory.Prod.sectL I t' ⋙ Y).obj i) :=
    inferInstanceAs (Quasicategory (Y.obj (i, t')))
  have (i : I × T) : Quasicategory (((𝟭 I).prod ((Functor.const T).obj t) ⋙ Y).obj i) :=
    inferInstanceAs (Quasicategory (Y.obj (i.1, t)))
  have (i : I × T) : Quasicategory (((𝟭 I).prod ((Functor.const T).obj t') ⋙ Y).obj i) :=
    inferInstanceAs (Quasicategory (Y.obj (i.1, t')))
  have h₁ := h.map (restrict (CategoryTheory.Prod.sectL I t)
    ((𝟭 I).prod ((Functor.const T).obj t') ⋙ Y))
  have h₂ := SectionCategory.arrow_restrict_map (CategoryTheory.Prod.sectL I t) M
    ((restrict ((𝟭 I).prod ((Functor.const T).obj t)) Y).map χ)
  have h₃ := SectionCategory.arrow_restrict_restrict ((𝟭 I).prod ((Functor.const T).obj t))
    (CategoryTheory.Prod.sectL I t) χ
  have h₄ := SectionCategory.arrow_restrict_restrict ((𝟭 I).prod ((Functor.const T).obj t'))
    (CategoryTheory.Prod.sectL I t) χ
  have h₅ : (CategoryTheory.Prod.sectL I t).whiskerLeft M = m := by
    ext i : 2
    exact hm i
  have h₆ := h₂.trans (Functor.arrow_map_eq (SectionCategory.map
    ((CategoryTheory.Prod.sectL I t).whiskerLeft M)) h₃)
  rw [h₅] at h₆
  exact (AgreeUpToTarget.of_arrow_eq h₆.symm).trans (h₁.trans (.of_arrow_eq h₄))

/-- **Naturality of families of maps to units.** The values at `t` and `t'` of the family of maps
corresponding to a transformation `α` are compatible with morphisms `t ⟶ t'`. -/
theorem commAlgebras.agreeUpToTarget_map_restrict_transpose
    (hX : ∀ t, IsSegalDiagram (CategoryTheory.Prod.sectL _ t ⋙ X))
    (hu : IsCoCartesianLift (π X) u.val) (hε : SectionCategory.IsUniversal ε)
    {A : (commAlgebras (π V) : SSet) _⦋0⦌} (k : T ⥤ J)
    (α : Homotopy (const A) (nerveMap k ≫ R)) {t t' : T} (j : t ⟶ t')
    {m : CategoryTheory.Prod.sectL FinPointed.{u} t ⋙ (𝟭 FinPointed.{u}).prod k ⋙ X ⟶
      CategoryTheory.Prod.sectL FinPointed.{u} t' ⋙ (𝟭 FinPointed.{u}).prod k ⋙ X}
    (hm : ∀ n, m.app n = X.map (𝟙 n ×ₘ k.map j)) :
    AgreeUpToTarget ((SectionCategory.map m).map
      ((restrict (CategoryTheory.Prod.sectL FinPointed.{u} t)
        ((𝟭 FinPointed.{u}).prod k ⋙ X)).map (transpose ε k α)))
      ((restrict (CategoryTheory.Prod.sectL FinPointed.{u} t')
        ((𝟭 FinPointed.{u}).prod k ⋙ X)).map (transpose ε k α)) := by
  have h := agreeUpToTarget_map_transpose hX hu hε
    (Functor.whiskerRight ((Functor.const T).map j) k) _ _ (cls_precomp_const_comp k α j)
  have h₁ := arrow_restrict_transpose (ε := ε) k ((Functor.const T).obj t) α
  have h₂ := arrow_restrict_transpose (ε := ε) k ((Functor.const T).obj t') α
  refine agreeUpToTarget_sectL (M := Functor.whiskerRight (NatTrans.prod
    (𝟙 (𝟭 FinPointed.{u})) (Functor.whiskerRight ((Functor.const T).map j) k)) X)
      (fun n ↦ (hm n).symm) (transpose ε k α) ?_
  exact (AgreeUpToTarget.of_arrow_eq (Functor.arrow_map_eq _ h₁)).trans
    (h.trans (.of_arrow_eq h₂.symm))

end

/-- A transformation of strict diagrams whose components preserve geometric realizations induces a
functor which preserves fibrewise realizations. -/
theorem _root_.CategoryTheory.Functor.weightedNerve.HasStrictColimits.preservesFiberwiseRealizations
    {B : Type u} [SmallCategory B] {V X : B ⥤ SSet.{u}} [∀ n, Quasicategory (V.obj n)]
    [∀ n, Quasicategory (X.obj n)] (hV : HasStrictColimits V simplicialShape.{u})
    (hX : HasStrictColimits X simplicialShape.{u}) {f : V ⟶ X}
    (hf : ∀ (n : B) {φ : join simplicialShape.{u} Δ[0] ⟶ V.obj n},
      IsColimitCocone φ → IsColimitCocone (φ ≫ f.app n)) :
    (mapCoCartesianFunctor f).PreservesFiberwiseRealizations := by
  have := simplicialShape.isConnected.{u}
  refine CoCartesianFunctor.preservesFiberwiseRealizations_iff.2 fun z φ hz hφ ↦ ?_
  obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective z
  -- Compare with a colimit cocone in the fibre.
  obtain ⟨φ', h, hφ'⟩ := hV.exists_isColimitCocone n (fiber.lift (join.inl _ _ ≫ φ) _ _
    (by rw [Category.assoc, hz]; exact comp_const _ _) ≫ (fiberIso V n).hom)
  refine (isColimitCocone_comp_ι fun g ↦ hV.isColimitCocone_comp_map g hφ').comp_of_comp hφ ?_ ?_
  · rw [reassoc_of% h, Functor.weightedNerve.fiberIso_hom_ι]
    exact fiber.lift_ι _ _ _ _
  · rw [mapCoCartesianFunctor_hom, Category.assoc, ι_map, ← Category.assoc]
    exact isColimitCocone_comp_ι fun g ↦ hX.isColimitCocone_comp_map g (hf n hφ')

/-- An edge `f : w ⟶ w'` as a simplex, with the inclusions of its two vertices. -/
private lemma exists_hom_of_edge {K : SSet.{u}} {w₀ w₁ : K _⦋0⦌} (f : Edge w₀ w₁) :
    ∃ (s : SimplexIndex K) (j₀ : vertex w₀ ⟶ s) (j₁ : vertex w₁ ⟶ s),
      (lastVertex K).app _ (nerve.edgeMk j₀).edge = f.edge ∧
        TauCeti.SimplexCategory.preservesTop j₁.down.unop.hom.unop := by
  let j₀ : (SimplexIndex.ofSimplex w₀ : SimplexIndex K) ⟶ SimplexIndex.ofSimplex f.edge :=
    SimplexIndex.homMk (SimplexCategory.δ 1).op f.src_eq
  refine ⟨SimplexIndex.ofSimplex f.edge, j₀,
    SimplexIndex.homMk (SimplexCategory.δ 0).op f.tgt_eq, ?_, ?_⟩
  · refine (lastVertex_app_eq_map (𝟭 _) (SimplexIndex.ofSimplex
      (X := nerve (SimplexIndex K)) (n := op ⦋1⦌) (nerve.edgeMk j₀).edge)).trans ?_
    refine (congrArg (fun g : ⦋1⦌ ⟶ ⦋1⦌ ↦ K.map g.op f.edge)
      (SimplexCategory.Hom.ext_one_left _ (𝟙 ⦋1⦌) ?_ ?_)).trans
        (ConcreteCategory.congr_hom (K.map_id (op ⦋1⦌)) f.edge)
    · exact (ComposableArrows.lastVertices_toOrderHom_apply _ 0).trans rfl
    · exact ComposableArrows.lastVertices_toOrderHom_last _
  · exact (TauCeti.SimplexCategory.preservesTop_iff _).2 rfl

/-- The transformation between members of a family given by a morphism of the base. -/
private lemma exists_memberMap {I T : Type u} [SmallCategory I] [SmallCategory T]
    (Y : I × T ⥤ SSet.{u}) {t t' : T} (j : t ⟶ t') :
    ∃ m : CategoryTheory.Prod.sectL I t ⋙ Y ⟶ CategoryTheory.Prod.sectL I t' ⋙ Y,
      ∀ i, m.app i = Y.map (𝟙 i ×ₘ j) :=
  ⟨{ app i := Y.map (𝟙 i ×ₘ j)
     naturality i i' g := by
      refine (Y.map_comp _ _).symm.trans ((congrArg Y.map ?_).trans (Y.map_comp _ _))
      exact CategoryTheory.Prod.hom_ext (by simp) (by simp) }, fun _ ↦ rfl⟩

private lemma arrow_push_congr {X Y B K : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {r : K ⟶ B}
    {F F' : X ⟶ Y} (h : F = F') (hF : F ≫ q = p) (hF' : F' ≫ q = p) {a b : LiftCategory p r}
    (φ : a ⟶ b) : Arrow.mk ((LiftCategory.push F hF r).map φ) =
      Arrow.mk ((LiftCategory.push F' hF' r).map φ) := by
  subst h
  rfl

private lemma eqToHom_comp_comp {C : Type*} [Category* C] {y y' z z' : C} {g₂ : y ⟶ z}
    {θ : z ⟶ z'} {g₁ : y' ⟶ z'} (e : y = y') (h : g₂ ≫ θ = eqToHom e ≫ g₁) {l : y' ⟶ y}
    (hl : l = eqToHom e.symm) : (l ≫ g₂) ≫ θ = g₁ := by
  subst e hl
  simpa using h

/-- Rigidity for functors which strictly agree on `F`. -/
private lemma isFiberwiseEquivalence_of_isRigid {X Y X' : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}}
    {y : Y ⟶ nerve FinPointed.{u}} {q' : X' ⟶ nerve FinPointed.{u}} [InnerFibration y]
    [CoCartesianFibration q'] {F : CoCartesianFunctor q y}
    {a : LiftCategory q (𝟙 (nerve FinPointed.{u}))} {b : LiftCategory y (𝟙 (nerve FinPointed.{u}))}
    {φ : (LiftCategory.push F.hom F.hom_comp (𝟙 _)).obj a ⟶ b} (h : F.IsRigid φ)
    {G₁ G₂ : CoCartesianFunctor y q'} (h₁ : G₁.IsFiberwiseEquivalence)
    (h₂ : G₂.PreservesFiberwiseRealizations) (e : F.hom ≫ G₁.hom = F.hom ≫ G₂.hom)
    (hφ : AgreeUpToTarget ((LiftCategory.push G₂.hom G₂.hom_comp (𝟙 _)).map φ)
      ((LiftCategory.push G₁.hom G₁.hom_comp (𝟙 _)).map φ)) : G₂.IsFiberwiseEquivalence := by
  obtain ⟨e', θ, hθ⟩ := hφ
  let l : LiftCategory.of (p := q') (r := q) (F.hom ≫ G₁.hom)
      (by rw [Category.assoc, G₁.hom_comp, F.hom_comp]) ⟶
        LiftCategory.of (F.hom ≫ G₂.hom) (by rw [Category.assoc, G₂.hom_comp, F.hom_comp]) :=
    eqToHom (Subtype.ext e)
  have hl : (LiftCategory.precomp a.val q' a.property).map l = eqToHom e'.symm := eqToHom_map _ _
  exact h G₁ G₂ h₁ h₂ l inferInstance θ.hom (eqToHom_comp_comp e' hθ hl)

/-- If a transformation of diagrams induces a fibrewise equivalence, then its components are
equivalences. -/
private lemma isCategoricalEquivalence_app {C : Type u} [SmallCategory C] {Φ Ψ : C ⥤ SSet.{u}}
    [∀ b, Quasicategory (Φ.obj b)] [∀ b, Quasicategory (Ψ.obj b)] {θ : Φ ⟶ Ψ}
    (h : (mapCoCartesianFunctor θ).IsFiberwiseEquivalence) (b : C) :
    IsCategoricalEquivalence (X := ⟨Φ.obj b, inferInstance⟩) (Y := ⟨Ψ.obj b, inferInstance⟩)
      (ObjectProperty.homMk (θ.app b)) := by
  refine (QCat.IsCategoricalEquivalence.iff_of_comm_iso
    (X' := ⟨Φ.obj b, inferInstance⟩) (Y' := ⟨Ψ.obj b, inferInstance⟩)
    (f' := ObjectProperty.homMk (θ.app b)) (Functor.weightedNerve.fiberIso Φ b)
    (Functor.weightedNerve.fiberIso Ψ b) ?_).1 (h (nerveEquiv.symm b))
  refine Eq.trans ?_ (fiberIso_hom_naturality θ b)
  refine congrArg (· ≫ (Functor.weightedNerve.fiberIso Ψ b).hom) ?_
  simp only [ObjectProperty.homMk_hom, CoCartesianFunctor.fiberMap, mapCoCartesianFunctor_hom]

namespace PresentableFamily

variable {κ : Cardinal.{w}} {K : SSet.{w + 1}} (H : PresentableFamily κ K) {T : Type (w + 1)}
  [SmallCategory T] (j : T ⥤ SimplexIndex K) {t t' : T} (g : t ⟶ t')
  {n : CategoryTheory.Prod.sectL FinPointed.{w + 1} t ⋙ coneFamily H.functor j ⟶
    CategoryTheory.Prod.sectL FinPointed.{w + 1} t' ⋙ coneFamily H.functor j}
  (hn : ∀ i, n.app i = (coneFamily H.functor j).map (𝟙 i ×ₘ g))

include hn in
/-- The transition functors of a presentable family preserve realizations. -/
private lemma preservesFiberwiseRealizations_transition :
    (mapCoCartesianFunctor n).PreservesFiberwiseRealizations := by
  have hP (t) := (H.presentable t).choose_spec
  have h := (hasStrictColimits_of_presentable H.isSegalDiagram (fun t ↦ (hP t).2)
    H.isMultilinearFamily).comp ((𝟭 FinPointed.{w + 1}).prod j)
  have h₁ : PreservesColimitsOfShapes smallShape.{w, w + 1} (n.app (.mk 1)) := by
    rw [hn]
    exact H.isMultilinearFamily.preservesColimitsOfShapes (j.map g)
  have hj (t) := isSegalDiagram_coneFamily H.isSegalDiagram j t
  have h₂ := (hj t).preservesColimitsOfShapes_app (hj t') n
    (hasColimitsOfShapes_smallShape_iff.{w, w + 1}.2 (hP (j.obj t)).2) h₁
  exact (h.comp (CategoryTheory.Prod.sectL FinPointed.{w + 1} t)).preservesFiberwiseRealizations
    (h.comp (CategoryTheory.Prod.sectL FinPointed.{w + 1} t')) fun i _ hφ ↦
      PreservesColimitsOfSize.preservesColimitsOfShapes_simplicialShape.{w, w + 1}
        ((preservesColimitsOfShapes_smallShape_iff.{w, w + 1} _).1 (h₂ i)) .unit _ hφ

include hn in
/-- The transition functors along maps which preserve last vertices are equivalences. -/
private lemma isFiberwiseEquivalence_transition
    (hg : TauCeti.SimplexCategory.preservesTop (j.map g).down.unop.hom.unop) :
    (mapCoCartesianFunctor n).IsFiberwiseEquivalence := by
  have hj (t) := isSegalDiagram_coneFamily H.isSegalDiagram j t
  refine IsLevelwiseEquivalence.isFiberwiseEquivalence ⟨inferInstance, inferInstance, fun i ↦ ?_⟩
  refine (hj t).isCategoricalEquivalence_app (hj t') n ?_ i
  exact (congrArg IsCategoricalEquivalence (ObjectProperty.hom_ext _ (hn (.mk 1)))).mpr
    (H.isCategoricalEquivalence_transition (j.map g) hg)

end PresentableFamily

namespace UniversalPresentableFamily

variable {κ : Cardinal.{w}} {hκ : κ.IsRegular} {hκ' : Cardinal.aleph0 < κ}
  (S : UniversalPresentableFamily hκ hκ') {c : S.base _⦋0⦌} {E₀ : SSet.{w + 1}}

/-- The equality of the two functors out of the member at `c`. -/
private lemma comp_memberMap_eq {T : Type (w + 1)} [SmallCategory T]
    (k : T ⥤ SimplexIndex (cosliceModel S.base c : SSet.{w + 1})) {t t' : T} (j j' : t ⟶ t')
    {m : S.member c ⟶ monoidFamily.member (coneFamily S.family.functor (k ⋙ cone c)) t}
    (hm : ∀ n, m.app n = (coneMap S.family.functor (coneVertex c)).app (n, k.obj t))
    {n n' : monoidFamily.member (coneFamily S.family.functor (k ⋙ cone c)) t ⟶
      monoidFamily.member (coneFamily S.family.functor (k ⋙ cone c)) t'}
    (hn : ∀ i, n.app i = (coneFamily S.family.functor (k ⋙ cone c)).map (𝟙 i ×ₘ j))
    (hn' : ∀ i, n'.app i = (coneFamily S.family.functor (k ⋙ cone c)).map (𝟙 i ×ₘ j')) :
    m ≫ n = m ≫ n' := by
  have key (g : t ⟶ t') (i : FinPointed.{w + 1}) :
      (coneMap S.family.functor (coneVertex c)).app (i, k.obj t) ≫
        (coneFamily S.family.functor (k ⋙ cone c)).map (𝟙 i ×ₘ g) =
          (coneMap S.family.functor (coneVertex c)).app (i, k.obj t') := by
    refine ((coneMap S.family.functor (coneVertex c)).naturality
      (𝟙 i ×ₘ k.map g : (i, k.obj t) ⟶ (i, k.obj t'))).symm.trans ?_
    exact (congrArg (· ≫ _) ((S.member c).map_id i)).trans (Category.id_comp _)
  ext i : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, hm, hn, hn', key, key]

/-- **Rigidity of endomorphisms.** Let `w₀` be an object of the undercategory of the endomorphism
functor, corresponding to a rigid map `φ`. Then the endomorphisms of `w₀` are equivalences. -/
theorem isEquivalence_of_isRigid
    {R : (cosliceModel S.base c : SSet.{w + 1}) ⟶ commAlgebras (π (S.member c))}
    {R' : nerve (SimplexIndex (cosliceModel S.base c : SSet.{w + 1})) ⟶
      commAlgebras (π (S.member c))}
    (ρ : Homotopy R' (lastVertex _ ≫ R)) (hρ : ∀ x, (ρ.component x).IsEquivalence)
    {u : SectionCategory (coneFamily S.family.functor (cone c))}
    {ε : (SectionCategory.map (coneMap S.family.functor (coneVertex c))).obj (toSection R') ⟶ u}
    (hu : IsCoCartesianLift (π _) u.val) (hε : SectionCategory.IsUniversal ε)
    {k₀ : E₀ ⟶ (cosliceModel S.base c : SSet.{w + 1})} [LeftFibration k₀] [E₀.Quasicategory]
    {A : (commAlgebras (π (S.member c)) : SSet) _⦋0⦌} (τ : Homotopy (const A) (k₀ ≫ R))
    (w₀ : E₀ _⦋0⦌)
    {m : S.member c ⟶ monoidFamily.member (coneFamily S.family.functor (cone c))
      (vertex (k₀.app _ w₀))}
    (hm : ∀ n, m.app n =
      (coneMap S.family.functor (coneVertex c)).app (n, vertex (k₀.app _ w₀)))
    {F : CoCartesianFunctor (π (S.member c))
      (π (monoidFamily.member (coneFamily S.family.functor (cone c)) (vertex (k₀.app _ w₀))))}
    (hF : F.hom = Functor.weightedNerve.map m) {a : SectionCategory (S.member c)}
    {b : SectionCategory (monoidFamily.member (coneFamily S.family.functor (cone c))
      (vertex (k₀.app _ w₀)))}
    {φ : (LiftCategory.push F.hom F.hom_comp (𝟙 _)).obj a ⟶ b} (h : F.IsRigid φ)
    {D : Type (w + 1)} [SmallCategory D] (y : D)
    (β : Homotopy (const A) (nerveMap ((Functor.const D).obj (vertex (k₀.app _ w₀))) ≫ R'))
    (hβ : cls β ≫
      cls (ρ.precomp (nerveMap ((Functor.const D).obj (vertex (k₀.app _ w₀))))) =
        cls (τ.precomp (const w₀) : Homotopy (const A) (const w₀ ≫ k₀ ≫ R)) ≫
          eqToHom (by
            rw [← Category.assoc, const_comp, ← Category.assoc, nerveMap_const_comp_lastVertex]))
    (hφ : AgreeUpToTarget (transpose ε ((Functor.const D).obj (vertex (k₀.app _ w₀))) β)
      ((restrict (CategoryTheory.Prod.fst FinPointed.{w + 1} D)
        (monoidFamily.member (coneFamily S.family.functor (cone c))
          (vertex (k₀.app _ w₀)))).map φ)) (f : Edge w₀ w₀) : f.IsEquivalence := by
  obtain ⟨α, -, hα⟩ := S.exists_transformation_of_vertex ρ hρ τ w₀ y β hβ hφ
  obtain ⟨s, j₀, j₁, hj₀, hj₁⟩ := exists_hom_of_edge f
  let k := SimplexIndex.map k₀
  have hX (t) := isSegalDiagram_coneFamily (S := S.family.functor) S.family.isSegalDiagram (cone c)
    t
  obtain ⟨n₀, hn₀⟩ := exists_memberMap (coneFamily S.family.functor (k ⋙ cone c)) j₀
  obtain ⟨n₁, hn₁⟩ := exists_memberMap (coneFamily S.family.functor (k ⋙ cone c)) j₁
  have h₀ := commAlgebras.agreeUpToTarget_map_restrict_transpose hX hu hε k α j₀ (m := n₀) hn₀
  have h₁ := commAlgebras.agreeUpToTarget_map_restrict_transpose hX hu hε k α j₁ (m := n₁) hn₁
  have h₂ : AgreeUpToTarget ((SectionCategory.map n₀).map φ) ((SectionCategory.map n₁).map φ) :=
    (hα.map _).trans (h₀.trans (h₁.symm.trans (hα.symm.map _)))
  have hG₁ : (mapCoCartesianFunctor n₁).IsFiberwiseEquivalence :=
    S.family.isFiberwiseEquivalence_transition (k ⋙ cone c) j₁ hn₁
      (preservesTop_cone_map c _ (preservesTop_map k₀ j₁ hj₁))
  have hG₀ : (mapCoCartesianFunctor n₀).PreservesFiberwiseRealizations :=
    S.family.preservesFiberwiseRealizations_transition (k ⋙ cone c) j₀ hn₀
  have hG : (mapCoCartesianFunctor n₀).IsFiberwiseEquivalence := by
    refine isFiberwiseEquivalence_of_isRigid h hG₁ hG₀ ?_ ?_
    · rw [mapCoCartesianFunctor_hom, mapCoCartesianFunctor_hom, hF]
      refine (Functor.weightedNerve.map_comp _ _).symm.trans
        ((congrArg Functor.weightedNerve.map ?_).trans (Functor.weightedNerve.map_comp _ _))
      exact S.comp_memberMap_eq k j₁ j₀ hm hn₁ hn₀
    · exact (AgreeUpToTarget.of_arrow_eq (arrow_push_congr (mapCoCartesianFunctor_hom n₀) _ _
        φ)).trans (h₂.trans (.of_arrow_eq (arrow_push_congr (mapCoCartesianFunctor_hom n₁).symm
          _ _ φ)))
  have h₃ := isCategoricalEquivalence_app hG (.mk 1)
  have h₄ := isEquivalence_map_lastVertex_of_cone S (k.map j₀)
    ((congrArg IsCategoricalEquivalence (ObjectProperty.hom_ext _ (hn₀ (.mk 1)))).mp h₃)
  refine (Edge.isEquivalence_map_iff_of_leftFibration k₀ f).1
    ((Edge.isEquivalence_iff_of_edge_eq ?_).1 h₄)
  refine (Edge.map_edge _ _).trans (Eq.trans ?_ ((congrArg (k₀.app _) hj₀).trans
    (Edge.map_edge _ _).symm))
  refine Eq.trans ?_ (congrArg (fun r ↦ r.app _ (nerve.edgeMk j₀).edge)
    (nerveMap_map_lastVertex k₀))
  exact congrArg ((lastVertex _).app _) ((congrArg Edge.edge
    (nerve.edgeMk_map_nerveMap k j₀)).symm.trans (Edge.map_edge _ _))

end UniversalPresentableFamily

end SSet

end
