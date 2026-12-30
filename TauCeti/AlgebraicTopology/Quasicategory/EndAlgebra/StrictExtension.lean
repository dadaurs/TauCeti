/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RectificationHomotopy
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.SectionLift
public import TauCeti.CategoryTheory.Comma.AgreeUpToTarget
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Op
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberwiseTotal
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RealizationBaseChange
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FiberwiseRealizations
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer
import TauCeti.AlgebraicTopology.Quasicategory.MarkedFunctorFamily
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Invariance
import TauCeti.AlgebraicTopology.Quasicategory.LiftEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.UnitLift

/-!
# Strict extensions of families of symmetric monoidal functors

Let `m : C ⟶ D` be a natural transformation of strict symmetric monoidal quasicategories, and let
`φ : m(a) ⟶ b` be a map of commutative algebras of `D` which has the extension property: symmetric
monoidal functors out of `C` which are equipped with a map from the image of `a` to a unit algebra
extend to `D`. An example is the functor `A ⊗ -` from `C` to `Mod_A(C)` with the multiplication
`A ⊗ A ⟶ A`. Let `X` be a strict family of symmetric monoidal quasicategories `X_t`, for `t` in a
category `T`, with a strict natural transformation `f_t : C ⟶ X_t` and a coherent family of maps
`f_t(a) ⟶ 1`. We show that this family of functors extends to `D`, strictly after replacing the
constant family with value `D` by an equivalent family `P`.

## Main results

* `SSet.sectionMonoid.preservesFiberwiseRealizations_transpose`: the functors `D ⟶ X_t` given by a
  functor from `D` to coherent sections preserve realizations.
* `SSet.CoCartesianFunctor.HasExtensionProperty.exists_strict`.

## References

* J. Lurie, *Higher Algebra*, §§2.1.3 and 3.3.3.
* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  Functor

open scoped Prod

namespace SSet

open InfinityOperad modulesOver

/-- Morphisms out of the image of an object under an equivalence lift. -/
lemma exists_map_agreeUpToTarget {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    [F.IsEquivalence] (x : C) {x' z : D} (h : F.obj x = x') (φ : x' ⟶ z) :
    ∃ (y : C) (ψ : x ⟶ y), AgreeUpToTarget (F.map ψ) φ := by
  subst h
  refine ⟨F.objPreimage z, F.preimage (φ ≫ (F.objObjPreimageIso z).inv), ?_⟩
  rw [F.map_preimage]
  exact (AgreeUpToTarget.comp_isIso _ _).symm

variable {T : Type u} [SmallCategory T]

namespace sectionMonoid

variable {X : FinPointed.{u} × T ⥤ SSet.{u}} [∀ l, Quasicategory (X.obj l)]
  {Y Y' : SSet.{u}} {y : Y ⟶ nerve FinPointed.{u}} [CoCartesianFibration y] {s : Y' ⟶ Y}
  {y' : Y' ⟶ nerve (FinPointed.{u} × T)}
  (sq : IsPullback s y' y (nerveMap (CategoryTheory.Prod.fst FinPointed.{u} T)))

/-- **The family of functors given by a functor to coherent sections preserves realizations.** -/
theorem preservesFiberwiseRealizations_transpose (hy : HasFiberwiseRealizations y)
    (hX : HasFiberwiseRealizations (weightedNerve.π X))
    {G : CoCartesianFunctor y (sectionMonoid.π X)} (hG : G.PreservesFiberwiseRealizations) :
    (transpose sq G).PreservesFiberwiseRealizations := by
  refine CoCartesianFunctor.preservesFiberwiseRealizations_iff.2 fun b φ hb hφ ↦ ?_
  let l := (isPullback_constant T (sectionMonoid.π X)).lift (s ≫ G.hom) y'
      (by rw [Category.assoc, G.hom_comp, sq.w])
  have hl₁ : l ≫ snd _ _ = s ≫ G.hom := IsPullback.lift_fst _ _ _ _
  have hl₂ : l ≫ nerve T ◁ sectionMonoid.π X ≫ sectionBase T = y' := IsPullback.lift_snd _ _ _ _
  have hz : φ ≫ s ≫ y = const ((nerveMap (CategoryTheory.Prod.fst FinPointed.{u} T)).app _ b) := by
    rw [sq.w, reassoc_of% hb, const_comp]
  have h₁ := CoCartesianFunctor.preservesFiberwiseRealizations_iff.1 hG _ (φ ≫ s)
    (by rwa [Category.assoc]) (hy.isColimitCocone_comp_of_isPullback sq hb hφ)
  -- The family is constant in the direction of `T`.
  have ht : φ ≫ l ≫ fst _ _ =
      const ((nerveMap (CategoryTheory.Prod.snd FinPointed.{u} T)).app _ b) := by
    have h : sectionBase T ≫ nerveMap (CategoryTheory.Prod.snd FinPointed.{u} T) = fst _ _ := by
      rw [sectionBase_def, ← nerve.prodIso_hom_snd, Category.assoc, Iso.inv_hom_id_assoc,
        braiding_hom_snd]
    have h' : l ≫ fst _ _ = y' ≫ nerveMap (CategoryTheory.Prod.snd FinPointed.{u} T) := by
      rw [← hl₂, Category.assoc, Category.assoc, h, whiskerLeft_fst]
    rw [h', reassoc_of% hb, const_comp]
  have h₂ := markedFamily.isColimitCocone_comp_evalAt hX h₁
    (z := (nerveMap (CategoryTheory.Prod.fst FinPointed.{u} T)).app _ b)
      (by
        have := congrArg (join.inl _ _ ≫ ·) hz
        simp only [Category.assoc, G.hom_comp] at this ⊢
        exact this.trans (comp_const _ _))
      ((nerveMap (CategoryTheory.Prod.snd FinPointed.{u} T)).app _ b)
  refine (congrArg IsColimitCocone ?_).mp h₂
  have h₃ : φ ≫ l = CartesianMonoidalCategory.lift
      (const ((nerveMap (CategoryTheory.Prod.snd FinPointed.{u} T)).app _ b))
        ((φ ≫ s) ≫ G.hom) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, ht, lift_fst]
    · rw [Category.assoc, hl₁, lift_snd, Category.assoc]
  rw [transpose_hom, reassoc_of% h₃, lift_evaluation, ihomFamily.evalAt_eq, ← Category.assoc,
    comp_lift_assoc, comp_const, Category.comp_id]
  simp only [Category.assoc]

omit [CoCartesianFibration y] in
/-- Restriction along a section commutes with transposition. -/
lemma arrow_transposeSection_precomp (a : LiftCategory y (𝟙 _))
    {c d : LiftCategory (sectionMonoid.π X) y} (φ : c ⟶ d) :
    let bc := LiftCategory.baseChange sq (nerveMap (CategoryTheory.Prod.fst FinPointed.{u} T))
      (r := 𝟙 _) (r' := 𝟙 _) (by rw [Category.comp_id, Category.id_comp])
    Arrow.mk (transposeSection.map ((LiftCategory.precomp a.val _ a.property).map φ)) =
      Arrow.mk ((LiftCategory.precomp (bc.obj a).val _ (bc.obj a).property).map
        ((transposeLift X s sq.w).map φ)) := by
  intro bc
  have hΓ : CoCartesianFibration (sectionMonoid.π X) :=
    inferInstanceAs (CoCartesianFibration (markedFamily.ι _ _ _ ≫ _))
  have hΓ' : InnerFibration (sectionMonoid.π X) := hΓ.toInnerFibration
  have hΓ'' : InnerFibration (nerve T ◁ sectionMonoid.π X ≫ sectionBase T) :=
    .of_isPullback (isPullback_constant T (sectionMonoid.π X))
  refine (Functor.arrow_map_eq (LiftCategory.push (evaluation X) (evaluation_π X) _)
    (LiftCategory.arrow_precomp_baseChange (isPullback_constant T (sectionMonoid.π X)) s sq.w
      a.val (bc.obj a).val (nerveMap (CategoryTheory.Prod.fst FinPointed.{u} T))
        (LiftCategory.baseChange_obj_val_comp _ _ _ a) a.property (bc.obj a).property φ)).trans ?_
  exact congrArg Arrow.mk (LiftCategory.push_map_precomp_map (evaluation X) (evaluation_π X)
    (bc.obj a).val (bc.obj a).property _)

end sectionMonoid

/-- A lift which is isomorphic to a coCartesian lift is coCartesian. -/
lemma IsCoCartesianLift.of_isIso {X B K : SSet.{u}} {q : X ⟶ B} {r : K ⟶ B} [B.Quasicategory]
    [CoCartesianFibration q] {a b : LiftCategory q r} (ha : IsCoCartesianLift q a.val) (φ : a ⟶ b)
    [IsIso φ] : IsCoCartesianLift q b.val := by
  have := quasicategory_of_innerFibration q
  obtain ⟨H, hH, rfl⟩ := LiftCategory.exists_homClass_eq φ
  exact fun _ _ e ↦ H.isCoCartesian_map_right e
    ((LiftCategory.isEquivalence_component_of_isIso ‹_› _).isCoCartesian q)
    ((LiftCategory.isEquivalence_component_of_isIso ‹_› _).isCoCartesian q) (ha e)

/-- The lift to the constant family with value `C` given by a lift to `C`. -/
@[expose]
noncomputable def constantLift (T : Type u) [SmallCategory T] (V : FinPointed.{u} ⥤ SSet.{u}) :
    LiftCategory (weightedNerve.π V) (𝟙 _) ⥤
      LiftCategory (weightedNerve.π (CategoryTheory.Prod.fst FinPointed.{u} T ⋙ V)) (𝟙 _) :=
  LiftCategory.baseChange (weightedNerve.isPullback_baseChange V (CategoryTheory.Prod.fst _ T))
    (nerveMap (CategoryTheory.Prod.fst FinPointed.{u} T)) (r := 𝟙 _) (r' := 𝟙 _)
      (by rw [Category.comp_id, Category.id_comp])

section Map

variable {C : Type u} [SmallCategory C] {P M : C ⥤ SSet.{u}}

/-- A levelwise equivalence of diagrams induces equivalences of the homotopy categories of lifts. -/
lemma IsLevelwiseEquivalence.isEquivalence_push_map {p : P ⟶ M} (hp : IsLevelwiseEquivalence p)
    {K : SSet.{u}} (r : K ⟶ nerve C) :
    (LiftCategory.push (weightedNerve.map p) (weightedNerve.map_π p) r).IsEquivalence := by
  have := hp.1
  have := hp.2.1
  have h := hp.isFiberwiseEquivalence.isEquivalence_push r
  simpa only [weightedNerve.mapCoCartesianFunctor_hom] using h

end Map

private lemma arrow_comp_eqToHom {C : Type*} [Category* C] {x y y' : C} (φ : x ⟶ y) (h : y = y') :
    Arrow.mk (φ ≫ eqToHom h) = Arrow.mk φ := by
  subst h
  simp

private lemma arrow_eqToHom_comp_comp {C : Type*} [Category* C] {x x' y y' : C} (h : x = x')
    (φ : x' ⟶ y) (h' : y = y') : Arrow.mk (eqToHom h ≫ φ ≫ eqToHom h') = Arrow.mk φ := by
  subst h h'
  simp

/-- The formal part of the comparison of the two maps of algebras. -/
private lemma agreeUpToTarget_of_square {C : Type*} [Category* C] {x y x' y' : C} {ψ₁ : x ⟶ y}
    {ψ₂ : x' ⟶ y'} {α : x ⟶ x'} {β : y ⟶ y'} [IsIso α] [IsIso β] (h : ψ₁ ≫ β = α ≫ ψ₂) :
    AgreeUpToTarget ψ₂ (inv α ≫ ψ₁) := by
  exact ⟨rfl, (asIso β).symm, by simp [← cancel_epi α, ← reassoc_of% h]⟩

variable {V M : FinPointed.{u} ⥤ SSet.{u}} [∀ n, Quasicategory (V.obj n)]
  [∀ n, Quasicategory (M.obj n)] {X : FinPointed.{u} × T ⥤ SSet.{u}}
  [∀ l, Quasicategory (X.obj l)]

omit [∀ n, Quasicategory (V.obj n)] [∀ n, Quasicategory (M.obj n)] in
private lemma constantLift_obj_comp (m : V ⟶ M) (F : V.weightedNerve ⟶ M.weightedNerve)
    (hF : F = weightedNerve.map m) (hF' : F ≫ weightedNerve.π M = weightedNerve.π V)
    (a : LiftCategory (weightedNerve.π V) (𝟙 _)) :
    ((constantLift T V).obj a).val ≫
      weightedNerve.map (Functor.whiskerLeft (CategoryTheory.Prod.fst _ T) m) =
        ((constantLift T M).obj ((LiftCategory.push F hF' _).obj a)).val := by
  subst hF
  refine (weightedNerve.isPullback_baseChange M (CategoryTheory.Prod.fst _ T)).hom_ext ?_ ?_
  · refine Eq.trans ?_ (LiftCategory.baseChange_obj_val_comp _ _ _ _).symm
    rw [Category.assoc, weightedNerve.map_whiskerLeft_baseChange]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ weightedNerve.map m)
      (LiftCategory.baseChange_obj_val_comp _ _ _ a)).trans (Category.assoc _ _ _))
  · rw [Category.assoc, weightedNerve.map_π, ((constantLift T V).obj a).property,
      ((constantLift T M).obj _).property]

/-- **Strict extension of a family of symmetric monoidal functors.** Let `m : V ⟶ M` be a strict
symmetric monoidal functor with a map of algebras `φM : m(a) ⟶ b` which has the extension property.
Let `f` be a strict natural transformation from the constant family with value `V` to a family `X`
of symmetric monoidal quasicategories over a category `T`, and let `φ` be a coherent family of maps
from the images of `a` to units. Then there are a family `P` under the constant family with value
`V`, an equivalence `p` from `P` to the constant family with value `M`, and a strict natural
transformation `g : P ⟶ X`, both under the constant family with value `V`, together with a map of
algebras `ψ` in `P` which `p` carries to `φM` and `g` carries to `φ`. -/
theorem CoCartesianFunctor.HasExtensionProperty.exists_strict {m : V ⟶ M}
    {F : CoCartesianFunctor (weightedNerve.π V) (weightedNerve.π M)}
    (hF : F.hom = weightedNerve.map m) {a : LiftCategory (weightedNerve.π V) (𝟙 _)}
    {b : LiftCategory (weightedNerve.π M) (𝟙 _)}
    {φM : (LiftCategory.push F.hom F.hom_comp (𝟙 _)).obj a ⟶ b} (h : F.HasExtensionProperty φM)
    (hb : IsCoCartesianLift (weightedNerve.π M) b.val)
    (hV : weightedNerve.HasStrictColimits V simplicialShape.{u})
    (hM : weightedNerve.HasStrictColimits M simplicialShape.{u})
    (hXs : ∀ t, IsSegalDiagram (CategoryTheory.Prod.sectL _ t ⋙ X))
    (hX : weightedNerve.HasStrictColimits X simplicialShape.{u})
    (f : CategoryTheory.Prod.fst _ T ⋙ V ⟶ X)
    (hf : ∀ (l : FinPointed.{u} × T) {φ : join simplicialShape.{u} Δ[0] ⟶ V.obj l.1},
      IsColimitCocone φ → IsColimitCocone (φ ≫ f.app l))
    {b' : LiftCategory (weightedNerve.π X) (𝟙 _)}
    (hb' : IsCoCartesianLift (weightedNerve.π X) b'.val)
    (φ : (LiftCategory.push (weightedNerve.map f) (weightedNerve.map_π f) (𝟙 _)).obj
      ((constantLift T V).obj a) ⟶ b') :
    ∃ (P : FinPointed.{u} × T ⥤ SSet.{u}) (v : CategoryTheory.Prod.fst _ T ⋙ V ⟶ P)
      (p : P ⟶ CategoryTheory.Prod.fst _ T ⋙ M) (g : P ⟶ X),
        IsLevelwiseEquivalence p ∧ v ≫ p = Functor.whiskerLeft _ m ∧ v ≫ g = f ∧
          (∀ (l : FinPointed.{u} × T) (c : join simplicialShape.{u} Δ[0] ⟶ P.weightedNerve),
            c ≫ weightedNerve.π P = const (nerveEquiv.symm l) → IsColimitCocone c →
              IsColimitCocone (c ≫ weightedNerve.map g)) ∧
          ∃ (d : LiftCategory (weightedNerve.π P) (𝟙 _))
            (ψ : (LiftCategory.push (weightedNerve.map v) (weightedNerve.map_π v) (𝟙 _)).obj
              ((constantLift T V).obj a) ⟶ d), IsCoCartesianLift (weightedNerve.π P) d.val ∧
              AgreeUpToTarget ((LiftCategory.push (weightedNerve.map p) (weightedNerve.map_π p)
                (𝟙 _)).map ψ) ((constantLift T M).map φM) ∧
              AgreeUpToTarget ((LiftCategory.push (weightedNerve.map g) (weightedNerve.map_π g)
                (𝟙 _)).map ψ) φ := by
  let sV := weightedNerve.isPullback_baseChange V (CategoryTheory.Prod.fst FinPointed.{u} T)
  let sM := weightedNerve.isPullback_baseChange M (CategoryTheory.Prod.fst FinPointed.{u} T)
  have (l : FinPointed.{u} × T) : Quasicategory ((CategoryTheory.Prod.fst _ T ⋙ V).obj l) :=
    inferInstanceAs (Quasicategory (V.obj l.1))
  have (l : FinPointed.{u} × T) : Quasicategory ((CategoryTheory.Prod.fst _ T ⋙ M).obj l) :=
    inferInstanceAs (Quasicategory (M.obj l.1))
  have hΓ : SymmetricMonoidal (sectionMonoid.π X) := sectionMonoid.symmetricMonoidal hXs
  have hΓ' : CoCartesianFibration (sectionMonoid.π X) := SymmetricMonoidal.toCoCartesianFibration
  have _ : InnerFibration (sectionMonoid.π X) := hΓ'.toInnerFibration
  have hXr : HasFiberwiseRealizations (weightedNerve.π X) := hX.hasFiberwiseColimits_π
  -- The map of algebras in coherent sections.
  let S := sectionFunctor f
  have hS : (sectionMonoid.transpose sV S).hom = weightedNerve.map f :=
    sectionMonoid.transpose_sectionFunctor f
  let aΓ := (LiftCategory.push S.hom S.hom_comp (𝟙 _)).obj a
  have ha : sectionMonoid.transposeSection.obj aΓ =
      (LiftCategory.push (weightedNerve.map f) (weightedNerve.map_π f) (𝟙 _)).obj
        ((constantLift T V).obj a) :=
    Subtype.ext ((congrArg (fun e : Arrow _ ↦ e.left.val)
      (sectionMonoid.arrow_transposeLift_push sV (nerveMap (CategoryTheory.Prod.fst _ T))
        (r := 𝟙 _) (r' := 𝟙 _) (by rw [Category.comp_id, Category.id_comp]) S (𝟙 a))).trans
          (congrArg (((constantLift T V).obj a).val ≫ ·) hS))
  obtain ⟨bΓ, ψΓ, hbΓ, hψΓ⟩ := sectionMonoid.exists_transposeSection_map_eq hb' (eqToHom ha ≫ φ)
  obtain ⟨G, l, θ, hG, hl, hθ⟩ := h (sectionMonoid.hasFiberwiseRealizations hXr) S
    (preservesFiberwiseRealizations_sectionFunctor f hV hX hf) hbΓ ψΓ
  have hθ' : IsIso θ := LiftCategory.isIso_of_isUnit θ
    (fun _ _ e ↦ (G.isCoCartesian_map _ (hb e)).of_edge_eq rfl) hbΓ
  let Gt := sectionMonoid.transpose sM G
  -- The transpose of the equivalence of functors out of `C`.
  let c₀ : LiftCategory (weightedNerve.π X) (weightedNerve.π _) :=
    .of (weightedNerve.map f) (weightedNerve.map_π f)
  let c₁ : LiftCategory (weightedNerve.π X) (weightedNerve.π (CategoryTheory.Prod.fst _ T ⋙ V)) :=
    .of (weightedNerve.map (Functor.whiskerLeft _ m) ≫ Gt.hom)
      (by rw [Category.assoc, Gt.hom_comp, weightedNerve.map_π])
  let l' := (sectionMonoid.transposeLift X _ sV.w).map l
  have hl' : IsIso l' := inferInstance
  have e₀ : c₀ = (sectionMonoid.transposeLift X _ sV.w).obj (.of S.hom S.hom_comp) :=
    Subtype.ext (hS.symm.trans (sectionMonoid.transpose_hom sV S))
  have e₁ : (sectionMonoid.transposeLift X _ sV.w).obj
      (.of (F.hom ≫ G.hom) (by rw [Category.assoc, G.hom_comp, F.hom_comp])) = c₁ := by
    refine Subtype.ext ?_
    refine Eq.trans ?_ (congrArg (weightedNerve.map (Functor.whiskerLeft _ m) ≫ ·)
      (sectionMonoid.transpose_hom sM G)).symm
    refine Eq.trans (congrArg (· ≫ sectionMonoid.evaluation X) ?_) (Category.assoc _ _ _)
    refine (isPullback_constant T (sectionMonoid.π X)).hom_ext ?_ ?_
    · refine (LiftCategory.baseChange_obj_val_comp _ _ _ _).trans (Eq.trans ?_
        ((Category.assoc _ _ _).trans (congrArg (weightedNerve.map _ ≫ ·)
          (IsPullback.lift_fst _ _ _ _))).symm)
      exact (congrArg (fun K ↦ weightedNerve.baseChange V _ ≫ K ≫ G.hom) hF).trans
        (congrArg (· ≫ G.hom) (weightedNerve.map_whiskerLeft_baseChange _ m).symm)
    · refine (((LiftCategory.baseChange _ _ _).obj _).property).trans (Eq.trans ?_
        ((Category.assoc _ _ _).trans (congrArg (weightedNerve.map _ ≫ ·)
          (IsPullback.lift_snd _ _ _ _))).symm)
      exact (weightedNerve.map_π _).symm
  let μ : c₀ ⟶ c₁ := eqToHom e₀ ≫ l' ≫ eqToHom e₁
  have hμ : IsIso μ := inferInstance
  have hμl : Arrow.mk μ = Arrow.mk l' := arrow_eqToHom_comp_comp e₀ l' e₁
  obtain ⟨χ, hχ, hχμ⟩ := LiftCategory.exists_homClass_eq (inv μ)
  -- Rectification.
  obtain ⟨P, v, p, g, hp, hvp, hvg, G', H₁, H₂, ⟨hH₁, hH₁', hvH₁⟩, hH₂, hH₂', hvH₂⟩ :=
    exists_rectification_of_homotopy (Functor.whiskerLeft _ m) f Gt χ hχ
      (LiftCategory.isEquivalence_component_of_isIso (hH := hχ) (hχμ ▸ inferInstance))
  have := hp.1
  have hG' : G' ≫ weightedNerve.π X = weightedNerve.π P := by
    rw [← H₂.h₀, Category.assoc, hH₂, ι₀_fst_assoc]
  let o₁ : LiftCategory (weightedNerve.π X) (weightedNerve.π P) :=
    .of (weightedNerve.map p ≫ Gt.hom) (by rw [Category.assoc, Gt.hom_comp, weightedNerve.map_π])
  let o₂ : LiftCategory (weightedNerve.π X) (weightedNerve.π P) := .of G' hG'
  let o₃ : LiftCategory (weightedNerve.π X) (weightedNerve.π P) :=
    .of (weightedNerve.map g) (weightedNerve.map_π g)
  let γ₁ : o₁ ⟶ o₂ := LiftCategory.homClass H₁ hH₁
  let γ₂ : o₂ ⟶ o₃ := LiftCategory.homClass H₂ hH₂
  have hγ₁ : IsIso γ₁ := LiftCategory.isIso_homClass (a := o₁) (b := o₂) H₁ hH₁ hH₁'
  have hγ₂ : IsIso γ₂ := LiftCategory.isIso_homClass (a := o₂) (b := o₃) H₂ hH₂ hH₂'
  let γ := γ₁ ≫ γ₂
  have hγ : IsIso γ := inferInstance
  -- The restriction of the equivalence to the family `V`.
  let pv := LiftCategory.precomp (weightedNerve.map v) (weightedNerve.π X) (weightedNerve.map_π v)
  have hv₂ : weightedNerve.map v ≫ G' = weightedNerve.map f := by
    have h₀ := congrArg (ι₀ ≫ ·) hvH₂
    rwa [ι₀_comp_assoc, H₂.h₀, ι₀_fst_assoc] at h₀
  have hγv : Arrow.mk (pv.map γ) = Arrow.mk (inv μ) := by
    have h₀ : pv.obj o₂ = pv.obj o₃ :=
      Subtype.ext (hv₂.trans (by rw [← hvg, weightedNerve.map_comp]; rfl))
    have h₂ : pv.map γ₂ = eqToHom h₀ :=
      (LiftCategory.precomp_map_homClass (a := o₂) (b := o₃) _ _ H₂ hH₂).trans
        (LiftCategory.homClass_eq_eqToHom _ _ _ ((Homotopy.precomp_h _ _).trans
          (hvH₂.trans (congrArg (fst _ _ ≫ ·) hv₂.symm))))
    have h₁ : Arrow.mk (pv.map γ₁) = Arrow.mk (inv μ) := by
      rw [← hχμ]
      refine (congrArg Arrow.mk (LiftCategory.precomp_map_homClass (a := o₁) (b := o₂) _ _ H₁
        hH₁)).trans (LiftCategory.arrow_homClass_eq ?_ hv₂ _ _
          ((Homotopy.precomp_h _ _).trans hvH₁))
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Gt.hom) ?_)
      rw [← hvp, weightedNerve.map_comp]
    exact (congrArg Arrow.mk ((pv.map_comp γ₁ γ₂).trans (congrArg (pv.map γ₁ ≫ ·) h₂))).trans
      ((arrow_comp_eqToHom _ _).trans h₁)
  -- The map of algebras in the family `P`.
  let x := (LiftCategory.push (weightedNerve.map v) (weightedNerve.map_π v) (𝟙 _)).obj
    ((constantLift T V).obj a)
  have hx : (LiftCategory.push (weightedNerve.map p) (weightedNerve.map_π p) (𝟙 _)).obj x =
      (constantLift T M).obj ((LiftCategory.push F.hom F.hom_comp _).obj a) := by
    refine Subtype.ext (Eq.trans ?_ (constantLift_obj_comp m F.hom hF F.hom_comp a))
    rw [← hvp, weightedNerve.map_comp]
    exact Category.assoc _ _ _
  have := hp.isEquivalence_push_map (𝟙 _)
  obtain ⟨d, ψ, hψ⟩ := exists_map_agreeUpToTarget
    (LiftCategory.push (weightedNerve.map p) (weightedNerve.map_π p) (𝟙 _)) x hx
      ((constantLift T M).map φM)
  refine ⟨P, v, p, g, hp, hvp, hvg, ?_, d, ψ, ?_, hψ, ?_⟩
  · intro k c hk hc
    have h₁ : IsColimitCocone (c ≫ weightedNerve.map p) := by
      have h := hp.isFiberwiseEquivalence.isCategoricalEquivalence.isColimitCocone_comp_iff c
      rw [ObjectProperty.homMk_hom, weightedNerve.mapCoCartesianFunctor_hom] at h
      exact h.2 hc
    have h₂ : IsColimitCocone (c ≫ weightedNerve.map p ≫ Gt.hom) :=
      CoCartesianFunctor.preservesFiberwiseRealizations_iff.1
        (sectionMonoid.preservesFiberwiseRealizations_transpose sM hM.hasFiberwiseColimits_π hXr hG)
          (nerveEquiv.symm k) _ (by rw [Category.assoc, weightedNerve.map_π, hk]) h₁
    have h₃ := (EquivalentFunctors.of_homotopy H₁ hH₁').trans
      (EquivalentFunctors.of_homotopy H₂ hH₂')
    exact (h₃.comp_left c).isColimitCocone_iff.1 h₂
  · obtain ⟨-, θ', -⟩ := hψ
    have h₁ : IsCoCartesianLift (weightedNerve.π _) ((constantLift T M).obj b).val := fun _ _ e ↦
      LiftCategory.isCoCartesian_map_baseChange _ _ _ e (hb _)
    intro _ _ e
    refine (hp.isFiberwiseEquivalence.isCoCartesian_map_iff _).1 ?_
    refine (h₁.of_isIso θ'.inv e).of_edge_eq (congrArg
      (fun K ↦ (d.val ≫ K).app (op ⦋1⦌) e.edge) (weightedNerve.mapCoCartesianFunctor_hom p).symm)
  · -- The interchange law.
    have h₁ := LiftCategory.push_map_comp_precomp_map γ ψ
    let α := (LiftCategory.precomp x.val (weightedNerve.π X) x.property).map γ
    let β := (LiftCategory.precomp d.val (weightedNerve.π X) d.property).map γ
    have hα : IsIso α := inferInstance
    have hβ : IsIso β := inferInstance
    refine (agreeUpToTarget_of_square (α := α) (β := β) h₁).trans ?_
    let cV := (constantLift T V).obj a
    let κ := LiftCategory.precomp cV.val (weightedNerve.π X) cV.property
    have hαμ : Arrow.mk (inv α) = Arrow.mk (sectionMonoid.transposeSection.map
        ((LiftCategory.precomp a.val _ a.property).map l)) := by
      have h₂ : Arrow.mk α = Arrow.mk (κ.map (inv μ)) :=
        (congrArg Arrow.mk (LiftCategory.precomp_map_precomp_map (weightedNerve.map v)
          (weightedNerve.map_π v) cV.val cV.property γ).symm).trans (κ.arrow_map_eq hγv)
      have h₃ : inv (κ.map (inv μ)) = κ.map μ := by rw [← Functor.map_inv, IsIso.inv_inv]
      exact (arrow_inv_eq h₂).trans ((congrArg Arrow.mk h₃).trans ((κ.arrow_map_eq hμl).trans
        (sectionMonoid.arrow_transposeSection_precomp sV a l).symm))
    have h₄ : AgreeUpToTarget ((LiftCategory.push o₁.val o₁.property (𝟙 _)).map ψ)
        (sectionMonoid.transposeSection.map ((LiftCategory.push G.hom G.hom_comp _).map φM)) := by
      refine (AgreeUpToTarget.of_arrow_eq (congrArg Arrow.mk (LiftCategory.push_map_push_map
        (weightedNerve.map p) (weightedNerve.map_π p) Gt.hom Gt.hom_comp ψ).symm)).trans
          ((hψ.map (LiftCategory.push Gt.hom Gt.hom_comp (𝟙 _))).trans
            (.of_arrow_eq (sectionMonoid.arrow_transposeLift_push sM _ _ G φM).symm))
    refine (h₄.comp_left hαμ).trans ((AgreeUpToTarget.of_arrow_eq (congrArg Arrow.mk
      (sectionMonoid.transposeSection.map_comp _ _).symm)).trans ?_)
    refine ((AgreeUpToTarget.comp_isIso _ θ).map sectionMonoid.transposeSection).trans ?_
    refine (AgreeUpToTarget.of_arrow_eq (congrArg (fun k ↦ Arrow.mk
      (sectionMonoid.transposeSection.map k)) hθ)).trans ((AgreeUpToTarget.of_arrow_eq hψΓ).trans
        (.of_arrow_eq ?_))
    exact (congrArg Arrow.mk (congrArg (eqToHom ha ≫ ·) (Category.comp_id φ).symm)).trans
      (arrow_eqToHom_comp_comp ha φ rfl)

end SSet

end
