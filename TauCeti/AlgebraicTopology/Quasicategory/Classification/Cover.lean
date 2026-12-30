/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Classification.Restriction
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MultilinearReplacement

/-!
# Strict families are local on the base

Let `X` be a diagram of simplicial sets indexed by the simplices of `Z`. If every simplex of `Z`
comes from a simplicial set `W` over `Z` for which the restriction of `X` to `W` is levelwise
equivalent to a strict family of `κ`-presentable symmetric monoidal quasicategories, then `X` is
such a family.

## Main definitions and results

* `SSet.PresentableFamily.ofIsLevelwiseEquivalence`: transport along a levelwise equivalence.
* `SSet.PresentableFamily.ofCover`: descent.
* `SSet.PresentableFamily.preservesCompactObjects_ofCover`

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti

open scoped Prod

namespace SSet

open QCat MultilinearOperators

/-- A morphism to the image of a simplex of `W` comes from a morphism of simplices of `W`. -/
lemma SimplexIndex.exists_map_eq {W Z : SSet.{w}} (f : W ⟶ Z) {t : SimplexIndex Z}
    {y : SimplexIndex W} (g : t ⟶ (map f).obj y) :
    ∃ (x : SimplexIndex W) (g' : x ⟶ y) (h : t = (map f).obj x),
      g = eqToHom h ≫ (map f).map g' := by
  let x : SimplexIndex W := ofSimplex (W.map (Hom.op g) y.val)
  have h : f.app _ x.val = t.val :=
    (NatTrans.naturality_apply f (Hom.op g) y.val).trans (Hom.map_val g)
  have h' : t = (map f).obj x := congrArg (ofSimplex (X := Z)) h.symm
  refine ⟨x, homMk (Hom.op g) rfl, h', ?_⟩
  have key {t' : SimplexIndex Z} (e : t = t') (g' : t' ⟶ (map f).obj y)
      (hg : HEq (Hom.op g) (Hom.op g')) : g = eqToHom e ≫ g' := by
    subst e
    exact (hom_ext (eq_of_heq hg)).trans (Category.id_comp _).symm
  exact key h' _ HEq.rfl

namespace PresentableFamily

variable {κ : Cardinal.{w}} {K : SSet.{w + 1}}

section transport

variable (H : PresentableFamily κ K) {Y : FinPointed.{w + 1} × SimplexIndex K ⥤ SSet.{w + 1}}
  {θ : Y ⟶ H.functor} (hθ : IsLevelwiseEquivalence θ)

include hθ

/-- **Transport of strict families** along levelwise equivalences. -/
@[expose, simps functor]
def ofIsLevelwiseEquivalence : PresentableFamily κ K :=
  have hY := hθ.1
  have h (l) : IsCategoricalEquivalence (X := ⟨Y.obj l, inferInstance⟩)
      (Y := ⟨H.functor.obj l, inferInstance⟩) (ObjectProperty.homMk (θ.app l)) := hθ.2.2 l
  { functor := Y
    quasicategory := hY
    isSegalDiagram t := IsSegalDiagram.of_natTrans
      ((CategoryTheory.Prod.sectL _ t).whiskerLeft θ) (fun _ ↦ h _) (H.isSegalDiagram t)
    presentable t := by
      obtain ⟨_, h₁, h₂⟩ := H.presentable t
      have : IsPresentable.{w, w + 1} (H.functor.obj (.mk 1, t)) :=
        cardinalPresentableObjects.isPresentable (κ := κ) ⟨h₁, h₂⟩
      exact ⟨hY _, ((h _).isCardinalAccessible_iff κ).2 h₁,
        (((h _).isPresentable_iff.{w, w + 1}).2 this).toHasColimitsOfSize⟩
    isMultilinearFamily := by
      refine ⟨fun t ↦ ?_, fun {t t'} g ↦ ?_⟩
      · have h₁ : MultilinearDiagram.IsReplacement (monoidDiagram (monoidFamily.member H.functor t))
            (S' := monoidFamily.member Y t) (A' := fun _ _ ↦ Y.obj (.mk 1, t))
            (fun _ i ↦ Y.map (FinPointed.ρ i ×ₘ 𝟙 t))
            ((CategoryTheory.Prod.sectL _ t).whiskerLeft θ) (fun _ _ ↦ θ.app (.mk 1, t)) :=
          ⟨fun _ ↦ h _, fun _ _ ↦ h _, fun _ _ ↦ .of_eq (θ.naturality _)⟩
        exact h₁.isMultilinear (H.isMultilinearFamily.isMultilinearMonoid t)
      · refine .of_comp_right (Y := ⟨Y.obj (.mk 1, t'), inferInstance⟩)
          (Z := ⟨H.functor.obj (.mk 1, t'), inferInstance⟩) (h (.mk 1, t')) ?_
        exact (congrArg (PreservesColimitsOfShapes _) (θ.naturality _)).mpr
          (((h (.mk 1, t)).preservesColimitsOfShapes _).comp
            (H.isMultilinearFamily.preservesColimitsOfShapes g))
    isCategoricalEquivalence_transition {t t'} g hg := by
      refine .of_comp_right (h (.mk 1, t')) ?_
      have h₁ := (h (.mk 1, t)).comp (H.isCategoricalEquivalence_transition g hg)
      exact (congrArg IsCategoricalEquivalence (ObjectProperty.hom_ext _ (θ.naturality _))).mpr h₁ }

lemma preservesCompactObjects_ofIsLevelwiseEquivalence (hH : H.PreservesCompactObjects) :
    (H.ofIsLevelwiseEquivalence hθ).PreservesCompactObjects := by
  have hY := hθ.1
  have h (l) : IsCategoricalEquivalence (X := ⟨Y.obj l, inferInstance⟩)
      (Y := ⟨H.functor.obj l, inferInstance⟩) (ObjectProperty.homMk (θ.app l)) := hθ.2.2 l
  intro l l' β x hx j
  refine ((h (.mk 1, l'.2)).isCardinalCompact_iff _ κ).1 ?_
  have h₁ (i) : IsCardinalCompact
      ((H.functor.map (FinPointed.ρ i ×ₘ 𝟙 l.2)).app _ ((θ.app l).app _ x)) κ :=
    (congrArg (IsCardinalCompact · κ)
      (congrArg (fun f ↦ f.app (op ⦋0⦌) x) (θ.naturality (FinPointed.ρ i ×ₘ 𝟙 l.2)))).mp
      (((h (.mk 1, l.2)).isCardinalCompact_iff _ κ).2 (hx i))
  refine (congrArg (IsCardinalCompact · κ) ?_).mp (hH β ((θ.app l).app _ x) h₁ j)
  exact ((congrArg (fun f ↦ (H.functor.map (FinPointed.ρ j ×ₘ 𝟙 l'.2)).app (op ⦋0⦌)
    (f.app (op ⦋0⦌) x)) (θ.naturality β)).symm.trans
      (congrArg (fun f ↦ f.app (op ⦋0⦌) ((Y.map β).app _ x))
        (θ.naturality (FinPointed.ρ j ×ₘ 𝟙 l'.2))).symm)

end transport

section cover

variable {Z : SSet.{w + 1}} (X : FinPointed.{w + 1} × SimplexIndex Z ⥤ SSet.{w + 1})

/-- The diagram `X` is, near every simplex, levelwise equivalent to a strict family. -/
@[expose]
def IsLocallyPresentable (κ : Cardinal.{w}) : Prop :=
  ∀ t : SimplexIndex Z, ∃ (W : SSet.{w + 1}) (f : W ⟶ Z) (s : SimplexIndex W)
    (H : PresentableFamily κ W)
    (θ : (𝟭 FinPointed.{w + 1}).prod (SimplexIndex.map f) ⋙ X ⟶ H.functor),
      IsLevelwiseEquivalence θ ∧ H.PreservesCompactObjects ∧ (SimplexIndex.map f).obj s = t

variable {X} (hX : IsLocallyPresentable X κ)

include hX

lemma IsLocallyPresentable.quasicategory (l) : Quasicategory (X.obj l) := by
  obtain ⟨n, t⟩ := l
  obtain ⟨W, f, s, H, θ, hθ, _, rfl⟩ := hX t
  exact hθ.1 (n, s)

/-- **Descent for strict families.** -/
@[expose, simps functor]
def ofCover : PresentableFamily κ Z where
  functor := X
  quasicategory := hX.quasicategory
  isSegalDiagram t := by
    obtain ⟨W, f, s, H, θ, hθ, _, rfl⟩ := hX t
    exact (H.ofIsLevelwiseEquivalence hθ).isSegalDiagram s
  presentable t := by
    obtain ⟨W, f, s, H, θ, hθ, _, rfl⟩ := hX t
    exact (H.ofIsLevelwiseEquivalence hθ).presentable s
  isMultilinearFamily := by
    have := hX.quasicategory
    refine ⟨fun t ↦ ?_, fun {t t'} g ↦ ?_⟩
    · obtain ⟨W, f, s, H, θ, hθ, _, rfl⟩ := hX t
      exact (H.ofIsLevelwiseEquivalence hθ).isMultilinearFamily.isMultilinearMonoid s
    · obtain ⟨W, f, s, H, θ, hθ, _, rfl⟩ := hX t'
      obtain ⟨x, g', rfl, rfl⟩ := SimplexIndex.exists_map_eq f g
      rw [eqToHom_refl, Category.id_comp]
      exact (H.ofIsLevelwiseEquivalence hθ).isMultilinearFamily.preservesColimitsOfShapes g'
  isCategoricalEquivalence_transition {t t'} g hg := by
    obtain ⟨W, f, s, H, θ, hθ, _, rfl⟩ := hX t'
    obtain ⟨x, g', rfl, h⟩ := SimplexIndex.exists_map_eq f g
    rw [eqToHom_refl, Category.id_comp] at h
    subst h
    exact (H.ofIsLevelwiseEquivalence hθ).isCategoricalEquivalence_transition g' hg

lemma preservesCompactObjects_ofCover : (ofCover hX).PreservesCompactObjects := by
  rintro ⟨n, t⟩ ⟨n', t'⟩ ⟨β, g⟩ x hx j
  obtain ⟨W, f, s, H, θ, hθ, hH, rfl⟩ := hX t'
  change t ⟶ (SimplexIndex.map f).obj s at g
  obtain ⟨y, g', rfl, h⟩ := SimplexIndex.exists_map_eq f g
  rw [eqToHom_refl, Category.id_comp] at h
  subst h
  exact H.preservesCompactObjects_ofIsLevelwiseEquivalence hθ hH
    (l := (n, y)) (l' := (n', s)) (β ×ₘ g') x hx j

end cover

end PresentableFamily

end SSet

end
