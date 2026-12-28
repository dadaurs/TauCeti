/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.OppositeProduct
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.RestrictionEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Pushforward
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Sketches whose continuous functors are determined by one value

Let `Y` be a simplicial set with distinguished cocones and let `s` be a vertex of `Y`. Suppose that
the continuous functors from `Y` to the quasicategory of continuous functors `X ⟶ D` are determined
by their value at `s`. Then a functor `X ⊗ Y ⟶ D` which is continuous in each variable is determined
by its restriction to `X × {s}`.

## Main results

* `SSet.ColimitSketch.isRestrictionEquivalence_lift_const`: the inclusion of `X × {s}` into
  `X ⊗ Y` is a restriction equivalence.
* `SSet.ColimitSketch.isRestrictionEquivalence_opInclusion`: the corresponding statement for the
  opposites of classes of cones.

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w' w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  MorphismProperty

namespace SSet

/-- Evaluating the curried form of a functor of two variables in the second variable is restriction
along the inclusion of `A × {b}`. -/
@[reassoc]
lemma ihomCurryIso_hom_comp_evalAt_eq_pre {A B C : SSet.{u}} (b : B _⦋0⦌) :
    (ihomCurryIso A B C).hom ≫ evalAt b _ = (pre (lift (𝟙 A) (const b))).app C := by
  apply uncurry_injective
  have h {K T Z : SSet.{u}} (x : K _⦋0⦌) (f : T ⟶ (ihom K).obj Z) :
      f ≫ evalAt x Z = lift (const x) (𝟙 _) ≫ uncurry f := by
    rw [← curry_evalAt, curry_uncurry]
  have h' := uncurry_uncurry_comp_ihomCurryIso_hom (A := A) (B := B) (Z := C) (𝟙 _)
  rw [Category.id_comp, uncurry_id_eq_ev] at h'
  rw [h, uncurry_natural_left, h', uncurry_pre, ← Category.assoc]
  rfl

namespace ColimitSketch

open QCat

variable {ι : Type w'} {K : ι → SSet.{u}} (X Y : ColimitSketch K) {D : SSet.{u}} [D.Quasicategory]

/-- **Functors of two variables which are determined by one value in the second variable.** If
evaluation at `s` is a trivial fibration from the continuous functors `Y ⟶ Fun(X, D)` with
continuous values to the continuous functors `X ⟶ D`, then the inclusion of `X × {s}` into `X ⊗ Y`
is a restriction equivalence. -/
theorem isRestrictionEquivalence_lift_const (hD : HasColimitsOfShapes K D) (s : Y.carrier _⦋0⦌)
    (hs : (monomorphisms SSet.{u}).rlp
      ((Y.functors (X.functors D : SSet)).ι ≫ evalAt s (X.functors D : SSet))) :
    IsRestrictionEquivalence X (X.prod Y) (lift (𝟙 X.carrier) (const s)) D := by
  have h (f : (X.prod Y).carrier ⟶ D) (hf : (X.prod Y).IsContinuous f) :
      X.IsContinuous (lift (𝟙 X.carrier) (const s) ≫ f) := ((isContinuous_prod_iff _).1 hf).1 s
  have h' : restrictFunctors (X := X) (Y := X.prod Y) (lift (𝟙 X.carrier) (const s)) h =
      (curryIso X Y hD).hom ≫ (Y.functors (X.functors D : SSet)).ι ≫ evalAt s _ := by
    rw [← cancel_mono (X.functors D).ι, Category.assoc, Category.assoc, ← ihom_map_evalAt]
    refine (restrictFunctors_ι (X := X) (Y := X.prod Y) _ h).trans
      (.trans (b := (((X.prod Y).functors D).ι ≫ (ihomCurryIso X.carrier Y.carrier D).hom) ≫
        evalAt s _) ?_ ?_)
    rotate_left
    · exact ((congrArg (· ≫ evalAt s _) (curryIso_hom_curriedι X Y hD)).symm.trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
    · exact (congrArg (_ ≫ ·) (ihomCurryIso_hom_comp_evalAt_eq_pre s).symm).trans
        (Category.assoc _ _ _).symm
  refine ⟨h, .of_rlp_monomorphisms ?_⟩
  have := (monomorphisms SSet.{u}).rlp.comp_mem _ _ (rlp_of_isIso _ (curryIso X Y hD).hom) hs
  exact h' ▸ this

end ColimitSketch

namespace ColimitSketch

variable {K L : SSet.{w + 1}} {W₁ : ConeClass K} {W₂ : ConeClass L}
  (h₁ : ∀ ⦃J : SSet.{w + 1}⦄ (q : J ⟶ K), (W₁ q).Nonempty → Small.{w} (Σ n : ℕ, J _⦋n⦌))
  (h₂ : ∀ ⦃J : SSet.{w + 1}⦄ (q : J ⟶ L), (W₂ q).Nonempty → Small.{w} (Σ n : ℕ, J _⦋n⦌))

/-- The inclusion of `L.op` in `(K ⊗ L).op` at a vertex of `K.op`. -/
@[expose]
def opInclusion (s : K.op _⦋0⦌) : L.op ⟶ (K ⊗ L).op :=
  (lift (const s) (𝟙 L.op) : L.op ⟶ K.op ⊗ L.op)

include h₁ h₂ in
private lemma isRestrictionEquivalence_id {D : SSet.{w + 1}} [D.Quasicategory] :
    IsRestrictionEquivalence ((ofCones.{w} W₁).prod (ofCones W₂)) (ofCones (W₁.prod W₂))
      (𝟙 (K.op ⊗ L.op)) D :=
  (IsWeakCategoricalEquivalence.of_isIso (𝟙 (K.op ⊗ L.op))).isRestrictionEquivalence
    (X := (ofCones.{w} W₁).prod (ofCones W₂)) (Y := ofCones (W₁.prod W₂)) fun f ↦
      (isContinuous_ofCones_prod_iff h₁ h₂ f).symm

include h₁ h₂ in
/-- **Omitting a factor of a product of limit sketches.** Suppose that the functors from `K.op` to
the continuous functors on `L.op` which take the opposites of the cones in `W₁` to colimit cocones
are determined by their value at `s`. Then the inclusion of `L.op` at `s` is a restriction
equivalence from the opposites of the cones in `W₂` to those of the cones in the product. -/
theorem isRestrictionEquivalence_opInclusion {D : SSet.{w + 1}} [D.Quasicategory]
    (hD : HasColimitsOfShapes smallShape.{w, w + 1} D) (s : K.op _⦋0⦌)
    (hs : (monomorphisms SSet.{w + 1}).rlp
      (((ofCones.{w} W₁).functors ((ofCones.{w} W₂).functors D : SSet)).ι ≫ evalAt s _)) :
    IsRestrictionEquivalence (ofCones.{w} W₂) (ofCones (W₁.prod W₂)) (opInclusion s) D := by
  have h : (lift (𝟙 L.op) (const s) ≫ (β_ L.op K.op).hom) ≫ 𝟙 (K.op ⊗ L.op) = opInclusion s := rfl
  exact h ▸ ((isRestrictionEquivalence_lift_const (ofCones W₂) (ofCones W₁) hD s hs).comp
    ((isLocalEquivalence_braiding (ofCones W₂) (ofCones W₁)).isRestrictionEquivalence hD)).comp
      (isRestrictionEquivalence_id h₁ h₂)

end ColimitSketch

end SSet
