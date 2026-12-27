/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.LocalEquivalence

/-!
# Products of colimit sketches

The *product* of two colimit sketches `Z` and `X` has the distinguished cocones which are
distinguished in one variable and constant in the other. A functor on `Z ⊗ X` is continuous if and
only if it is continuous in each variable. So the continuous functors from `Z ⊗ X` to `D` are the
continuous functors from `X` to the quasicategory of continuous functors from `Z` to `D`. Hence the
product of a sketch with a local equivalence is a local equivalence.

## Main definitions

* `SSet.ColimitSketch.prod Z X`: the product of sketches.

## Main results

* `SSet.ColimitSketch.isContinuous_prod_iff`: continuity in each variable.
* `SSet.ColimitSketch.IsLocalEquivalence.prod`: products with a sketch preserve local equivalences.

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet.ColimitSketch

variable {ι : Type w'} {K : ι → SSet.{u}}

/-- A map from `L` to a product which is a cocone in one variable and constant in the other. -/
private lemma eq_comp_lift_const {L Z X : SSet.{u}} {φ : L ⟶ Z ⊗ X} {x : X _⦋0⦌}
    (h : φ ≫ snd _ _ = const x) : φ = (φ ≫ fst _ _) ≫ lift (𝟙 _) (const x) := by
  ext1 <;> simp [h]

private lemma eq_comp_const_lift {L Z X : SSet.{u}} {φ : L ⟶ Z ⊗ X} {z : Z _⦋0⦌}
    (h : φ ≫ fst _ _ = const z) : φ = (φ ≫ snd _ _) ≫ lift (const z) (𝟙 _) := by
  ext1 <;> simp [h]

/-- The product of two sketches: the distinguished cocones are distinguished in one variable and
constant in the other. -/
@[expose, simps]
def prod (Z X : ColimitSketch K) : ColimitSketch K where
  carrier := Z.carrier ⊗ X.carrier
  rel i φ := (Z.rel i (φ ≫ fst _ _) ∧ ∃ x, φ ≫ snd _ _ = const x) ∨
    ((∃ z, φ ≫ fst _ _ = const z) ∧ X.rel i (φ ≫ snd _ _))

/-- **Continuity in each variable.** -/
theorem isContinuous_prod_iff {Z X : ColimitSketch K} {D : SSet.{u}}
    (f : Z.carrier ⊗ X.carrier ⟶ D) : (prod Z X).IsContinuous f ↔
      (∀ x, Z.IsContinuous (lift (𝟙 _) (const x) ≫ f)) ∧
        ∀ z, X.IsContinuous (lift (const z) (𝟙 _) ≫ f) := by
  refine ⟨fun h ↦ ⟨fun x i φ hφ ↦ ?_, fun z i φ hφ ↦ ?_⟩, fun ⟨h₁, h₂⟩ i φ hφ ↦ ?_⟩
  · rw [← Category.assoc]
    refine h i _ (.inl ⟨by simpa using hφ, x, by simp⟩)
  · rw [← Category.assoc]
    refine h i _ (.inr ⟨⟨z, by simp⟩, by simpa using hφ⟩)
  · obtain ⟨hφ, x, hx⟩ | ⟨⟨z, hz⟩, hφ⟩ := hφ
    · have := h₁ x i _ hφ
      rwa [← Category.assoc, ← eq_comp_lift_const hx] at this
    · have := h₂ z i _ hφ
      rwa [← Category.assoc, ← eq_comp_const_lift hz] at this

section Associativity

variable {A B B' S T D : SSet.{u}}

private lemma lift_const_assoc_inv (a : A _⦋0⦌) (g : (A ⊗ B) ⊗ T ⟶ D) (b : B _⦋0⦌) :
    lift (const b) (𝟙 T) ≫ lift (const a) (𝟙 _) ≫ (α_ _ _ _).inv ≫ g =
      lift (const ((a, b) : (A ⊗ B) _⦋0⦌)) (𝟙 T) ≫ g :=
  rfl

private lemma lift_const_assoc_inv' (a : A _⦋0⦌) (g : (A ⊗ B) ⊗ T ⟶ D) (t : T _⦋0⦌) :
    lift (𝟙 B) (const t) ≫ lift (const a) (𝟙 _) ≫ (α_ _ _ _).inv ≫ g =
      lift (const a) (𝟙 B) ≫ lift (𝟙 _) (const t) ≫ g :=
  rfl

private lemma lift_const_assoc_hom (g : A ⊗ B ⊗ T ⟶ D) (b : B _⦋0⦌) (t : T _⦋0⦌) :
    lift (𝟙 A) (const b) ≫ lift (𝟙 _) (const t) ≫ (α_ _ _ _).hom ≫ g =
      lift (𝟙 A) (const ((b, t) : (B ⊗ T) _⦋0⦌)) ≫ g :=
  rfl

private lemma curry_square {j : S ⟶ T} {k : B ⟶ B'} {g : (A ⊗ B) ⊗ T ⟶ D}
    {h : (A ⊗ B') ⊗ S ⟶ D} (w : (A ⊗ B) ◁ j ≫ g = (A ◁ k) ▷ S ≫ h) :
    B ◁ j ≫ curry ((α_ A B T).inv ≫ g) = k ▷ S ≫ curry ((α_ A B' S).inv ≫ h) := by
  rw [← curry_natural_left, ← curry_natural_left]
  congr 1
  simpa using (α_ _ _ _).inv ≫= w

private lemma whiskerLeft_uncurry (j : S ⟶ T) (l : B ⊗ T ⟶ (ihom A).obj D) :
    (A ⊗ B) ◁ j ≫ (α_ A B T).hom ≫ uncurry l = (α_ A B S).hom ≫ uncurry (B ◁ j ≫ l) := by
  rw [uncurry_natural_left]
  simp

private lemma whiskerRight_uncurry (k : B ⟶ B') (l : B' ⊗ T ⟶ (ihom A).obj D) :
    (A ◁ k) ▷ T ≫ (α_ A B' T).hom ≫ uncurry l = (α_ A B T).hom ≫ uncurry (k ▷ T ≫ l) := by
  rw [uncurry_natural_left]
  simp

end Associativity

section Currying

variable {Z X : ColimitSketch K} {D : SSet.{u}} {T : SSet.{u}}

/-- A family of functors on `Z ⊗ X` which are continuous in the first variable, as a family of
functors on `X` with values in the continuous functors on `Z`. -/
private lemma exists_curry (g : (Z.carrier ⊗ X.carrier) ⊗ T ⟶ D)
    (hg : ∀ t : T _⦋0⦌, (prod Z X).IsContinuous (lift (𝟙 (Z.carrier ⊗ X.carrier)) (const t) ≫ g)) :
    ∃ g' : X.carrier ⊗ T ⟶ (Z.functors D : SSet),
      g' ≫ (Z.functors D).ι = curry ((α_ _ _ _).inv ≫ g) := by
  refine ⟨Subcomplex.lift _ ((range_le_fullEnhancedSubcategory_iff _ _).2 fun ⟨x, t⟩ ↦ ?_),
    Subcomplex.lift_ι _ _⟩
  rw [ihomObj₀Equiv_app, uncurry_curry]
  have h := ((isContinuous_prod_iff _).1 (hg t)).1 x
  have h' : lift (𝟙 Z.carrier) (const ((x, t) : (X.carrier ⊗ T) _⦋0⦌)) ≫ (α_ _ _ _).inv ≫ g =
      lift (𝟙 _) (const x) ≫ lift (𝟙 _) (const t) ≫ g := rfl
  rwa [h']

private lemma comp_evalAt (g' : X.carrier ⊗ T ⟶ (Z.functors D : SSet)) (z : Z.carrier _⦋0⦌) :
    g' ≫ (Z.functors D).ι ≫ evalAt z D =
      lift (const z) (𝟙 _) ≫ uncurry (g' ≫ (Z.functors D).ι) := by
  rw [← curry_evalAt, curry_uncurry, Category.assoc]

variable [D.Quasicategory]

private lemma isContinuous_iff_curry (hD : HasColimitsOfShapes K D)
    (g' : X.carrier ⊗ T ⟶ (Z.functors D : SSet)) (t : T _⦋0⦌) :
    X.IsContinuous (lift (𝟙 _) (const t) ≫ g') ↔ (prod Z X).IsContinuous
      (lift (𝟙 (Z.carrier ⊗ X.carrier)) (const t) ≫ (α_ _ _ _).hom ≫
        uncurry (g' ≫ (Z.functors D).ι)) := by
  refine .trans ?_ (isContinuous_prod_iff _).symm
  have h (z : Z.carrier _⦋0⦌) : (lift (𝟙 X.carrier) (const t) ≫ g') ≫ (Z.functors D).ι ≫
      evalAt z D = lift (const z) (𝟙 _) ≫ lift (𝟙 _) (const t) ≫ (α_ _ _ _).hom ≫
        uncurry (g' ≫ (Z.functors D).ι) := by
    rw [Category.assoc, comp_evalAt]
    rfl
  constructor
  · refine fun hg ↦ ⟨fun x ↦ ?_, fun z ↦ (h z).subst (motive := X.IsContinuous) ?_⟩
    · have h' := isContinuous_functors (g'.app _ (x, t))
      have h₂ : (g'.app _ (x, t)).val = (g' ≫ (Z.functors D).ι).app _ (x, t) := rfl
      rw [h₂, ihomObj₀Equiv_app] at h'
      exact (lift_const_assoc_hom _ x t).symm.subst (motive := Z.IsContinuous) h'
    · intro i φ hφ
      rw [← Category.assoc]
      exact (isColimitCocone_iff_forall_evalAt hD _).1 (hg i φ hφ) z
  · refine fun ⟨_, hg⟩ i φ hφ ↦ (isColimitCocone_iff_forall_evalAt hD _).2 fun z ↦ ?_
    have := (h z).symm.subst (motive := X.IsContinuous) (hg z) i φ hφ
    rwa [← Category.assoc] at this

end Currying

/-- **Products preserve local equivalences.** -/
theorem IsLocalEquivalence.prod (Z : ColimitSketch K) {X Y : ColimitSketch K}
    {k : X.carrier ⟶ Y.carrier} (hk : IsLocalEquivalence k) :
    IsLocalEquivalence (X := Z.prod X) (Y := Z.prod Y) (Z.carrier ◁ k) where
  isContinuous_comp hD f hf := by
    refine (isContinuous_prod_iff _).2 ⟨fun x ↦ ?_, fun z ↦ ?_⟩
    · have h : lift (𝟙 Z.carrier) (const x) ≫ Z.carrier ◁ k = lift (𝟙 _) (const (k.app _ x)) := by
        rw [lift_whiskerLeft, const_comp]
      exact (congrArg _ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) h))).mpr
        (((isContinuous_prod_iff _).1 hf).1 _)
    · have := hk.isContinuous_comp hD (((isContinuous_prod_iff _).1 hf).2 z)
      have h : lift (const z) (𝟙 X.carrier) ≫ Z.carrier ◁ k = k ≫ lift (const z) (𝟙 _) := by
        rw [lift_whiskerLeft, Category.id_comp, comp_lift, comp_const, Category.comp_id]
      exact (congrArg _ ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ f) h).trans (Category.assoc _ _ _)))).mpr this
  exists_extension {D} _ hD S T j _ g h w hg hh := by
    obtain ⟨g', hg'⟩ := exists_curry (Z := Z) (X := X) g hg
    obtain ⟨h', hh'⟩ := exists_curry (Z := Z) (X := Y) h hh
    have hg₂ : (α_ _ _ _).hom ≫ uncurry (g' ≫ (Z.functors D).ι) = g := by
      rw [hg', uncurry_curry]
      exact Iso.hom_inv_id_assoc _ _
    have hh₂ : (α_ _ _ _).hom ≫ uncurry (h' ≫ (Z.functors D).ι) = h := by
      rw [hh', uncurry_curry]
      exact Iso.hom_inv_id_assoc _ _
    obtain ⟨l, hl₁, hl₂, hl₃⟩ := hk.exists_extension (hasColimitsOfShapes_functors hD) j g' h' (by
        rw [← cancel_mono (Z.functors D).ι, Category.assoc, hg', Category.assoc, hh']
        exact curry_square w) (fun t ↦ (isContinuous_iff_curry hD g' t).2 (by
          rw [hg₂]; exact hg t))
      fun s ↦ (isContinuous_iff_curry hD h' s).2 (by rw [hh₂]; exact hh s)
    refine ⟨(α_ _ _ _).hom ≫ uncurry (l ≫ (Z.functors D).ι),
      (whiskerLeft_uncurry j _).trans (.trans ?_ hh₂),
      (whiskerRight_uncurry k _).trans (.trans ?_ hg₂),
      fun t ↦ (isContinuous_iff_curry hD l t).1 (hl₃ t)⟩
    · rw [← hl₁, Category.assoc]
    · rw [← hl₂, Category.assoc]
  isEquivalence {D} _ hD T g hg e he y := by
    obtain ⟨z, y⟩ := y
    have := hk.isEquivalence hD (lift (const z) (𝟙 _) ≫ (α_ _ _ _).inv ≫ g) (fun t ↦
      (lift_const_assoc_inv' z g t).symm.subst (motive := Y.IsContinuous)
        (((isContinuous_prod_iff _).1 (hg t)).2 z)) e (fun x ↦ he (z, x)) y
    exact this

end SSet.ColimitSketch

end
