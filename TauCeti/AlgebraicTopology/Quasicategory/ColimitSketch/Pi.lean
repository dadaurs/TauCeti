/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Product

/-!
# Finite products of colimit sketches

We define the product of a family of simplicial sets elementwise, so that maps out of products over
varying index types compose strictly. The product of a family of colimit sketches has the
distinguished cocones which are distinguished in one variable and constant in the others, so that a
continuous functor on it is a functor of several variables which is continuous in each variable.
Finite products of local equivalences are local equivalences.

## Main definitions

* `SSet.piObj X`: the elementwise product of a family of simplicial sets.
* `SSet.ColimitSketch.pi X`: the product of a family of sketches.

## Main results

* `SSet.ColimitSketch.IsLocalEquivalence.pi`: finite products of local equivalences.

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

namespace SSet

variable {J J' : Type}

/-- The elementwise product of a family of simplicial sets. -/
@[expose, simps]
def piObj (X : J → SSet.{u}) : SSet.{u} where
  obj n := ∀ j, (X j).obj n
  map f := ↾fun x j ↦ (X j).map f (x j)
  map_id n := by ext x j; simp
  map_comp f g := by ext x j; simp

variable {X Y Z : J → SSet.{u}}

/-- The projections of the elementwise product. -/
@[expose, simps]
def piObj.proj (X : J → SSet.{u}) (j : J) : piObj X ⟶ X j where
  app n := ↾fun x ↦ x j

/-- The map to the elementwise product given by its components. -/
@[expose, simps]
def piObj.lift {A : SSet.{u}} (f : ∀ j, A ⟶ X j) : A ⟶ piObj X where
  app n := ↾fun a j ↦ (f j).app n a
  naturality m n g := by ext a; funext j; exact NatTrans.naturality_apply (f j) g a

@[ext]
lemma piObj.hom_ext {A : SSet.{u}} {f g : A ⟶ piObj X} (h : ∀ j, f ≫ proj X j = g ≫ proj X j) :
    f = g := by
  ext n a
  funext j
  exact congrArg (fun k ↦ k.app n a) (h j)

@[reassoc (attr := simp)]
lemma piObj.lift_proj {A : SSet.{u}} (f : ∀ j, A ⟶ X j) (j : J) : lift f ≫ proj X j = f j := rfl

/-- The product of a family of maps. -/
abbrev piObj.map (f : ∀ j, X j ⟶ Y j) : piObj X ⟶ piObj Y := lift fun j ↦ proj X j ≫ f j

/-- Reindexing of an elementwise product. -/
abbrev piObj.reindex (r : J' → J) (X : J → SSet.{u}) : piObj X ⟶ piObj fun j ↦ X (r j) :=
  lift fun j ↦ proj X (r j)

lemma piObj.proj_eqToHom (X : J → SSet.{u}) {j j' : J} (h : j = j') :
    proj X j ≫ eqToHom (congrArg X h) = proj X j' := by
  subst h
  exact Category.comp_id _

/-- Reindexing along an equivalence is an isomorphism. -/
@[expose, simps]
def piObj.reindexIso (e : J' ≃ J) (X : J → SSet.{u}) : piObj X ≅ piObj fun j ↦ X (e j) where
  hom := reindex e X
  inv := lift fun j ↦ proj (fun j ↦ X (e j)) (e.symm j) ≫
    eqToHom (congrArg X (e.apply_symm_apply j))
  hom_inv_id := piObj.hom_ext fun j ↦ (proj_eqToHom X (e.apply_symm_apply j))
  inv_hom_id := piObj.hom_ext fun j ↦ proj_eqToHom (fun j ↦ X (e j)) (e.symm_apply_apply j)

lemma piObj.reindexIso_inv_proj (e : J' ≃ J) (X : J → SSet.{u}) (j : J') :
    (reindexIso e X).inv ≫ proj X (e j) = proj _ j :=
  proj_eqToHom (fun j ↦ X (e j)) (e.symm_apply_apply j)

/-- A product indexed by `Option J` is a binary product. -/
@[expose, simps]
def piObj.optionIso (X : Option J → SSet.{u}) :
    piObj X ≅ X none ⊗ piObj fun j ↦ X (some j) where
  hom := CartesianMonoidalCategory.lift (proj X none) (reindex some X)
  inv := lift fun j ↦ match j with
    | none => fst _ _
    | some j => snd _ _ ≫ proj _ j
  hom_inv_id := piObj.hom_ext fun j ↦ by cases j <;> rfl
  inv_hom_id := rfl

namespace ColimitSketch

variable {ι : Type w'} {K : ι → SSet.{u}}

/-- The product of a family of sketches: the distinguished cocones are distinguished in one variable
and constant in the others. -/
@[expose, simps]
def pi (X : J → ColimitSketch K) : ColimitSketch K where
  carrier := piObj fun j ↦ (X j).carrier
  rel i φ := ∃ j, (X j).rel i (φ ≫ piObj.proj _ j) ∧
    ∀ j', j' ≠ j → ∃ x, φ ≫ piObj.proj _ j' = const x

/-- Products with a sketch on the right preserve local equivalences. -/
theorem IsLocalEquivalence.prodRight {X Y : ColimitSketch K} {k : X.carrier ⟶ Y.carrier}
    (hk : IsLocalEquivalence k) (Z : ColimitSketch K) :
    IsLocalEquivalence (X := X.prod Z) (Y := Y.prod Z) (k ▷ Z.carrier) := by
  have h (X Z : ColimitSketch K) : IsLocalEquivalence (X := X.prod Z) (Y := Z.prod X)
      (β_ X.carrier Z.carrier).hom := by
    refine of_iso (X := X.prod Z) (Y := Z.prod X) (β_ X.carrier Z.carrier) ?_ ?_
    · rintro i φ (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      exacts [.inr ⟨h₂, h₁⟩, .inl ⟨h₂, h₁⟩]
    · rintro i φ (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      exacts [.inr ⟨h₂, h₁⟩, .inl ⟨h₂, h₁⟩]
  exact ((h X Z).comp (hk.prod Z)).comp (h Z Y)

private lemma isLocalEquivalence_reindex (e : J' ≃ J) (X : J → ColimitSketch K) :
    IsLocalEquivalence (X := pi X) (Y := pi fun j ↦ X (e j))
      (piObj.reindexIso e fun j ↦ (X j).carrier).hom ∧
    IsLocalEquivalence (X := pi fun j ↦ X (e j)) (Y := pi X)
      (piObj.reindexIso e fun j ↦ (X j).carrier).inv := by
  have h₁ (i) (φ : join (K i) Δ[0] ⟶ (pi X).carrier) (h : (pi X).rel i φ) :
      (pi fun j ↦ X (e j)).rel i (φ ≫ (piObj.reindexIso e fun j ↦ (X j).carrier).hom) := by
    obtain ⟨j, hj, hj'⟩ := h
    obtain ⟨j, rfl⟩ := e.surjective j
    exact ⟨j, hj, fun j' h ↦ hj' _ (e.injective.ne h)⟩
  have h₂ (i) (φ : join (K i) Δ[0] ⟶ (pi fun j ↦ X (e j)).carrier)
      (h : (pi fun j ↦ X (e j)).rel i φ) :
      (pi X).rel i (φ ≫ (piObj.reindexIso e fun j ↦ (X j).carrier).inv) := by
    obtain ⟨j, hj, hj'⟩ := h
    have key (j) : (φ ≫ (piObj.reindexIso e fun j ↦ (X j).carrier).inv) ≫ piObj.proj _ (e j) =
        φ ≫ piObj.proj _ j :=
      (Category.assoc _ _ _).trans (congrArg (φ ≫ ·) (piObj.reindexIso_inv_proj e _ j))
    refine ⟨e j, (congrArg _ (key j)).mpr hj, fun j' h ↦ ?_⟩
    obtain ⟨j', rfl⟩ := e.surjective j'
    obtain ⟨x, hx⟩ := hj' j' fun h' ↦ h (congrArg e h')
    exact ⟨x, (key j').trans hx⟩
  exact ⟨.of_iso (X := pi X) (Y := pi fun j ↦ X (e j))
      (piObj.reindexIso e fun j ↦ (X j).carrier) h₁ h₂,
    .of_iso (X := pi fun j ↦ X (e j)) (Y := pi X)
      (piObj.reindexIso e fun j ↦ (X j).carrier).symm h₂ h₁⟩

private lemma isLocalEquivalence_option (X : Option J → ColimitSketch K) :
    IsLocalEquivalence (X := pi X) (Y := (X none).prod (pi fun j ↦ X (some j)))
      (piObj.optionIso fun j ↦ (X j).carrier).hom ∧
    IsLocalEquivalence (X := (X none).prod (pi fun j ↦ X (some j))) (Y := pi X)
      (piObj.optionIso fun j ↦ (X j).carrier).inv := by
  have h₁ (i) (φ : join (K i) Δ[0] ⟶ (pi X).carrier) (h : (pi X).rel i φ) :
      ((X none).prod (pi fun j ↦ X (some j))).rel i
        (φ ≫ (piObj.optionIso fun j ↦ (X j).carrier).hom) := by
    obtain ⟨_ | j, hj, hj'⟩ := h
    · choose x hx using fun j : J ↦ hj' (some j) (by simp)
      exact .inl ⟨hj, x, piObj.hom_ext hx⟩
    · exact .inr ⟨hj' none (by simp), j, hj, fun j' h ↦ hj' _ (by simpa using h)⟩
  have h₂ (i) (φ : join (K i) Δ[0] ⟶ ((X none).prod (pi fun j ↦ X (some j))).carrier)
      (h : ((X none).prod (pi fun j ↦ X (some j))).rel i φ) :
      (pi X).rel i (φ ≫ (piObj.optionIso fun j ↦ (X j).carrier).inv) := by
    obtain ⟨hj, x, hx⟩ | ⟨hx, j, hj, hj'⟩ := h
    · refine ⟨none, hj, fun j' h ↦ ?_⟩
      obtain _ | j' := j'
      · exact (h rfl).elim
      · exact ⟨x j', congrArg (· ≫ piObj.proj _ j') hx⟩
    · refine ⟨some j, hj, fun j' h ↦ ?_⟩
      obtain _ | j' := j'
      · exact hx
      · exact hj' j' (by simpa using h)
  exact ⟨.of_iso (X := pi X) (Y := (X none).prod (pi fun j ↦ X (some j)))
      (piObj.optionIso fun j ↦ (X j).carrier) h₁ h₂,
    .of_iso (X := (X none).prod (pi fun j ↦ X (some j))) (Y := pi X)
      (piObj.optionIso fun j ↦ (X j).carrier).symm h₂ h₁⟩

/-- **Finite products of local equivalences are local equivalences.** -/
theorem IsLocalEquivalence.pi [Finite J] {X Y : J → ColimitSketch K}
    {k : ∀ j, (X j).carrier ⟶ (Y j).carrier} (hk : ∀ j, IsLocalEquivalence (k j)) :
    IsLocalEquivalence (X := .pi X) (Y := .pi Y) (piObj.map k) := by
  revert X Y k
  refine Finite.induction_empty_option (P := fun J ↦ ∀ {X Y : J → ColimitSketch K}
    {k : ∀ j, (X j).carrier ⟶ (Y j).carrier}, (∀ j, IsLocalEquivalence (k j)) →
    IsLocalEquivalence (X := .pi X) (Y := .pi Y) (piObj.map k)) ?_ ?_ ?_ J
  · intro J' J e ih X Y k hk
    have := ((isLocalEquivalence_reindex e X).1.comp
      (ih (X := fun j ↦ X (e j)) (Y := fun j ↦ Y (e j)) fun j ↦ hk (e j))).comp
        (isLocalEquivalence_reindex e Y).2
    refine (congrArg _ ?_).mpr this
    refine piObj.hom_ext fun j ↦ ?_
    obtain ⟨j, rfl⟩ := e.surjective j
    exact (congrArg ((piObj.reindexIso e fun j ↦ (X j).carrier).hom ≫ piObj.map (fun j ↦ k (e j)) ≫
      ·) (piObj.reindexIso_inv_proj e (fun j ↦ (Y j).carrier) j)).symm
  · intro X Y k _
    refine .of_iso (X := .pi X) (Y := .pi Y) ⟨piObj.map k, piObj.lift fun j ↦ j.elim,
      piObj.hom_ext fun j ↦ j.elim, piObj.hom_ext fun j ↦ j.elim⟩ ?_ ?_
    · rintro _ _ ⟨j, _⟩
      exact j.elim
    · rintro _ _ ⟨j, _⟩
      exact j.elim
  · intro J _ ih X Y k hk
    have := (((isLocalEquivalence_option X).1.comp
      ((ih (X := fun j ↦ X (some j)) (Y := fun j ↦ Y (some j)) fun j ↦ hk (some j)).prod
        (X none))).comp ((hk none).prodRight (.pi fun j ↦ Y (some j)))).comp
          (isLocalEquivalence_option Y).2
    refine (congrArg _ ?_).mpr this
    exact piObj.hom_ext fun j ↦ by cases j <;> rfl

end ColimitSketch

end SSet

end
