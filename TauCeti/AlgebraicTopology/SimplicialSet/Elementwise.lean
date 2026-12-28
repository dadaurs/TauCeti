/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import TauCeti.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import TauCeti.AlgebraicTopology.SimplicialSet.Discrete

/-!
# Elementwise products and coproducts of simplicial sets

We define the product and the coproduct of a family of simplicial sets elementwise: an `n`-simplex
of the product is a family of `n`-simplices, and an `n`-simplex of the coproduct is an index
together with an `n`-simplex. These models compose strictly when the index types vary. Products and
coproducts of Kan complexes are Kan complexes.

## Main definitions

* `SSet.piObj X`: the elementwise product.
* `SSet.sigmaObj X`: the elementwise coproduct.

## Main results

* `SSet.piObj.kanComplex`, `SSet.sigmaObj.kanComplex`.
-/

public section

universe u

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

instance piObj.kanComplex [∀ j, KanComplex (X j)] : KanComplex (piObj X) :=
  kanComplex_of_hornFilling _ fun _ _ σ₀ ↦ by
    choose σ hσ using fun j ↦ KanComplex.hornFilling (σ₀ ≫ proj X j)
    exact ⟨lift σ, piObj.hom_ext hσ⟩

section Sigma

variable {S : Type u}

/-- The elementwise coproduct of a family of simplicial sets. -/
@[expose, simps]
def sigmaObj (X : S → SSet.{u}) : SSet.{u} where
  obj n := Σ s, (X s).obj n
  map f := ↾fun x ↦ ⟨x.1, (X x.1).map f x.2⟩
  map_id n := ConcreteCategory.hom_ext _ _ fun x ↦
    congrArg (Sigma.mk x.1) (Functor.map_id_apply (X x.1) n x.2)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x ↦
    congrArg (Sigma.mk x.1) (Functor.map_comp_apply (X x.1) f g x.2)

namespace sigmaObj

variable (X : S → SSet.{u})

/-- The inclusion of a summand. -/
@[expose, simps]
def ι (s : S) : X s ⟶ sigmaObj X where
  app n := ↾fun x ↦ ⟨s, x⟩

instance (s : S) : Mono (ι X s) := by
  rw [NatTrans.mono_iff_mono_app]
  exact fun n ↦ (mono_iff_injective _).2 fun x y h ↦ eq_of_heq (Sigma.mk.inj h).2

/-- The index of a simplex. -/
@[expose, simps]
def index : sigmaObj X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S where
  app n := ↾fun x ↦ x.1

variable {X}

/-- A map to the coproduct with constant index factors through a summand. -/
lemma exists_comp_ι_eq {T : SSet.{u}} (f : T ⟶ sigmaObj X) (s : S)
    (h : ∀ (n) (x : T.obj n), (f.app n x).1 = s) : ∃ g : T ⟶ X s, g ≫ ι X s = f := by
  refine ⟨{ app n := ↾fun x ↦ cast (congrArg (fun s ↦ (X s).obj n) (h n x)) (f.app n x).2
            naturality m n φ := ?_ }, ?_⟩
  · ext x
    have h' := NatTrans.naturality_apply f φ x
    apply eq_of_heq
    refine (cast_heq _ _).trans ?_
    have h₁ := (Sigma.ext_iff.1 h').2
    refine h₁.trans ?_
    have h₂ (s') (hs : s' = s) (y : (X s').obj m) : HEq ((X s').map φ y)
        ((X s).map φ (cast (congrArg (fun s ↦ (X s).obj m) hs) y)) := by
      subst hs
      rfl
    exact h₂ _ (h m x) _
  · ext n x
    exact Sigma.ext (h n x).symm (cast_heq _ _)

instance kanComplex [∀ s, KanComplex (X s)] : KanComplex (sigmaObj X) :=
  kanComplex_of_hornFilling _ fun _ _ σ₀ ↦ by
    obtain ⟨τ, hτ⟩ := KanComplex.hornFilling (σ₀ ≫ index X)
    have hτ' (m) (x : (Δ[_] : SSet.{u}).obj m) :
        τ.app m x = SSet.yonedaEquiv τ := by
      obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
      rw [Equiv.apply_symm_apply]
      rfl
    obtain ⟨g, hg⟩ := exists_comp_ι_eq σ₀ (SSet.yonedaEquiv τ) fun m x ↦
      (congrArg (fun k ↦ k.app m x) hτ).trans (hτ' m _)
    obtain ⟨σ, hσ⟩ := KanComplex.hornFilling g
    exact ⟨σ ≫ ι X _, by rw [← Category.assoc, ← hσ, hg]⟩

end sigmaObj

end Sigma

end SSet

end
