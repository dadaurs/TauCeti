/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Cofree simplicial sets

For a type `T`, a map from a simplicial set `X` to the cofree simplicial set `SSet.cofree T` is the
same as a function `X _⦋n⦌ → T` for every `n`, with no compatibility between different `n`
(`SSet.cofree.homEquiv`). An injective family of functions gives a monomorphism, and so does a
family which is injective on the fibres of a map `X ⟶ K`, for the induced map
`X ⟶ K ⊗ cofree T`.
-/

public section

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

universe w u

namespace SSet

/-- The simplicial set whose `n`-simplices are the families of elements of `T` indexed by the maps
to `⦋n⦌` in the simplex category. -/
@[expose]
def cofree (T : Type u) : SSet.{u} where
  obj n := (Σ m : ℕ, (⦋m⦌ ⟶ n.unop)) → T
  map f := ↾fun g z ↦ g ⟨z.1, z.2 ≫ f.unop⟩
  map_id n := by ext g ⟨m, h⟩; exact congrArg (fun h ↦ g ⟨m, h⟩) (Category.comp_id h)
  map_comp f f' := by
    ext g ⟨m, h⟩
    exact congrArg (fun h ↦ g ⟨m, h⟩) (Category.assoc h f'.unop f.unop).symm

namespace cofree

variable {X K : SSet.{u}} {T : Type u}

lemma map_apply {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (g : (cofree T).obj m)
    (z : Σ k : ℕ, (⦋k⦌ ⟶ n.unop)) : (cofree T).map f g z = g ⟨z.1, z.2 ≫ f.unop⟩ :=
  rfl

/-- The map to `cofree T` given by functions on the simplices of each dimension. -/
@[expose]
def lift (φ : ∀ n : ℕ, X _⦋n⦌ → T) : X ⟶ cofree T where
  app n := ↾fun x z ↦ φ z.1 (X.map z.2.op x)
  naturality n m g := by
    ext x
    funext ⟨k, h⟩
    change φ k (X.map h.op (X.map g x)) = φ k (X.map (h ≫ g.unop).op x)
    rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp]
    rfl

lemma lift_app_apply (φ : ∀ n : ℕ, X _⦋n⦌ → T) {n : SimplexCategoryᵒᵖ} (x : X.obj n)
    (z : Σ k : ℕ, (⦋k⦌ ⟶ n.unop)) : (lift φ).app n x z = φ z.1 (X.map z.2.op x) :=
  rfl

/-- Maps to `cofree T` are families of functions on the simplices of each dimension. -/
@[expose]
def homEquiv : (X ⟶ cofree T) ≃ (∀ n : ℕ, X _⦋n⦌ → T) where
  toFun f n x := f.app _ x ⟨n, 𝟙 _⟩
  invFun := lift
  left_inv f := by
    ext n x
    funext ⟨k, h⟩
    have : f.app (op ⦋k⦌) (X.map h.op x) = (cofree T).map h.op (f.app n x) :=
      NatTrans.naturality_apply f h.op x
    exact (congrFun this ⟨k, 𝟙 _⟩).trans
      (congrArg (fun h ↦ f.app n x ⟨k, h⟩) (Category.id_comp h))
  right_inv φ := by
    funext n x
    exact congrArg (φ n) (congr($(X.map_id (op ⦋n⦌)) x))

lemma homEquiv_lift (φ : ∀ n : ℕ, X _⦋n⦌ → T) : homEquiv (lift φ) = φ :=
  homEquiv.apply_symm_apply φ

lemma homEquiv_comp {Y : SSet.{u}} (g : Y ⟶ X) (f : X ⟶ cofree T) (n : ℕ) (y : Y _⦋n⦌) :
    homEquiv (g ≫ f) n y = homEquiv f n (g.app _ y) :=
  rfl

/-- If the functions `φ n` are injective on the fibres of `p : X ⟶ K`, then `p` and `φ` define a
monomorphism to `K ⊗ cofree T`. -/
lemma mono_lift_of_injective (p : X ⟶ K) (φ : ∀ n : ℕ, X _⦋n⦌ → T)
    (hφ : ∀ n (x y : X _⦋n⦌), p.app _ x = p.app _ y → φ n x = φ n y → x = y) :
    Mono (CartesianMonoidalCategory.lift p (lift φ)) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun ⟨⟨n⟩⟩ ↦ (mono_iff_injective _).2 fun x y h ↦ ?_
  have h₁ : p.app _ x = p.app _ y := congrArg Prod.fst h
  have h₂ : (lift φ).app _ x = (lift φ).app _ y := congrArg Prod.snd h
  have h₃ := congrFun h₂ ⟨n, 𝟙 _⟩
  exact hφ n x y h₁ (by simpa [lift_app_apply] using h₃)

/-- A family of injections of the simplices of `X` into `T` embeds `X` into the cofree simplicial
set. -/
lemma mono_lift (φ : ∀ n : ℕ, X _⦋n⦌ → T) (hφ : ∀ n, Function.Injective (φ n)) :
    Mono (lift φ) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun ⟨⟨n⟩⟩ ↦ (mono_iff_injective _).2 fun x y h ↦ ?_
  have := hφ n (congrFun h ⟨n, 𝟙 _⟩)
  simpa [lift_app_apply] using this

end cofree

end SSet
