/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone
public import TauCeti.CategoryTheory.Limits.PartialProduct
public import TauCeti.Condensed.Light.Hypersheaf
public import TauCeti.Topology.Category.LightProfinite.Sequence
import TauCeti.Condensed.Light.ProductCovers

/-!
# The square that detects solidity

Let `C = ℕ ∪ {∞}` be the convergent sequence, let `σ : C ⟶ C` be the shift `n ↦ n + 1`, and let
`C ∨ C` be the union of two copies of `C` with the points `∞` identified. For a light condensed
abelian group or spectrum `M`, let `M(C, ∞)` be the fibre of the restriction `M(C) ⟶ M(∞)`. The
square

```
  C ∨ C ---(id, id)---> C
    |                   |
 (id, σ)                |
    |                   |
    v                   v
    C ----------------> pt
```

is taken by `M` to a square whose total fibre is the fibre of `1 - σ*` on `M(C, ∞)`: the fibre
product of the two maps `M(C) ⟶ M(C ∨ C) = M(pt) ⊕ M(C, ∞) ⊕ M(C, ∞)` is the sum of `M(pt)` and this
fibre. So `1 - σ*` is invertible on `M(C, ∞)` if and only if `M` takes the square to a pullback
square. This formulation of solidity uses neither internal Hom objects nor differences of maps.

The wedge `C ∨ C` is homeomorphic to `C`: the even numbers are one copy of `ℕ` and the odd numbers
are the other copy. Under this homeomorphism the map `(id, id)` becomes `n ↦ ⌊n/2⌋`, and the map
`(id, σ)` becomes `n ↦ ⌊(n+1)/2⌋`.

A *solid square* over a light profinite set `T` is a commutative square with vertex `T` which is the
product of this square with `T`. We define solid squares without a choice of products, so that they
are stable under products with light profinite sets on the nose.

## Main definitions

* `LightProfinite.IsSolidSquare`: the solid squares.
* `LightProfinite.solidCones`: the class of cones in the opposite category given by solid squares.

## Main results

* `LightProfinite.isSolidSquare_whiskerRight`: the product of the square with `T` is solid.
* `LightProfinite.IsSolidSquare.partialProduct`: products with light profinite sets preserve solid
  squares.
* `LightProfinite.exists_solidCones_partialProduct`: the same for the corresponding cones.

## References

* D. Clausen and P. Scholze, *Analytic stacks*, lecture series, 2023/24, Lectures 5 and 6.
-/

public section

universe u

open CategoryTheory Limits Opposite Simplicial SSet TauCeti MonoidalCategory
  CartesianMonoidalCategory

namespace LightProfinite

/-- A commutative square of light profinite sets with vertex `T` is a *solid square* if it is a
product with `T` of the square given by the maps `n ↦ ⌊n/2⌋` and `n ↦ ⌊(n+1)/2⌋` from the convergent
sequence to itself. -/
structure IsSolidSquare {D A B T : LightProfinite.{u}} (f : D ⟶ A) (g : D ⟶ B) (p : A ⟶ T)
    (q : B ⟶ T) : Prop where
  w : f ≫ p = g ≫ q
  exists_isPullback : ∃ (d : D ⟶ liftedSequence.{u}) (a : A ⟶ liftedSequence.{u})
    (b : B ⟶ liftedSequence.{u}),
      d ≫ natHalf = f ≫ a ∧ d ≫ natShift ≫ natHalf = g ≫ b ∧
        IsPullback a p (toUnit _) (toUnit _) ∧ IsPullback b q (toUnit _) (toUnit _) ∧
          IsPullback d (f ≫ p) (toUnit _) (toUnit _)

private lemma isPullback_fst_snd (S T : LightProfinite.{u}) :
    IsPullback (fst S T) (snd S T) (toUnit _) (toUnit _) :=
  (IsPullback.of_is_product' (tensorProductIsBinaryProduct S T) isTerminalTensorUnit).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      (toUnit_unique _ _) (toUnit_unique _ _)

/-- The product of the square of convergent sequences with a light profinite set `T`. -/
theorem isSolidSquare_whiskerRight (T : LightProfinite.{u}) :
    IsSolidSquare (natHalf ▷ T) ((natShift ≫ natHalf) ▷ T) (snd _ T) (snd _ T) where
  w := by simp
  exists_isPullback := ⟨fst _ _, fst _ _, fst _ _, by simp, by simp, isPullback_fst_snd _ _,
    isPullback_fst_snd _ _, by simpa using isPullback_fst_snd _ _⟩

variable {S : Type} [Finite S] [DecidableEq S] (R : S → LightProfinite.{u}) (i : S)

/-- **Products with light profinite sets preserve solid squares.** -/
theorem IsSolidSquare.partialProduct {D A B T : LightProfinite.{u}} {f : D ⟶ A} {g : D ⟶ B}
    {p : A ⟶ T} {q : B ⟶ T} (h : IsSolidSquare f g p q) :
    IsSolidSquare ((partialProduct R i).map f) ((partialProduct R i).map g)
      ((partialProduct R i).map p) ((partialProduct R i).map q) := by
  let F := TauCeti.partialProduct R i
  let π := partialProductπ R i
  obtain ⟨w, d, a, b, hd, hd', ha, hb, hD⟩ := h
  have key {X : LightProfinite.{u}} {x : X ⟶ liftedSequence.{u}} {y : X ⟶ T}
      (hx : IsPullback x y (toUnit _) (toUnit _)) :
      IsPullback (π.app X ≫ x) (F.map y) (toUnit _) (toUnit _) := by
    have := (equifibered_partialProductπ R i y).flip.paste_horiz hx
    have e : π.app T ≫ toUnit T = toUnit _ := toUnit_unique _ _
    exact e ▸ this
  refine ⟨by rw [← Functor.map_comp, w, Functor.map_comp], π.app D ≫ d, π.app A ≫ a, π.app B ≫ b,
    ?_, ?_, key ha, key hb, ?_⟩
  · rw [Category.assoc, hd, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ a) (π.naturality f).symm
  · rw [Category.assoc, hd', ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ b) (π.naturality g).symm
  · rw [← Functor.map_comp]
    exact key hD

/-- The cone in the opposite category given by a commutative square of light profinite sets. -/
@[expose]
def squareCone {D A B T : LightProfinite.{u}} (f : D ⟶ A) (g : D ⟶ B) (p : A ⟶ T) (q : B ⟶ T)
    (w : f ≫ p = g ≫ q) : Cone (cospan f.op g.op) :=
  PullbackCone.mk p.op q.op (by rw [← op_comp, w, op_comp])

/-- The cones given by solid squares. -/
inductive IsSolidCone : ∀ ⦃J : SSet.{u + 1}⦄ (q : J ⟶ nerve LightProfinite.{u}ᵒᵖ),
    (slice q) _⦋0⦌ → Prop where
  | mk {D A B T : LightProfinite.{u}} {f : D ⟶ A} {g : D ⟶ B} {p : A ⟶ T} {q : B ⟶ T}
      (h : IsSolidSquare f g p q) :
      IsSolidCone _
        (nerve.coneVertex ((squareCone f g p q h.w).whisker (shapeDown.{u} WalkingCospan)))

/-- The class of the cones in the nerve of the opposite of the category of light profinite sets that
are given by solid squares. -/
@[expose] def solidCones : ConeClass (nerve LightProfinite.{u}ᵒᵖ) :=
  fun _ q ↦ {c | IsSolidCone q c}

private lemma cospan_map_op (F : LightProfinite.{u} ⥤ LightProfinite.{u})
    {D A B : LightProfinite.{u}} (f : D ⟶ A) (g : D ⟶ B) :
    cospan (F.map f).op (F.map g).op = cospan f.op g.op ⋙ F.op := by
  refine CategoryTheory.Functor.hext (by rintro (_ | _ | _) <;> rfl) ?_
  rintro j k (_ | j)
  · refine (heq_of_eq (CategoryTheory.Functor.map_id _ j)).trans (.trans ?_
      (heq_of_eq (CategoryTheory.Functor.map_id (cospan f.op g.op ⋙ F.op) j)).symm)
    rcases j with _ | _ | _ <;> rfl
  · cases j <;> rfl

/-- **Products with light profinite sets preserve the cones given by solid squares.** -/
theorem exists_solidCones_partialProduct ⦃J : SSet.{u + 1}⦄ (q : J ⟶ nerve LightProfinite.{u}ᵒᵖ) :
    ∀ e ∈ solidCones q, ∃ q' : J ⟶ nerve LightProfinite.{u}ᵒᵖ, ∃ e' ∈ solidCones q',
      (slice.objEquiv e').val =
        (slice.objEquiv e).val ≫ nerveMap (partialProduct R i).op := by
  rintro e ⟨h⟩
  rename_i D A B T f g p q
  refine ⟨_, _, .mk (h.partialProduct R i), nerve.objEquiv_coneVertex_comp _ _ _ ?_ rfl ?_⟩
  · exact congrArg (shapeDown.{u} WalkingCospan ⋙ ·) (cospan_map_op _ _ _)
  · rintro ⟨_ | _ | _⟩
    · exact heq_of_eq (congrArg Quiver.Hom.op ((partialProduct R i).map_comp f p)).symm
    · rfl
    · rfl

end LightProfinite
