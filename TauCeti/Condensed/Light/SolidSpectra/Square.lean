/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Nerve.Square
public import TauCeti.CategoryTheory.Limits.PartialProduct
public import TauCeti.Condensed.Light.Hypersheaf
public import TauCeti.Topology.Category.LightProfinite.Sequence
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SquareCone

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
* `LightProfinite.preservesCones_solidCones_iff`: a functor preserves these cones if and only if it
  takes solid squares to pullback squares.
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

/-- A product of light profinite sets is a pullback over the point. -/
lemma isPullback_fst_snd (S T : LightProfinite.{u}) :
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

/-- The cones given by solid squares, regarded as squares in the nerve of the opposite category. -/
inductive IsSolidCone : ∀ ⦃J : SSet.{u + 1}⦄ (q : J ⟶ nerve LightProfinite.{u}ᵒᵖ),
    (slice q) _⦋0⦌ → Prop where
  | mk {D A B T : LightProfinite.{u}} {f : D ⟶ A} {g : D ⟶ B} {p : A ⟶ T} {q : B ⟶ T}
      (h : IsSolidSquare f g p q) {τ : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) ⟶ nerve LightProfinite.{u}ᵒᵖ}
      (hτ : square.HasEdges τ (nerve.edgeMk p.op) (nerve.edgeMk q.op) (nerve.edgeMk f.op)
        (nerve.edgeMk g.op)) :
      IsSolidCone _ (square.cone τ)

/-- The class of the cones in the nerve of the opposite of the category of light profinite sets that
are given by solid squares. -/
@[expose] def solidCones : ConeClass (nerve LightProfinite.{u}ᵒᵖ) :=
  fun _ q ↦ {c | IsSolidCone q c}

/-- A functor preserves the cones given by solid squares if and only if it takes solid squares to
pullback squares. -/
theorem preservesCones_solidCones_iff {C : SSet.{u + 1}} {M : nerve LightProfinite.{u}ᵒᵖ ⟶ C} :
    PreservesCones solidCones M ↔ ∀ ⦃D A B T : LightProfinite.{u}⦄ ⦃f : D ⟶ A⦄ ⦃g : D ⟶ B⦄
      ⦃p : A ⟶ T⦄ ⦃q : B ⟶ T⦄, IsSolidSquare f g p q →
        ∀ τ : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) ⟶ nerve LightProfinite.{u}ᵒᵖ,
          square.HasEdges τ (nerve.edgeMk p.op) (nerve.edgeMk q.op) (nerve.edgeMk f.op)
            (nerve.edgeMk g.op) → IsPullbackSquare (τ ≫ M) := by
  have key (τ : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) ⟶ nerve LightProfinite.{u}ᵒᵖ) :
      IsLimitCone ((slice.objEquiv (square.cone τ)).val ≫ M) ↔ IsPullbackSquare (τ ≫ M) := by
    rw [square.objEquiv_cone, Category.assoc, isLimitCone_coneIso_hom_comp_iff]
  rw [preservesCones_iff_isLimitCone]
  refine ⟨fun h D A B T f g p q hs τ hτ ↦ (key τ).1 (h _ _ (.mk hs hτ)), fun h J q e he ↦ ?_⟩
  obtain ⟨hs, hτ⟩ := he
  exact (key _).2 (h hs _ hτ)

/-- **Products with light profinite sets preserve the cones given by solid squares.** -/
theorem exists_solidCones_partialProduct ⦃J : SSet.{u + 1}⦄ (q : J ⟶ nerve LightProfinite.{u}ᵒᵖ) :
    ∀ e ∈ solidCones q, ∃ q' : J ⟶ nerve LightProfinite.{u}ᵒᵖ, ∃ e' ∈ solidCones q',
      (slice.objEquiv e').val =
        (slice.objEquiv e).val ≫ nerveMap (partialProduct R i).op := by
  rintro e ⟨h, hτ⟩
  refine ⟨_, _, .mk (h.partialProduct R i)
    (nerve.hasEdges_comp_nerveMap hτ (partialProduct R i).op), ?_⟩
  rw [square.objEquiv_cone, square.objEquiv_cone, Category.assoc]

end LightProfinite
