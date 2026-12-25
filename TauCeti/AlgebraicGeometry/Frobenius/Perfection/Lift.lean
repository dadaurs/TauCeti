/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Limit
public import TauCeti.AlgebraicGeometry.Frobenius.UniversalHomeomorphism
public import TauCeti.AlgebraicGeometry.Limits.Affine.Existence

/-!
# Morphisms to the perfection from an arbitrary scheme

Let `p` be a prime and `X` a scheme over `𝔽_p`. The perfection `X^perf` is the limit of the
Frobenius tower `⋯ ⟶ X ⟶ X ⟶ X` in the category of all schemes
(`AlgebraicGeometry.Scheme.isLimitPerfectionCone`). So a morphism from an arbitrary scheme `T` to
`X^perf` is the same as a sequence of morphisms `g n : T ⟶ X` with `g (n + 1) ≫ F_X = g n`.

## Main definitions

* `AlgebraicGeometry.Scheme.frobeniusTowerCone g hg`: the cone over the Frobenius tower given by
  such a sequence.
* `AlgebraicGeometry.Scheme.perfectionLift g hg`: the morphism `T ⟶ X^perf` induced by it.

## Main results

* `AlgebraicGeometry.Scheme.comp_fromPerfectionStage_eq_iff`: a morphism from a perfect scheme to
  `X^perf` followed by the `n`-th projection is `h` exactly when its composite to `X` is `h`
  followed by the `n`-fold Frobenius.
* `AlgebraicGeometry.Scheme.perfection_hom_ext_of_fromPerfectionStage`: morphisms to the perfection
  are determined by their projections to the stages of the tower.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 3.1.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme

noncomputable section

variable {X : Scheme.{u}} {p : ℕ} [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0}

/-- A sequence of morphisms `g n : T ⟶ X` with `g (n + 1) ≫ F_X = g n` is compatible with the
iterates of the absolute Frobenius: for `m ≤ n`, the morphism `g n` followed by the `(n - m)`-fold
absolute Frobenius is `g m`. -/
theorem comp_iterateFrobenius_sub_of_succ {T : Scheme.{u}} {g : ℕ → (T ⟶ X)}
    (hg : ∀ n, g (n + 1) ≫ X.frobenius p hX = g n) {m n : ℕ} (h : m ≤ n) :
    g n ≫ X.iterateFrobenius p hX (n - m) = g m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.add_comm d 1, iterateFrobenius_add, iterateFrobenius_one,
      reassoc_of% hg, ih (Nat.le_add_right m d)]

/-- The cone over the Frobenius tower of `X` with point `T` given by a sequence of morphisms
`g n : T ⟶ X` that is compatible with the absolute Frobenius: `g (n + 1) ≫ F_X = g n`. -/
@[expose, simps]
def frobeniusTowerCone {T : Scheme.{u}} (g : ℕ → (T ⟶ X))
    (hg : ∀ n, g (n + 1) ≫ X.frobenius p hX = g n) : Cone (X.frobeniusTower p hX) where
  pt := T
  π :=
    { app i := g i.unop
      naturality _ _ f :=
        (Category.id_comp _).trans (comp_iterateFrobenius_sub_of_succ hg (leOfHom f.unop)).symm }

/-- A morphism `g` from a perfect scheme to the perfection of `X`, followed by the projection to
the `n`-th stage of the Frobenius tower, is `h` exactly when the composite of `g` to `X` is `h`
followed by the `n`-fold absolute Frobenius of `X`. -/
theorem comp_fromPerfectionStage_eq_iff {T : Scheme.{u}} [IsPerfect T p]
    (g : T ⟶ X.perfection p hX) (h : T ⟶ X) (n : ℕ) :
    g ≫ X.fromPerfectionStage p hX n = h ↔
      g ≫ X.fromPerfection p hX = h ≫ X.iterateFrobenius p hX n := by
  rw [← IsPerfect.comp_iterateFrobenius_inj hX n, Category.assoc,
    fromPerfectionStage_comp_iterateFrobenius_self]

variable (X p hX) in
/-- The projection of the reindexed perfection cone to the bottom stage of the Frobenius tower is
the structure morphism of the perfection. -/
theorem perfectionCone_whisker_π_app_zero :
    ((X.perfectionCone p hX).whisker frobeniusTowerIndexEquiv.{u}.functor).π.app
        (op (AsSmall.up.obj 0)) =
      X.fromPerfection p hX :=
  X.fromPerfectionStage_zero p hX

/-- **Morphisms to the perfection are determined by their projections to the Frobenius tower.**
Two morphisms from an arbitrary scheme `T` to the perfection of `X` agree once they agree after
every projection `X^perf ⟶ X` to a stage of the Frobenius tower. -/
theorem perfection_hom_ext_of_fromPerfectionStage {T : Scheme.{u}} {a b : T ⟶ X.perfection p hX}
    (h : ∀ n, a ≫ X.fromPerfectionStage p hX n = b ≫ X.fromPerfectionStage p hX n) : a = b :=
  (X.isLimitPerfectionCone p hX).hom_ext fun i ↦ h i.unop

/-- The morphism `T ⟶ X^perf` from an arbitrary scheme `T` to the perfection of `X` induced by a
sequence of morphisms `g n : T ⟶ X` that is compatible with the absolute Frobenius:
`g (n + 1) ≫ F_X = g n`. -/
def perfectionLift {T : Scheme.{u}} (g : ℕ → (T ⟶ X))
    (hg : ∀ n, g (n + 1) ≫ X.frobenius p hX = g n) : T ⟶ X.perfection p hX :=
  (X.isLimitPerfectionCone p hX).lift (frobeniusTowerCone g hg)

/-- The morphism to the perfection induced by a Frobenius-compatible sequence `g` composes with
the projection to the `n`-th stage of the Frobenius tower to `g n`. -/
@[reassoc (attr := simp)]
theorem perfectionLift_fromPerfectionStage {T : Scheme.{u}} (g : ℕ → (T ⟶ X))
    (hg : ∀ n, g (n + 1) ≫ X.frobenius p hX = g n) (n : ℕ) :
    perfectionLift g hg ≫ X.fromPerfectionStage p hX n = g n :=
  (X.isLimitPerfectionCone p hX).fac (frobeniusTowerCone g hg) (op n)

/-- The morphism to the perfection induced by a Frobenius-compatible sequence `g` composes with
the structure morphism of the perfection to `g 0`. -/
@[reassoc (attr := simp)]
theorem perfectionLift_fromPerfection {T : Scheme.{u}} (g : ℕ → (T ⟶ X))
    (hg : ∀ n, g (n + 1) ≫ X.frobenius p hX = g n) :
    perfectionLift g hg ≫ X.fromPerfection p hX = g 0 := by
  rw [← fromPerfectionStage_zero, perfectionLift_fromPerfectionStage]

/-- On a perfect scheme `T`, the morphism to the perfection induced by a Frobenius-compatible
sequence `g` is the lift of `g 0` given by the universal property of the perfection. -/
theorem perfectionLift_eq_homPerfectionEquiv_symm {T : Scheme.{u}} [IsPerfect T p]
    (g : ℕ → (T ⟶ X)) (hg : ∀ n, g (n + 1) ≫ X.frobenius p hX = g n) :
    perfectionLift g hg = (X.homPerfectionEquiv p hX T).symm (g 0) :=
  perfection_hom_ext (by simp)

end

end AlgebraicGeometry.Scheme
