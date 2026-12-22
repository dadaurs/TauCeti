/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection
public import TauCeti.AlgebraicGeometry.Frobenius.UniversalHomeomorphism
public import TauCeti.AlgebraicGeometry.Limits.Affine.Existence

/-!
# The perfection is the limit of the Frobenius tower

Let `p` be a prime and `X` a scheme over `𝔽_p`. The *Frobenius tower* of `X` is the inverse system

`⋯ ⟶ X ⟶ X ⟶ X`

all of whose transition maps are the absolute Frobenius `F_X`. This file shows that the perfection
`X^perf` of `X` is the limit of this tower in the category of *all* schemes, not only among perfect
ones, with the structure morphism `X^perf ⟶ X` as the projection to the bottom stage
(Bhatt–Scholze 2017, Definition 3.1 and the discussion after it).

The tower is indexed by `(ULift.{u} ℕ)ᵒᵖ` for schemes in `Scheme.{u}`: this is a cofiltered
category whose objects and morphisms live in `Type u`, as the limit theorems for schemes require
(Mathlib's `Mathlib.AlgebraicGeometry.AffineTransitionLimit`, and the descent of bundle maps in
`TauCeti.AlgebraicGeometry.VectorBundle.Limit`). Its transition maps are iterates of the absolute
Frobenius, which are universal homeomorphisms, hence affine.

Since the perfection `X^perf` is perfect, its absolute Frobenius is invertible, and the projection
of `X^perf` to the `n`-th stage of the tower is `F^{-n}` followed by `X^perf ⟶ X`. To see that
these projections form a limit cone, take a limit `L` of the tower, which exists because the
transition maps are affine. Shifting the tower by one stage is an endomorphism of `L` inverse to
its absolute Frobenius, so `L` is perfect, and the universal property of the perfection among
perfect schemes then identifies `L` with `X^perf`.

## Main definitions

* `AlgebraicGeometry.Scheme.frobeniusTower X p hX`: the Frobenius tower of `X`, a functor
  `(ULift.{u} ℕ)ᵒᵖ ⥤ Scheme.{u}`.
* `AlgebraicGeometry.Scheme.fromPerfectionStage X p hX n`: the projection `X^perf ⟶ X` to the
  `n`-th stage of the tower.
* `AlgebraicGeometry.Scheme.frobeniusTowerCone g hg`: the cone over the Frobenius tower given by
  a sequence of morphisms `g n : T ⟶ X` with `g (n + 1) ≫ F_X = g n`.
* `AlgebraicGeometry.Scheme.perfectionCone X p hX`: the cone over the Frobenius tower with point
  `X^perf`.
* `AlgebraicGeometry.Scheme.isLimitPerfectionCone X p hX`: this cone is a limit cone.
* `AlgebraicGeometry.Scheme.perfectionLift g hg`: the morphism `T ⟶ X^perf` from an arbitrary
  scheme `T` induced by such a sequence.
* `AlgebraicGeometry.Scheme.perfectionIsoOfIsLimit`: the point of any limit cone over the
  Frobenius tower is the perfection.

## Main results

* `AlgebraicGeometry.Scheme.IsPerfect.isIso_iterateFrobenius`: on a perfect scheme, every
  iterate of the absolute Frobenius is an isomorphism.
* `AlgebraicGeometry.Scheme.isAffineHom_frobeniusTower_map`: the transition maps of the Frobenius
  tower are affine.
* `AlgebraicGeometry.Scheme.fromPerfectionStage_zero`: the projection to the bottom stage is the
  structure morphism `X^perf ⟶ X`.
* `AlgebraicGeometry.Scheme.fromPerfectionStage_iterateFrobenius`: the projection to the `n`-th
  stage followed by the `n`-fold Frobenius of `X` is the structure morphism `X^perf ⟶ X`.
* `AlgebraicGeometry.Scheme.comp_fromPerfectionStage_eq_iff`: a morphism from a perfect scheme to
  `X^perf` followed by the `n`-th projection is `h` exactly when its composite to `X` is `h`
  followed by the `n`-fold Frobenius.
* `AlgebraicGeometry.Scheme.isPerfect_of_isLimit_frobeniusTower`: the point of a limit cone over
  the Frobenius tower is a perfect scheme.
* `AlgebraicGeometry.Scheme.Hom.perfection_fromPerfectionStage`: the projections are natural in
  `X`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 3.1.
* The Stacks Project, [Tag 01YW](https://stacks.math.columbia.edu/tag/01YW), limits of schemes
  with affine transition maps.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme

noncomputable section

variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)

/-- On a perfect scheme, every iterate of the absolute Frobenius is an isomorphism. -/
instance IsPerfect.isIso_iterateFrobenius [IsPerfect X p] (n : ℕ) :
    IsIso (X.iterateFrobenius p hX n) := by
  induction n with
  | zero =>
    rw [iterateFrobenius_zero]
    infer_instance
  | succ n ih =>
    rw [iterateFrobenius_succ]
    have : IsIso (X.frobenius p hX) := IsPerfect.isIso_frobenius
    infer_instance

/-! ### The Frobenius tower -/

/-- The **Frobenius tower** `⋯ ⟶ X ⟶ X ⟶ X` of a scheme `X` over `𝔽_p`: the inverse system
indexed by the natural numbers, all of whose terms are `X`, in which the transition map from the
`n`-th stage to the `m`-th stage, for `m ≤ n`, is the `(n - m)`-fold absolute Frobenius. It is
indexed by `(ULift.{u} ℕ)ᵒᵖ`, a cofiltered category in the universe of `X`. -/
@[expose, implicit_reducible]
def frobeniusTower : (ULift.{u} ℕ)ᵒᵖ ⥤ Scheme.{u} where
  obj _ := X
  map {i j} _ := X.iterateFrobenius p hX (i.unop.down - j.unop.down)
  map_id i := by simp
  map_comp {i j k} f g := by
    rw [← iterateFrobenius_add]
    have h₁ : j.unop.down ≤ i.unop.down := (leOfHom f.unop :)
    have h₂ : k.unop.down ≤ j.unop.down := (leOfHom g.unop :)
    congr 1
    omega

@[simp]
theorem frobeniusTower_obj (i : (ULift.{u} ℕ)ᵒᵖ) : (X.frobeniusTower p hX).obj i = X :=
  rfl

@[simp]
theorem frobeniusTower_map {i j : (ULift.{u} ℕ)ᵒᵖ} (f : i ⟶ j) :
    (X.frobeniusTower p hX).map f = X.iterateFrobenius p hX (i.unop.down - j.unop.down) :=
  rfl

/-- The transition maps of the Frobenius tower are universal homeomorphisms. -/
instance isUniversalHomeomorphism_frobeniusTower_map {i j : (ULift.{u} ℕ)ᵒᵖ} (f : i ⟶ j) :
    TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism ((X.frobeniusTower p hX).map f) :=
  isUniversalHomeomorphism_iterateFrobenius hX _

/-- The transition maps of the Frobenius tower are affine. This is a named statement only:
instance search already finds it, because universal homeomorphisms are affine. -/
theorem isAffineHom_frobeniusTower_map {i j : (ULift.{u} ℕ)ᵒᵖ} (f : i ⟶ j) :
    IsAffineHom ((X.frobeniusTower p hX).map f) :=
  inferInstance

/-- The stages of the Frobenius tower of a quasi-compact scheme are quasi-compact. -/
instance compactSpace_frobeniusTower_obj [CompactSpace X] (i : (ULift.{u} ℕ)ᵒᵖ) :
    CompactSpace ((X.frobeniusTower p hX).obj i) :=
  inferInstanceAs (CompactSpace X)

/-- The stages of the Frobenius tower of a quasi-separated scheme are quasi-separated. -/
instance quasiSeparatedSpace_frobeniusTower_obj [QuasiSeparatedSpace X] (i : (ULift.{u} ℕ)ᵒᵖ) :
    QuasiSeparatedSpace ((X.frobeniusTower p hX).obj i) :=
  inferInstanceAs (QuasiSeparatedSpace X)

variable {X p hX} in
/-- In a cone over the Frobenius tower, the projection to the `(m + n)`-th stage followed by the
`n`-fold absolute Frobenius is the projection to the `m`-th stage. -/
@[reassoc (attr := simp)]
theorem frobeniusTower_π_app_add_iterateFrobenius (c : Cone (X.frobeniusTower p hX)) (m n : ℕ) :
    c.π.app (op ⟨m + n⟩) ≫ X.iterateFrobenius p hX n = c.π.app (op ⟨m⟩) := by
  have h := c.w (homOfLE (show (⟨m⟩ : ULift.{u} ℕ) ≤ ⟨m + n⟩ from Nat.le_add_right m n)).op
  rwa [frobeniusTower_map, Nat.add_sub_cancel_left] at h

variable {X p hX} in
/-- In a cone over the Frobenius tower, the projection to the `n`-th stage followed by the
`n`-fold absolute Frobenius is the projection to the bottom stage. -/
@[reassoc (attr := simp)]
theorem frobeniusTower_π_app_iterateFrobenius (c : Cone (X.frobeniusTower p hX)) (n : ℕ) :
    c.π.app (op ⟨n⟩) ≫ X.iterateFrobenius p hX n = c.π.app (op ⟨0⟩) := by
  have h := frobeniusTower_π_app_add_iterateFrobenius c 0 n
  rwa [Nat.zero_add] at h

variable {X p hX} in
/-- In a cone over the Frobenius tower, the projection to the `(n + 1)`-st stage followed by the
absolute Frobenius is the projection to the `n`-th stage. -/
@[reassoc (attr := simp)]
theorem frobeniusTower_π_app_succ_frobenius (c : Cone (X.frobeniusTower p hX)) (n : ℕ) :
    c.π.app (op ⟨n + 1⟩) ≫ X.frobenius p hX = c.π.app (op ⟨n⟩) := by
  have h := frobeniusTower_π_app_add_iterateFrobenius c n 1
  rwa [iterateFrobenius_one] at h

variable {X p hX} in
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

variable {X p hX} in
/-- The cone over the Frobenius tower of `X` with point `T` given by a sequence of morphisms
`g n : T ⟶ X` that is compatible with the absolute Frobenius: `g (n + 1) ≫ F_X = g n`. -/
@[expose, simps, implicit_reducible]
def frobeniusTowerCone {T : Scheme.{u}} (g : ℕ → (T ⟶ X))
    (hg : ∀ n, g (n + 1) ≫ X.frobenius p hX = g n) : Cone (X.frobeniusTower p hX) where
  pt := T
  π :=
    { app i := g i.unop.down
      naturality _ _ f :=
        (Category.id_comp _).trans (comp_iterateFrobenius_sub_of_succ hg (leOfHom f.unop :)).symm }

/-! ### The projections from the perfection -/

/-- The projection `X^perf ⟶ X` from the perfection of `X` to the `n`-th stage of the Frobenius
tower of `X`: the inverse of the `n`-fold absolute Frobenius of the perfect scheme `X^perf`,
followed by the structure morphism `X^perf ⟶ X`. -/
def fromPerfectionStage (n : ℕ) : X.perfection p hX ⟶ X :=
  inv ((X.perfection p hX).iterateFrobenius p (X.natCast_perfection_eq_zero p hX) n) ≫
    X.fromPerfection p hX

/-- The projection from the perfection to the bottom stage of the Frobenius tower is the structure
morphism of the perfection. -/
@[simp]
theorem fromPerfectionStage_zero : X.fromPerfectionStage p hX 0 = X.fromPerfection p hX := by
  simp [fromPerfectionStage]

/-- The `n`-fold absolute Frobenius of the perfection followed by the projection to the `n`-th
stage is the structure morphism of the perfection. -/
@[reassoc (attr := simp)]
theorem iterateFrobenius_fromPerfectionStage (hP : (p : Γ(X.perfection p hX, ⊤)) = 0) (n : ℕ) :
    (X.perfection p hX).iterateFrobenius p hP n ≫ X.fromPerfectionStage p hX n =
      X.fromPerfection p hX :=
  IsIso.hom_inv_id_assoc _ _

variable {X p hX} in
/-- A morphism `g` from a perfect scheme to the perfection of `X`, followed by the projection to
the `n`-th stage of the Frobenius tower, is `h` exactly when the composite of `g` to `X` is `h`
followed by the `n`-fold absolute Frobenius of `X`. -/
theorem comp_fromPerfectionStage_eq_iff {T : Scheme.{u}} [IsPerfect T p]
    (g : T ⟶ X.perfection p hX) (h : T ⟶ X) (n : ℕ) :
    g ≫ X.fromPerfectionStage p hX n = h ↔
      g ≫ X.fromPerfection p hX = h ≫ X.iterateFrobenius p hX n := by
  have hT : (p : Γ(T, ⊤)) = 0 := IsPerfect.natCast_eq_zero
  rw [← cancel_epi (T.iterateFrobenius p hT n),
    iterateFrobenius_naturality_assoc hT (X.natCast_perfection_eq_zero p hX),
    iterateFrobenius_fromPerfectionStage, iterateFrobenius_naturality hT hX]

variable {X p hX} in
/-- The projection to the `n`-th stage of the Frobenius tower is the unique morphism
`X^perf ⟶ X` whose composite with the `n`-fold absolute Frobenius of `X` is the structure morphism
of the perfection. -/
theorem eq_fromPerfectionStage_iff (g : X.perfection p hX ⟶ X) (n : ℕ) :
    g = X.fromPerfectionStage p hX n ↔
      g ≫ X.iterateFrobenius p hX n = X.fromPerfection p hX := by
  rw [eq_comm, ← Category.id_comp (X.fromPerfectionStage p hX n),
    comp_fromPerfectionStage_eq_iff, Category.id_comp, eq_comm]

/-- **The projection to the `n`-th stage followed by `F^n` is the structure morphism.** The
projection from the perfection of `X` to the `n`-th stage of the Frobenius tower, followed by the
`n`-fold absolute Frobenius of `X`, is the structure morphism `X^perf ⟶ X`. -/
@[reassoc (attr := simp)]
theorem fromPerfectionStage_iterateFrobenius (n : ℕ) :
    X.fromPerfectionStage p hX n ≫ X.iterateFrobenius p hX n = X.fromPerfection p hX :=
  (eq_fromPerfectionStage_iff _ n).1 rfl

/-- The projection from the perfection to the `(m + n)`-th stage of the Frobenius tower, followed
by the `n`-fold absolute Frobenius, is the projection to the `m`-th stage. -/
@[reassoc (attr := simp)]
theorem fromPerfectionStage_add_iterateFrobenius (m n : ℕ) :
    X.fromPerfectionStage p hX (m + n) ≫ X.iterateFrobenius p hX n =
      X.fromPerfectionStage p hX m := by
  rw [eq_fromPerfectionStage_iff, Category.assoc, ← iterateFrobenius_add, Nat.add_comm n m,
    fromPerfectionStage_iterateFrobenius]

/-- For `m ≤ n`, the projection from the perfection to the `n`-th stage of the Frobenius tower,
followed by the `(n - m)`-fold absolute Frobenius, is the projection to the `m`-th stage. -/
@[reassoc]
theorem fromPerfectionStage_iterateFrobenius_sub {m n : ℕ} (h : m ≤ n) :
    X.fromPerfectionStage p hX n ≫ X.iterateFrobenius p hX (n - m) =
      X.fromPerfectionStage p hX m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, fromPerfectionStage_add_iterateFrobenius]

/-- The projection from the perfection to the `(n + 1)`-st stage of the Frobenius tower, followed
by the absolute Frobenius, is the projection to the `n`-th stage. -/
@[reassoc (attr := simp)]
theorem fromPerfectionStage_succ_frobenius (n : ℕ) :
    X.fromPerfectionStage p hX (n + 1) ≫ X.frobenius p hX = X.fromPerfectionStage p hX n := by
  have h := X.fromPerfectionStage_add_iterateFrobenius p hX n 1
  rwa [iterateFrobenius_one] at h

/-- The projections from the perfection to the stages of the Frobenius tower are universal
homeomorphisms. -/
instance isUniversalHomeomorphism_fromPerfectionStage (n : ℕ) :
    TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism (X.fromPerfectionStage p hX n) := by
  rw [fromPerfectionStage]
  infer_instance

/-- The projections from the perfection to the stages of the Frobenius tower are natural: the
perfection `f^perf` of a morphism `f : X ⟶ Y` followed by the `n`-th projection of `Y` is the
`n`-th projection of `X` followed by `f`. -/
@[reassoc (attr := simp)]
theorem Hom.perfection_fromPerfectionStage {X Y : Scheme.{u}} (f : X ⟶ Y) (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) (n : ℕ) :
    f.perfection p hX hY ≫ Y.fromPerfectionStage p hY n = X.fromPerfectionStage p hX n ≫ f := by
  rw [comp_fromPerfectionStage_eq_iff, Hom.perfection_fromPerfection, Category.assoc,
    ← iterateFrobenius_naturality hX hY, fromPerfectionStage_iterateFrobenius_assoc]

/-! ### The limit cone -/

/-- The cone over the Frobenius tower of `X` with point the perfection `X^perf`, whose projection
to the `n`-th stage is `AlgebraicGeometry.Scheme.fromPerfectionStage`. Its projection to the
bottom stage is the structure morphism `X^perf ⟶ X`.

The lemmas `perfectionCone_pt`, `perfectionCone_π_app` and `frobeniusTower_obj` hold by
definition, so `simp` normalises the projections of this cone to `fromPerfectionStage`; before
rewriting with `rw`, normalise them with `dsimp only` or `simp only` using these lemmas. -/
@[expose, implicit_reducible]
def perfectionCone : Cone (X.frobeniusTower p hX) :=
  frobeniusTowerCone (X.fromPerfectionStage p hX) (X.fromPerfectionStage_succ_frobenius p hX)

@[simp]
theorem perfectionCone_pt : (X.perfectionCone p hX).pt = X.perfection p hX :=
  rfl

@[simp]
theorem perfectionCone_π_app (i : (ULift.{u} ℕ)ᵒᵖ) :
    (X.perfectionCone p hX).π.app i = X.fromPerfectionStage p hX i.unop.down :=
  rfl

/-- The projection of the perfection cone to the bottom stage of the Frobenius tower is the
structure morphism of the perfection. -/
theorem perfectionCone_π_app_zero :
    (X.perfectionCone p hX).π.app (op ⟨0⟩) = X.fromPerfection p hX :=
  X.fromPerfectionStage_zero p hX

variable {X p hX}

/-- **The limit of the Frobenius tower is perfect.** The point of a limit cone over the Frobenius
tower of `X` is a perfect scheme: shifting the tower by one stage induces an endomorphism of the
limit that is inverse to its absolute Frobenius. -/
theorem isPerfect_of_isLimit_frobeniusTower {c : Cone (X.frobeniusTower p hX)} (hc : IsLimit c) :
    IsPerfect c.pt p := by
  have hL : (p : Γ(c.pt, ⊤)) = 0 := natCast_eq_zero_of_hom (c.π.app (op ⟨0⟩)) hX
  obtain ⟨s, hs⟩ : ∃ s : c.pt ⟶ c.pt, ∀ n, s ≫ c.π.app (op ⟨n⟩) = c.π.app (op ⟨n + 1⟩) :=
    ⟨hc.lift (frobeniusTowerCone (T := c.pt) (fun n ↦ c.π.app (op ⟨n + 1⟩))
      fun n ↦ frobeniusTower_π_app_succ_frobenius c (n + 1)), fun n ↦ hc.fac _ (op ⟨n⟩)⟩
  refine (isPerfect_iff_isIso hL).2 ⟨s, hc.hom_ext fun ⟨⟨n⟩⟩ ↦ ?_, hc.hom_ext fun ⟨⟨n⟩⟩ ↦ ?_⟩
  · rw [Category.assoc, hs, frobenius_naturality hL hX, frobeniusTower_π_app_succ_frobenius,
      Category.id_comp]
  · rw [Category.assoc, frobenius_naturality hL hX, reassoc_of% hs]
    exact (frobeniusTower_π_app_succ_frobenius c n).trans (Category.id_comp _).symm

/-- The morphism from the perfection cone to a limit cone over the Frobenius tower is an
isomorphism: the limit is perfect, so its projection to the bottom stage lifts to the perfection,
and the lift is an inverse. -/
theorem isIso_lift_perfectionCone {c : Cone (X.frobeniusTower p hX)} (hc : IsLimit c) :
    IsIso (hc.lift (X.perfectionCone p hX)) := by
  have : IsPerfect c.pt p := isPerfect_of_isLimit_frobeniusTower hc
  refine ⟨(X.homPerfectionEquiv p hX c.pt).symm (c.π.app (op ⟨0⟩)),
    perfection_hom_ext (T := X.perfection p hX) ?_, hc.hom_ext fun ⟨⟨n⟩⟩ ↦ ?_⟩
  · rw [Category.assoc, homPerfectionEquiv_symm_comp, hc.fac]
    exact (X.perfectionCone_π_app_zero p hX).trans (Category.id_comp _).symm
  · rw [Category.assoc, hc.fac, Category.id_comp, perfectionCone_π_app]
    exact (comp_fromPerfectionStage_eq_iff _ _ _).2 ((homPerfectionEquiv_symm_comp _).trans
      (frobeniusTower_π_app_iterateFrobenius c n).symm)

variable (X p hX)

/-- **The perfection is the limit of the Frobenius tower.** The perfection `X^perf` of a scheme
`X` over `𝔽_p`, with the projections `AlgebraicGeometry.Scheme.fromPerfectionStage`, is the limit
of the tower `⋯ ⟶ X ⟶ X ⟶ X` of absolute Frobenius morphisms in the category of all schemes: a
compatible family of morphisms from any scheme `T` to the stages of the tower factors uniquely
through `X^perf`. Bhatt–Scholze 2017, Definition 3.1. -/
def isLimitPerfectionCone : IsLimit (X.perfectionCone p hX) :=
  have := isIso_lift_perfectionCone (limit.isLimit (X.frobeniusTower p hX))
  IsLimit.ofPointIso (limit.isLimit (X.frobeniusTower p hX))

variable {X p hX}

/-- The lift of a cone over the Frobenius tower to the perfection composes with the projection to
the `n`-th stage to the `n`-th projection of the cone. -/
@[reassoc (attr := simp)]
theorem isLimitPerfectionCone_lift_fromPerfectionStage (c : Cone (X.frobeniusTower p hX))
    (n : ℕ) :
    (X.isLimitPerfectionCone p hX).lift c ≫ X.fromPerfectionStage p hX n = c.π.app (op ⟨n⟩) :=
  (X.isLimitPerfectionCone p hX).fac c (op ⟨n⟩)

/-- The lift of a cone over the Frobenius tower to the perfection composes with the structure
morphism of the perfection to the projection of the cone to the bottom stage. -/
@[reassoc (attr := simp)]
theorem isLimitPerfectionCone_lift_fromPerfection (c : Cone (X.frobeniusTower p hX)) :
    (X.isLimitPerfectionCone p hX).lift c ≫ X.fromPerfection p hX = c.π.app (op ⟨0⟩) := by
  rw [← fromPerfectionStage_zero, isLimitPerfectionCone_lift_fromPerfectionStage]

/-- **Morphisms to the perfection are determined by their projections to the Frobenius tower.**
Two morphisms from an arbitrary scheme `T` to the perfection of `X` agree once they agree after
every projection `X^perf ⟶ X` to a stage of the Frobenius tower. -/
theorem perfection_hom_ext_of_fromPerfectionStage {T : Scheme.{u}} {a b : T ⟶ X.perfection p hX}
    (h : ∀ n, a ≫ X.fromPerfectionStage p hX n = b ≫ X.fromPerfectionStage p hX n) : a = b :=
  (X.isLimitPerfectionCone p hX).hom_ext fun i ↦ h i.unop.down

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
  (X.isLimitPerfectionCone p hX).fac (frobeniusTowerCone g hg) (op ⟨n⟩)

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

/-- The point of a limit cone over the Frobenius tower of `X` is the perfection of `X`. -/
def perfectionIsoOfIsLimit {c : Cone (X.frobeniusTower p hX)} (hc : IsLimit c) :
    X.perfection p hX ≅ c.pt :=
  (X.isLimitPerfectionCone p hX).conePointUniqueUpToIso hc

/-- The identification of the perfection with the point of a limit cone over the Frobenius tower
is compatible with the projections to the stages. -/
@[reassoc (attr := simp)]
theorem perfectionIsoOfIsLimit_hom_π_app {c : Cone (X.frobeniusTower p hX)} (hc : IsLimit c)
    (n : ℕ) :
    (perfectionIsoOfIsLimit hc).hom ≫ c.π.app (op ⟨n⟩) = X.fromPerfectionStage p hX n :=
  (X.isLimitPerfectionCone p hX).conePointUniqueUpToIso_hom_comp hc (op ⟨n⟩)

/-- The identification of the point of a limit cone over the Frobenius tower with the perfection
is compatible with the projections to the stages. -/
@[reassoc (attr := simp)]
theorem perfectionIsoOfIsLimit_inv_fromPerfectionStage {c : Cone (X.frobeniusTower p hX)}
    (hc : IsLimit c) (n : ℕ) :
    (perfectionIsoOfIsLimit hc).inv ≫ X.fromPerfectionStage p hX n = c.π.app (op ⟨n⟩) :=
  (X.isLimitPerfectionCone p hX).conePointUniqueUpToIso_inv_comp hc (op ⟨n⟩)

end

end AlgebraicGeometry.Scheme
