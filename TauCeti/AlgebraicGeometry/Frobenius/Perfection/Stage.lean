/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Lift
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.UniversalHomeomorphism

/-!
# Morphisms from a perfection descend to a stage of the Frobenius tower

Let `p` be a prime. The perfection of a scheme `X` over `𝔽_p` is the limit of the tower
`⋯ ⟶ X ⟶ X ⟶ X` of absolute Frobenius morphisms. If `X` is quasi-compact and quasi-separated and `T`
is locally of finite presentation over a base `Y`, then a `Y`-morphism `X^perf ⟶ T` factors through
a stage of the tower. The structure morphisms of the stages to `Y` differ by powers of the Frobenius
of `Y`: the descended morphism `X ⟶ T` lies over an iterate of the absolute Frobenius of `Y`. When
`Y` is perfect this iterate is an automorphism of `Y`.

The results are used for *models* of a perfect scheme `X` over `Y`: a scheme `X₀` over `Y` with a
universal homeomorphism `X ⟶ X₀`, which identifies `X` with the perfection of `X₀` if `p` vanishes
on `X₀`. Morphisms of perfect schemes descend to models up to a power of Frobenius, and two models
of finite presentation of the same perfect scheme differ by a finite universal homeomorphism.

## Main results

* `AlgebraicGeometry.Scheme.exists_fromPerfectionStage_comp_eq`: a morphism from a perfection
  descends to a stage of the Frobenius tower.
* `AlgebraicGeometry.Scheme.exists_iterateFrobenius_comp_eq`: the descended morphism is unique up to
  a power of Frobenius.
* `AlgebraicGeometry.Scheme.IsPerfect.exists_model_hom`: descent of morphisms to models.
* `AlgebraicGeometry.Scheme.IsPerfect.exists_isFinite_isUniversalHomeomorphism`: comparison of two
  models.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), Definition 3.10 and Proposition 3.13.
* The Stacks Project, [Tag 01ZC](https://stacks.math.columbia.edu/tag/01ZC), morphisms from a limit
  to a scheme of finite presentation.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry Opposite

universe u

namespace AlgebraicGeometry.Scheme

variable {p : ℕ} [Fact p.Prime] {X Y T : Scheme.{u}} (f : X ⟶ Y) (g : T ⟶ Y)
  (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)

include hX in
/-- The `(m - n)`-fold absolute Frobenius of `X` is a morphism over `Y` from `X` with structure
morphism `f` followed by `F^m` to `X` with structure morphism `f` followed by `F^n`. -/
private theorem iterateFrobenius_sub_comp {m n : ℕ} (h : n ≤ m) :
    X.iterateFrobenius p hX (m - n) ≫ f ≫ Y.iterateFrobenius p hY n =
      f ≫ Y.iterateFrobenius p hY m := by
  rw [iterateFrobenius_naturality_assoc hX hY, ← iterateFrobenius_add, Nat.sub_add_cancel h]

/-- The stages of the Frobenius tower of `X` as schemes over `Y`: the `n`-th stage lies over `Y`
by `f` followed by the `n`-fold absolute Frobenius of `Y`. -/
private noncomputable def frobeniusTowerToBase :
    frobeniusTowerIndexEquiv.{u}.functor ⋙ X.frobeniusTower p hX ⟶ (Functor.const _).obj Y where
  app i := f ≫ Y.iterateFrobenius p hY (frobeniusTowerIndexEquiv.functor.obj i).unop
  naturality _ _ h :=
    (iterateFrobenius_sub_comp f hX hY
      (leOfHom (frobeniusTowerIndexEquiv.functor.map h).unop)).trans (Category.comp_id _).symm

/-- **A morphism from a perfection descends to a stage of the Frobenius tower.** Let `X` be a
quasi-compact quasi-separated scheme over `Y` and `T` a scheme locally of finite presentation over
`Y`. Every `Y`-morphism `a : X^perf ⟶ T` is the projection of `X^perf` to some stage `n` of the
Frobenius tower of `X` followed by a morphism `b : X ⟶ T`, which lies over the `n`-fold absolute
Frobenius of `Y`. -/
theorem exists_fromPerfectionStage_comp_eq [CompactSpace X] [QuasiSeparatedSpace X]
    [LocallyOfFinitePresentation g] (a : X.perfection p hX ⟶ T)
    (ha : a ≫ g = X.fromPerfection p hX ≫ f) :
    ∃ (n : ℕ) (b : X ⟶ T), X.fromPerfectionStage p hX n ≫ b = a ∧
      b ≫ g = f ≫ Y.iterateFrobenius p hY n := by
  have h (n : ℕ) :
      X.fromPerfectionStage p hX n ≫ f ≫ Y.iterateFrobenius p hY n = a ≫ g := by
    rw [← iterateFrobenius_naturality hX hY, fromPerfectionStage_comp_iterateFrobenius_self_assoc,
      ha]
  obtain ⟨i, b, h₁, h₂⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (frobeniusTowerIndexEquiv.functor ⋙ X.frobeniusTower p hX) (frobeniusTowerToBase f hX hY) g _
    (X.isLimitPerfectionConeWhisker p hX) a (NatTrans.ext (funext fun _ ↦ h _))
  exact ⟨(frobeniusTowerIndexEquiv.functor.obj i).unop, b, h₁, h₂⟩

/-- The case of `exists_iterateFrobenius_comp_eq` in which `p` vanishes on the base. -/
private theorem exists_iterateFrobenius_comp_eq_of_natCast_eq_zero [CompactSpace X]
    [LocallyOfFiniteType g] (hY : (p : Γ(Y, ⊤)) = 0) {a b : X ⟶ T}
    (hab : X.fromPerfection p hX ≫ a = X.fromPerfection p hX ≫ b) (h : a ≫ g = b ≫ g) :
    ∃ n : ℕ, X.iterateFrobenius p hX n ≫ a = X.iterateFrobenius p hX n ≫ b := by
  have h₀ : (a ≫ g) ≫ Y.iterateFrobenius p hY 0 = a ≫ g := by simp
  have hab₀ : X.fromPerfectionStage p hX 0 ≫ a = X.fromPerfectionStage p hX 0 ≫ b := by
    simpa using hab
  obtain ⟨_, _, e⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (frobeniusTowerIndexEquiv.functor ⋙ X.frobeniusTower p hX)
    (frobeniusTowerToBase (a ≫ g) hX hY) g _
    (X.isLimitPerfectionConeWhisker p hX) (i := op (AsSmall.up.obj 0)) a b
    h₀ (h₀.trans h) hab₀
  exact ⟨_, e⟩

/-- **Morphisms that agree on the perfection agree after a power of Frobenius.** Let `X` be a
quasi-compact scheme over `𝔽_p` and let `a b : X ⟶ T` be morphisms over `Y` to a scheme locally of
finite type over `Y`. If `a` and `b` agree on `X^perf`, then they agree after composition with some
iterate of the absolute Frobenius of `X`. -/
theorem exists_iterateFrobenius_comp_eq [CompactSpace X] [LocallyOfFiniteType g] {a b : X ⟶ T}
    (hab : X.fromPerfection p hX ≫ a = X.fromPerfection p hX ≫ b) (h : a ≫ g = b ≫ g) :
    ∃ n : ℕ, X.iterateFrobenius p hX n ≫ a = X.iterateFrobenius p hX n ≫ b := by
  -- Compare the sections of `X ×_Y T ⟶ X` given by `a` and `b`, whose target is over `𝔽_p`.
  obtain ⟨n, hn⟩ := exists_iterateFrobenius_comp_eq_of_natCast_eq_zero
    (pullback.fst (a ≫ g) g) hX hX (a := pullback.lift (𝟙 X) a (by simp))
    (b := pullback.lift (𝟙 X) b (by simp [h])) (by apply pullback.hom_ext <;> simp [hab]) (by simp)
  exact ⟨n, by simpa using congr($hn ≫ pullback.snd _ _)⟩

/-- **Morphisms from a perfect scheme descend to its models, up to Frobenius.** Let `X` be perfect,
with a universal homeomorphism `π : X ⟶ X₀` to a quasi-compact quasi-separated scheme over `Y`, and
let `T` be locally of finite presentation over `Y`. For every `Y`-morphism `a : X ⟶ T` some iterate
of the absolute Frobenius of `T` carries `a` to a morphism that factors through `π`. In particular,
if `T` is a model of a perfect scheme `X'`, a morphism `X ⟶ X'` over `Y` descends to the models up
to a power of Frobenius. -/
theorem IsPerfect.exists_model_hom {X₀ : Scheme.{u}} [IsPerfect X p] [CompactSpace X₀]
    [QuasiSeparatedSpace X₀] {f₀ : X₀ ⟶ Y} [LocallyOfFinitePresentation g] {π : X ⟶ X₀}
    [IsUniversalHomeomorphism π] (hT : (p : Γ(T, ⊤)) = 0) (a : X ⟶ T) (ha : a ≫ g = π ≫ f₀) :
    ∃ (n : ℕ) (b : X₀ ⟶ T), π ≫ b = a ≫ T.iterateFrobenius p hT n ∧
      b ≫ g = f₀ ≫ Y.iterateFrobenius p hY n := by
  have hX₀ : (p : Γ(X₀, ⊤)) = 0 := natCast_eq_zero_of_hom f₀ hY
  let l : X ⟶ X₀.perfection p hX₀ := (X₀.homPerfectionEquiv p hX₀ X).symm π
  have hl : l ≫ X₀.fromPerfection p hX₀ = π := homPerfectionEquiv_symm_comp π
  have : IsIso l := isIso_homPerfectionEquiv_symm π hX₀
  obtain ⟨n, b, h, h'⟩ := exists_fromPerfectionStage_comp_eq f₀ g hX₀ hY (inv l ≫ a)
    (by rw [Category.assoc, ha, ← hl, Category.assoc, IsIso.inv_hom_id_assoc])
  refine ⟨n, b, ?_, h'⟩
  rw [← hl, ← X₀.fromPerfectionStage_comp_iterateFrobenius_self p hX₀ n, Category.assoc,
    Category.assoc,
    iterateFrobenius_naturality hX₀ hT, reassoc_of% h, IsIso.hom_inv_id_assoc]

/-- **Two models of a perfect scheme differ by a finite universal homeomorphism.** If `X` and `Y`
are perfect and `X` is the perfection of two schemes `X₀` and `X₀'` of finite presentation over `Y`,
then there is a finite universal homeomorphism `b : X₀ ⟶ X₀'` over some iterate of the absolute
Frobenius of `Y`, which is an automorphism of `Y`. A universal homeomorphism is purely inseparable
on residue fields, so this is the remark after Bhatt–Scholze 2017, Proposition 3.13. -/
theorem IsPerfect.exists_isFinite_isUniversalHomeomorphism {X₀ X₀' : Scheme.{u}} [IsPerfect X p]
    [IsPerfect Y p] [CompactSpace X₀] [QuasiSeparatedSpace X₀] {f₀ : X₀ ⟶ Y}
    [LocallyOfFiniteType f₀] {f₀' : X₀' ⟶ Y} [LocallyOfFinitePresentation f₀'] {π : X ⟶ X₀}
    {π' : X ⟶ X₀'} [IsUniversalHomeomorphism π] [IsUniversalHomeomorphism π']
    (hX₀' : (p : Γ(X₀', ⊤)) = 0) (h : π' ≫ f₀' = π ≫ f₀) :
    ∃ (n : ℕ) (b : X₀ ⟶ X₀'), IsFinite b ∧ IsUniversalHomeomorphism b ∧
      π ≫ b = π' ≫ X₀'.iterateFrobenius p hX₀' n ∧ b ≫ f₀' = f₀ ≫ Y.iterateFrobenius p hY n := by
  obtain ⟨n, b, h₁, h₂⟩ := exists_model_hom f₀' hY hX₀' π' h
  have : IsUniversalHomeomorphism (π ≫ b) := h₁ ▸ inferInstance
  have : IsUniversalHomeomorphism b := .of_comp_surjective π b
  have : LocallyOfFiniteType (b ≫ f₀') := h₂ ▸ inferInstance
  have : LocallyOfFiniteType b := locallyOfFiniteType_of_comp b f₀'
  exact ⟨n, b, (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).2
    ⟨inferInstance, inferInstance⟩, inferInstance, h₁, h₂⟩

end AlgebraicGeometry.Scheme
