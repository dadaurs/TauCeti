/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Lift
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Stage
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.UniversalHomeomorphism
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Scheme.NatCastLocus

/-!
# Retracts of perfections of finitely presented schemes

Let `Y` be a scheme and let `T` be a quasi-compact quasi-separated scheme over `𝔽_p` which is
locally of finite presentation over `Y`. We show that a perfect scheme `X` which is a retract of
`T^perf` over `Y` is itself the perfection of a scheme locally of finite presentation over `Y`.

The idempotent endomorphism of `T^perf` whose image is `X` descends to an endomorphism `ψ` of a
stage of the Frobenius tower of `T`. At that stage the identity of `T^perf` is given by an iterate
`F` of the absolute Frobenius of `T`, so the locus in `T` where `ψ` and `F` agree has perfection
`X`. It is an equalizer of two `Y`-morphisms to a scheme locally of finite type over `Y`, so its
inclusion in `T` is locally of finite presentation.

This gives finitely presented models of perfect schemes without choosing equations: it replaces the
step of Bhatt–Scholze 2017, Proposition 3.13, in which `X` is embedded as a closed subscheme in the
perfection of a scheme of finite type over `𝔽_p`.

## Main results

* `AlgebraicGeometry.Scheme.exists_model_of_retract`: a retract of the perfection of a finitely
  presented scheme has a finitely presented model.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), Propositions 3.11 and 3.13.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {p : ℕ} [Fact p.Prime] {X Y T : Scheme.{u}}

/-- Let `X` be a perfect scheme that is a retract of `T^perf`, by `s : X ⟶ T^perf` and
`r : T^perf ⟶ X`, and suppose that the idempotent `r ≫ s` descends to `ψ : T ⟶ T` at the `n`-th
stage of the Frobenius tower. Then the morphism from `X` to the locus in `T` where `ψ` agrees with
the `n`-fold absolute Frobenius is a universal homeomorphism. -/
private theorem isUniversalHomeomorphism_equalizer_lift [IsPerfect X p]
    (hT : (p : Γ(T, ⊤)) = 0)
    {s : X ⟶ T.perfection p hT} {r : T.perfection p hT ⟶ X} (hsr : s ≫ r = 𝟙 X) {n : ℕ} {ψ : T ⟶ T}
    (hψ : T.fromPerfectionStage p hT n ≫ ψ = r ≫ s ≫ T.fromPerfection p hT)
    {π : X ⟶ equalizer ψ (T.iterateFrobenius p hT n)}
    (hπ : π ≫ equalizer.ι _ _ = s ≫ T.fromPerfectionStage p hT n) :
    IsUniversalHomeomorphism π := by
  let F := T.iterateFrobenius p hT n
  let q := T.fromPerfectionStage p hT n
  let ι := equalizer.ι ψ F
  have hE : (p : Γ(equalizer ψ F, ⊤)) = 0 := natCast_eq_zero_of_hom ι hT
  have hP := T.natCast_perfection_eq_zero p hT
  have hqF : q ≫ F = T.fromPerfection p hT :=
    T.fromPerfectionStage_comp_iterateFrobenius_self p hT n
  have hq {S : Scheme.{u}} [IsPerfect S p] {a b : S ⟶ T.perfection p hT} (h : a ≫ q = b ≫ q) :
      a = b := perfection_hom_ext (by rw [← hqF, reassoc_of% h])
  let P := (equalizer ψ F).perfection p hE
  let l : X ⟶ P := (homPerfectionEquiv _ p hE X).symm π
  have hl : l ≫ fromPerfection _ p hE = π := homPerfectionEquiv_symm_comp _
  -- `e` is the inclusion of the equalizer, seen at the `n`-th Frobenius stage.
  obtain ⟨e, he⟩ : ∃ e : P ⟶ T.perfection p hT, e ≫ q = fromPerfection _ p hE ≫ ι :=
    ⟨(T.homPerfectionEquiv p hT P).symm (fromPerfection _ p hE ≫ ι) ≫
      (T.perfection p hT).iterateFrobenius p hP n, by
        rw [Category.assoc, iterateFrobenius_comp_fromPerfectionStage,
          homPerfectionEquiv_symm_comp]⟩
  have hle : l ≫ e = s := hq (by rw [Category.assoc, he, reassoc_of% hl, hπ])
  have hers : e ≫ r ≫ s = e := perfection_hom_ext (by
    rw [Category.assoc, Category.assoc, ← hψ, reassoc_of% he, equalizer.condition,
      ← reassoc_of% he, hqF])
  have : IsIso l := ⟨e ≫ r, by rw [reassoc_of% hle, hsr], perfection_hom_ext <| by
    rw [Category.assoc, Category.assoc, hl, Category.id_comp, ← cancel_mono ι, Category.assoc,
      Category.assoc, hπ, reassoc_of% hers, he]⟩
  rw [← hl]
  infer_instance

/-- **A retract of the perfection of a finitely presented scheme has a finitely presented
model.** Let `X` be perfect, let `T` be a quasi-compact quasi-separated scheme over `𝔽_p` locally of
finite presentation over `Y`, and suppose that `X` is a retract of `T^perf` over `Y`. Then `X` has a
universal homeomorphism over `Y` to a scheme locally of finite presentation over `Y`. -/
theorem exists_model_of_retract (f : X ⟶ Y) (g : T ⟶ Y) [IsPerfect X p] [CompactSpace T]
    [QuasiSeparatedSpace T] [LocallyOfFinitePresentation g] (hT : (p : Γ(T, ⊤)) = 0)
    (s : X ⟶ T.perfection p hT) (r : T.perfection p hT ⟶ X) (hsr : s ≫ r = 𝟙 X)
    (hr : r ≫ f = T.fromPerfection p hT ≫ g) :
    ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Y) (π : X ⟶ X₀),
      LocallyOfFinitePresentation f₀ ∧ IsUniversalHomeomorphism π ∧ π ≫ f₀ = f := by
  have hsf : s ≫ T.fromPerfection p hT ≫ g = f := by rw [← hr, reassoc_of% hsr]
  -- Replace `Y` by its closed subscheme `Y'` on which `p` vanishes.
  obtain ⟨Y', i, _, _, hY', hi⟩ := Y.exists_isClosedImmersion_natCast_eq_zero p
  obtain ⟨g', rfl⟩ := hi g hT
  have : LocallyOfFinitePresentation g' := locallyOfFinitePresentation_of_comp g' i
  -- The idempotent `r ≫ s` descends to a morphism `ψ` of a Frobenius stage.
  obtain ⟨n, ψ, hψ, hψg⟩ := exists_fromPerfectionStage_comp_eq g' g' hT hY'
    (r ≫ s ≫ T.fromPerfection p hT) (by simp [← cancel_mono i, hsf, hr])
  let F := T.iterateFrobenius p hT n
  let q := T.fromPerfectionStage p hT n
  have hqF : q ≫ F = T.fromPerfection p hT :=
    T.fromPerfectionStage_comp_iterateFrobenius_self p hT n
  have hFg : ψ ≫ g' = F ≫ g' := by rw [hψg, iterateFrobenius_naturality hT hY']
  -- The model is the locus `E` where `ψ` agrees with the iterated Frobenius `F`.
  let ι := equalizer.ι ψ F
  have : LocallyOfFinitePresentation ι := locallyOfFinitePresentation_equalizer_ι g' hFg
  have hE : (p : Γ(equalizer ψ F, ⊤)) = 0 := natCast_eq_zero_of_hom ι hT
  let π : X ⟶ equalizer ψ F := equalizer.lift (s ≫ q) (by
    rw [Category.assoc, Category.assoc, hψ, hqF, reassoc_of% hsr])
  have hπ : π ≫ ι = s ≫ q := equalizer.lift_ι _ _
  have := isUniversalHomeomorphism_equalizer_lift hT hsr hψ hπ
  -- The morphism `π` lies over the `n`-fold Frobenius of `Y'`, which is corrected by that of `E`.
  refine ⟨_, ι ≫ g' ≫ i, π ≫ (equalizer ψ F).iterateFrobenius p hE n, inferInstance,
    inferInstance, ?_⟩
  rw [Category.assoc, iterateFrobenius_naturality_assoc hE hT, reassoc_of% hπ, reassoc_of% hqF, hsf]

end AlgebraicGeometry.Scheme
