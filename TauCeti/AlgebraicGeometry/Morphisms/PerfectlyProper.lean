/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.PerfectlyFinitelyPresented.Stability
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Perfectly proper morphisms

Let `p` be a prime. A perfectly finitely presented morphism of perfect schemes over `𝔽_p` is
*perfectly proper* if it is separated and universally closed (Bhatt–Scholze 2017, Definition 3.14).
It is in general not proper, since it need not be of finite type. Separatedness and universal
closedness do not change under universal homeomorphisms of the source, so a perfectly finitely
presented morphism is perfectly proper if and only if one, equivalently every, finitely presented
model of it is proper (Bhatt–Scholze 2017, Corollary 3.15).

## Main definitions

* `AlgebraicGeometry.PerfectlyProper p f`: `f` is perfectly proper.

## Main results

* `AlgebraicGeometry.PerfectlyProper.comp_iff_isProper`,
  `AlgebraicGeometry.PerfectlyProper.perfection_iff`: properness can be tested on a model.
* `AlgebraicGeometry.PerfectlyProper.exists_model`: a perfectly proper morphism is the perfection of
  a proper morphism of finite presentation.
* `AlgebraicGeometry.PerfectlyProper.comp`, `AlgebraicGeometry.PerfectlyProper.of_isPullback`:
  stability under composition and base change.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), Definition 3.14 and Corollary 3.15.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {p : ℕ} {X Y Z : Scheme.{u}}

/-- A morphism of perfect schemes is *perfectly proper* if it is perfectly finitely presented,
separated and universally closed. Bhatt–Scholze 2017, Definition 3.14. -/
class PerfectlyProper (p : ℕ) (f : X ⟶ Y) : Prop
    extends PerfectlyFinitelyPresented p f, IsSeparated f, UniversallyClosed f

namespace PerfectlyProper

/-- A proper morphism of finite presentation is perfectly proper. -/
instance (f : X ⟶ Y) [LocallyOfFinitePresentation f] [IsProper f] : PerfectlyProper p f where

variable [Fact p.Prime]

/-- **Properness can be tested on a model.** Let `f₀ : X₀ ⟶ Y` be locally of finite presentation and
let `π : X ⟶ X₀` be a universal homeomorphism with `X` over `𝔽_p`, so that `f₀` is a model of the
morphism `π ≫ f₀` from `X` to `Y`. Then `π ≫ f₀` is perfectly proper if and only if `f₀` is proper.
Bhatt–Scholze 2017, Corollary 3.15. -/
theorem comp_iff_isProper (hX : (p : Γ(X, ⊤)) = 0) {X₀ : Scheme.{u}} (π : X ⟶ X₀)
    (f₀ : X₀ ⟶ Y) [IsUniversalHomeomorphism π] [LocallyOfFinitePresentation f₀] :
    PerfectlyProper p (π ≫ f₀) ↔ IsProper f₀ := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · have : IsSeparated f₀ := MorphismProperty.of_precomp (W := @IsSeparated)
      (W' := @UniversallyClosed ⊓ @Surjective) π f₀ ⟨inferInstance, inferInstance⟩ h.toIsSeparated
    have : UniversallyClosed f₀ := .of_comp_surjective π f₀
    exact {}
  · have := LocallyPerfectlyFinitelyPresented.of_model hX π f₀
    exact {}

/-- The perfection of a proper morphism of finite presentation is perfectly proper. -/
instance perfection (f : X ⟶ Y) [LocallyOfFinitePresentation f] [IsProper f]
    (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) :
    PerfectlyProper p (f.perfection p hX hY) where

/-- **The perfection of a morphism locally of finite presentation is perfectly proper if and only if
the morphism is proper.** Bhatt–Scholze 2017, Corollary 3.15. -/
@[simp]
theorem perfection_iff (f : X ⟶ Y) [LocallyOfFinitePresentation f]
    (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) :
    PerfectlyProper p (f.perfection p hX hY) ↔ IsProper f := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have := (f.isSeparated_perfection_iff p hX hY).1 h.toIsSeparated
  have := (f.universallyClosed_perfection_iff p hX hY).1 h.toUniversallyClosed
  exact {}

/-- **A perfectly proper morphism from a perfect scheme to a quasi-compact quasi-separated scheme is
given by the perfection of a proper morphism of finite presentation.** The universal homeomorphism
`X ⟶ X₀` identifies `X` with the perfection of `X₀`. Bhatt–Scholze 2017, Proposition 3.13 and
Corollary 3.15. -/
theorem exists_model [X.IsPerfect p] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (f : X ⟶ Y) [hf : PerfectlyProper p f] :
    ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Y) (π : X ⟶ X₀), (p : Γ(X₀, ⊤)) = 0 ∧
      LocallyOfFinitePresentation f₀ ∧ IsProper f₀ ∧ IsUniversalHomeomorphism π ∧ π ≫ f₀ = f := by
  obtain ⟨X₀, f₀, π, h, h₁, -, -, h₂, rfl⟩ := PerfectlyFinitelyPresented.exists_model (p := p) f
  exact ⟨X₀, f₀, π, h, h₁, (comp_iff_isProper Scheme.IsPerfect.natCast_eq_zero π f₀).1 hf, h₂, rfl⟩

/-- Perfectly proper morphisms `X ⟶ Y` and `Y ⟶ Z` with `X` and `Y` perfect have a perfectly proper
composite. The scheme `Z` need not be perfect. -/
instance comp [X.IsPerfect p] [Y.IsPerfect p] (f : X ⟶ Y) (g : Y ⟶ Z)
    [PerfectlyProper p f] [PerfectlyProper p g] : PerfectlyProper p (f ≫ g) where

/-- Perfectly proper morphisms are stable under base change, if `p` vanishes on the source. -/
theorem of_isPullback (hX : (p : Γ(X, ⊤)) = 0) {X' Y' : Scheme.{u}} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
    {f : X ⟶ Y} {g : Y' ⟶ Y} (h : IsPullback g' f' f g)
    [PerfectlyProper p f] : PerfectlyProper p f' where
  toPerfectlyFinitelyPresented := .of_isPullback hX h
  toIsSeparated := MorphismProperty.of_isPullback (P := @IsSeparated) h inferInstance
  toUniversallyClosed := MorphismProperty.of_isPullback (P := @UniversallyClosed) h inferInstance

/-- The base change of a perfectly proper morphism from a perfect scheme is perfectly proper. -/
instance pullback_snd [X.IsPerfect p] (f : X ⟶ Y) (g : Z ⟶ Y) [PerfectlyProper p f] :
    PerfectlyProper p (pullback.snd f g) :=
  of_isPullback Scheme.IsPerfect.natCast_eq_zero (.of_hasPullback f g)

/-- The base change of a perfectly proper morphism from a perfect scheme is perfectly proper. -/
instance pullback_fst [Z.IsPerfect p] (f : X ⟶ Y) (g : Z ⟶ Y) [PerfectlyProper p g] :
    PerfectlyProper p (pullback.fst f g) :=
  of_isPullback Scheme.IsPerfect.natCast_eq_zero (.flip (.of_hasPullback f g))

end PerfectlyProper

end AlgebraicGeometry

/-! ### Checks -/

namespace AlgebraicGeometry

variable {p : ℕ} [Fact p.Prime]

/-- The perfection of the projection `𝔸¹_R ⟶ Spec R` is perfectly finitely presented, for every ring
`R` in which `p` vanishes. -/
example (R : Type u) [CommRing R] (hX : (p : Γ(Spec (.of (Polynomial R)), ⊤)) = 0)
    (hR : (p : Γ(Spec (.of R), ⊤)) = 0) :
    PerfectlyFinitelyPresented p
      ((Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R)))).perfection p hX hR) :=
  have : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R)))) :=
    locallyOfFinitePresentation_SpecMap_algebraMap R (Polynomial R)
  inferInstance

/-- Isomorphisms are perfectly proper. -/
example {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] : PerfectlyProper p f :=
  inferInstance

/-- The perfection of the projection `𝔸¹_k ⟶ Spec k`, for a field `k` of characteristic `p`, is not
perfectly proper, since a proper affine morphism is finite and `k[t]` is not a finite `k`-algebra.
-/
example (k : Type u) [Field k] (hX : (p : Γ(Spec (.of (Polynomial k)), ⊤)) = 0)
    (hk : (p : Γ(Spec (.of k), ⊤)) = 0) :
    ¬ PerfectlyProper p
      ((Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))).perfection p hX hk) := by
  have : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) :=
    locallyOfFinitePresentation_SpecMap_algebraMap k (Polynomial k)
  rw [PerfectlyProper.perfection_iff]
  intro h
  have h' : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) :=
    IsFinite.iff_isProper_and_isAffineHom.2 ⟨h, inferInstance⟩
  exact Polynomial.not_finite (R := k) (RingHom.finite_algebraMap.1 ((IsFinite.SpecMap_iff _).1 h'))

end AlgebraicGeometry
